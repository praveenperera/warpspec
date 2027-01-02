//! Production tokens of a crate, read from its module tree rather than its text

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree};
use quote::ToTokens;
use syn::punctuated::Punctuated;
use syn::{Attribute, ImplItem, Item, Meta, MetaList, Token};

use super::report::{Found, RuleKind};

/// The crate root files under `src` that exist
pub(super) fn crate_roots(src: &Path) -> Vec<PathBuf> {
    ["lib.rs", "main.rs"]
        .iter()
        .map(|f| src.join(f))
        .filter(|p| p.is_file())
        .collect()
}

pub(super) fn rel(root: &Path, path: &Path) -> PathBuf {
    path.strip_prefix(root).unwrap_or(path).to_path_buf()
}

/// A parsed file, or the violation that stops a rule from reading it
pub(super) fn parse(root: &Path, path: &Path, found: &mut Found) -> Option<(String, syn::File)> {
    let text = match fs::read_to_string(path) {
        Ok(text) => text,
        Err(e) => {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, path),
                None,
                format!("cannot read it: {e}"),
            );
            return None;
        }
    };
    match syn::parse_file(&text) {
        Ok(file) => Some((text, file)),
        Err(e) => {
            found.at_path(
                RuleKind::UnparsableSource,
                &rel(root, path),
                Some(e.span().start().line),
                format!("does not parse, so no architecture rule can read it: {e}"),
            );
            None
        }
    }
}

/// The `cfg` flags whose items a walk leaves out as no part of production
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Omit {
    /// Items built only for tests
    Tests,
    /// Items built only for tests or Kani proofs
    TestsAndProofs,
}

impl Omit {
    fn flag(self, path: &syn::Path) -> bool {
        path.is_ident("test") || self == Omit::TestsAndProofs && path.is_ident("kani")
    }

    /// Whether a `#[cfg(..)]` among `attrs` compiles the item only under an omitted flag
    pub(super) fn omits(self, attrs: &[Attribute]) -> bool {
        attrs
            .iter()
            .any(|a| a.path().is_ident("cfg") && a.parse_args::<Meta>().is_ok_and(|m| self.cfg(&m)))
    }

    fn cfg(self, meta: &Meta) -> bool {
        let nested = |l: &MetaList| {
            l.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
                .ok()
        };
        match meta {
            Meta::Path(p) => self.flag(p),
            Meta::List(l) if l.path.is_ident("all") => {
                nested(l).is_some_and(|xs| xs.iter().any(|x| self.cfg(x)))
            }
            Meta::List(l) if l.path.is_ident("any") => {
                nested(l).is_some_and(|xs| !xs.is_empty() && xs.iter().all(|x| self.cfg(x)))
            }
            _ => false,
        }
    }
}

/// What a module's `#[path]` names, relative to `decl_dir`
fn explicit_path(attrs: &[Attribute], decl_dir: &Path) -> Option<PathBuf> {
    let path = attrs.iter().find_map(|a| match &a.meta {
        Meta::NameValue(nv) if nv.path.is_ident("path") => match &nv.value {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(s),
                ..
            }) => Some(decl_dir.join(s.value())),
            _ => None,
        },
        _ => None,
    })?;
    Some(path.canonicalize().unwrap_or(path))
}

/// The file a `mod name;` declared with `attrs` loads, where `decl_dir` is the declaring
/// file's directory and `child_dir` the directory its submodules live in
pub(crate) fn mod_file(
    attrs: &[Attribute],
    name: &str,
    decl_dir: &Path,
    child_dir: &Path,
) -> PathBuf {
    if let Some(path) = explicit_path(attrs, decl_dir) {
        return path;
    }
    let flat = child_dir.join(format!("{name}.rs"));
    if flat.is_file() {
        flat
    } else {
        child_dir.join(name).join("mod.rs")
    }
}

/// The directory the submodules of the file at `path` live in
pub(crate) fn child_dir_of(path: &Path, is_root: bool) -> PathBuf {
    let dir = path.parent().unwrap_or(Path::new("")).to_path_buf();
    let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    if is_root || stem == "mod" {
        dir
    } else {
        dir.join(stem)
    }
}

/// The token streams of every item reachable from a crate's roots that `omit` keeps, by file
pub(super) fn production_tokens(
    root: &Path,
    src: &Path,
    omit: Omit,
    found: &mut Found,
) -> BTreeMap<PathBuf, Vec<TokenStream>> {
    let mut walker = Walker {
        root,
        omit,
        seen: BTreeSet::new(),
        out: BTreeMap::new(),
        found,
    };
    for crate_root in crate_roots(src) {
        walker.file(&crate_root, true);
    }
    walker.out
}

/// A walk of a crate's module tree that leaves out the items `omit` names
pub(super) struct Walker<'a> {
    root: &'a Path,
    omit: Omit,
    seen: BTreeSet<PathBuf>,
    out: BTreeMap<PathBuf, Vec<TokenStream>>,
    found: &'a mut Found,
}

impl Walker<'_> {
    fn push(&mut self, key: &Path, ts: TokenStream) {
        self.out.entry(key.to_path_buf()).or_default().push(ts);
    }

    fn file(&mut self, path: &Path, is_root: bool) {
        if !self.seen.insert(path.to_path_buf()) {
            return;
        }
        let Some((_, file)) = parse(self.root, path, self.found) else {
            return;
        };
        if self.omit.omits(&file.attrs) {
            return;
        }
        let decl_dir = path.parent().unwrap_or(Path::new("")).to_path_buf();
        let child_dir = child_dir_of(path, is_root);
        let key = rel(self.root, path);
        self.items(&key, &file.items, &decl_dir, &child_dir);
    }

    /// `items` of the file `key`, whose `mod` declarations load files relative to
    /// `decl_dir` (a `#[path]`) or `child_dir`
    fn items(&mut self, key: &Path, items: &[Item], decl_dir: &Path, child_dir: &Path) {
        for item in items {
            if self.omit.omits(item_attrs(item)) {
                continue;
            }
            match item {
                Item::Mod(m) => match &m.content {
                    Some((_, inner)) => {
                        // on an inline module a `#[path]` names the directory
                        let dir = explicit_path(&m.attrs, decl_dir)
                            .unwrap_or_else(|| child_dir.join(m.ident.to_string()));
                        self.items(key, inner, &dir, &dir);
                    }
                    None => {
                        let file = mod_file(&m.attrs, &m.ident.to_string(), decl_dir, child_dir);
                        self.file(&file, false);
                    }
                },
                Item::Impl(imp) => {
                    let mut imp = imp.clone();
                    imp.items.retain(|i| !self.omit.omits(impl_item_attrs(i)));
                    self.push(key, imp.to_token_stream());
                }
                _ => self.push(key, item.to_token_stream()),
            }
        }
    }
}

pub(super) fn impl_item_attrs(item: &ImplItem) -> &[Attribute] {
    match item {
        ImplItem::Const(i) => &i.attrs,
        ImplItem::Fn(i) => &i.attrs,
        ImplItem::Type(i) => &i.attrs,
        ImplItem::Macro(i) => &i.attrs,
        _ => &[],
    }
}

pub(super) fn item_attrs(item: &Item) -> &[Attribute] {
    match item {
        Item::Const(i) => &i.attrs,
        Item::Enum(i) => &i.attrs,
        Item::ExternCrate(i) => &i.attrs,
        Item::Fn(i) => &i.attrs,
        Item::ForeignMod(i) => &i.attrs,
        Item::Impl(i) => &i.attrs,
        Item::Macro(i) => &i.attrs,
        Item::Mod(i) => &i.attrs,
        Item::Static(i) => &i.attrs,
        Item::Struct(i) => &i.attrs,
        Item::Trait(i) => &i.attrs,
        Item::TraitAlias(i) => &i.attrs,
        Item::Type(i) => &i.attrs,
        Item::Union(i) => &i.attrs,
        Item::Use(i) => &i.attrs,
        _ => &[],
    }
}

/// A token with its group structure kept as markers, for matching short sequences
#[derive(Debug)]
pub(super) enum Tok {
    Ident(String, usize),
    Punct(char, Spacing),
    Lit(String, usize),
    Open(Delimiter),
    Close,
}

/// Flattens `ts`; with `code_only`, leaves out doc comments and `cfg` attributes, whose
/// literals are prose or feature names rather than names the code looks up (a
/// `link_name` or `export_name` stays)
pub(super) fn flatten(ts: TokenStream, out: &mut Vec<Tok>, code_only: bool) {
    let trees: Vec<TokenTree> = ts.into_iter().collect();
    let mut i = 0;
    while i < trees.len() {
        if code_only && matches!(&trees[i], TokenTree::Punct(p) if p.as_char() == '#') {
            let inner = matches!(trees.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!');
            let at = i + 1 + usize::from(inner);
            if let Some(TokenTree::Group(g)) = trees.get(at)
                && g.delimiter() == Delimiter::Bracket
                && matches!(
                    g.stream().into_iter().next(),
                    Some(TokenTree::Ident(id)) if id == "doc" || id == "cfg"
                )
            {
                i = at + 1;
                continue;
            }
        }
        match &trees[i] {
            TokenTree::Ident(id) => out.push(Tok::Ident(id.to_string(), id.span().start().line)),
            TokenTree::Punct(p) => out.push(Tok::Punct(p.as_char(), p.spacing())),
            TokenTree::Literal(l) => out.push(Tok::Lit(l.to_string(), l.span().start().line)),
            TokenTree::Group(g) => {
                out.push(Tok::Open(g.delimiter()));
                flatten(g.stream(), out, code_only);
                out.push(Tok::Close);
            }
        }
        i += 1;
    }
}

pub(super) fn ident_at(toks: &[Tok], i: usize) -> Option<(&str, usize)> {
    match toks.get(i) {
        Some(Tok::Ident(s, line)) => Some((s, *line)),
        _ => None,
    }
}

/// Whether `toks[i..]` starts with `::`
pub(super) fn path_sep_at(toks: &[Tok], i: usize) -> bool {
    matches!(
        (toks.get(i), toks.get(i + 1)),
        (
            Some(Tok::Punct(':', Spacing::Joint)),
            Some(Tok::Punct(':', _))
        )
    )
}

/// The lines where `a::b` appears, including `a::{.., b, ..}` in a use tree
pub(super) fn path_pairs(toks: &[Tok], a: &str, b: &str) -> Vec<usize> {
    let mut lines = Vec::new();
    for i in 0..toks.len() {
        if ident_at(toks, i).is_none_or(|(s, _)| s != a) || !path_sep_at(toks, i + 1) {
            continue;
        }
        match toks.get(i + 3) {
            Some(Tok::Ident(s, line)) if s == b => lines.push(*line),
            Some(Tok::Open(Delimiter::Brace)) => {
                let mut depth = 0usize;
                for (j, t) in toks.iter().enumerate().skip(i + 3) {
                    match t {
                        Tok::Open(_) => depth += 1,
                        Tok::Close => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        // only the brace's own names, not a nested `c::b`
                        Tok::Ident(s, line)
                            if depth == 1
                                && s == b
                                && !matches!(toks.get(j - 1), Some(Tok::Punct(':', _))) =>
                        {
                            lines.push(*line)
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    lines
}

/// A name a `use` brings in
pub(super) struct UseLeaf {
    /// The path as written, ending in `*` for a glob
    pub(super) path: Vec<String>,
    pub(super) renamed: bool,
    pub(super) line: usize,
}

/// Every name the `use` declarations among `toks` bring in, those in a function body included
pub(super) fn use_leaves(toks: &[Tok]) -> Vec<UseLeaf> {
    let mut leaves = Vec::new();
    for i in 0..toks.len() {
        if let Some(("use", line)) = ident_at(toks, i) {
            use_tree(toks, i + 1, line, &mut Vec::new(), &mut leaves);
        }
    }
    leaves
}

/// Reads the use tree at `toks[i..]` under `prefix`, and returns the index after it
fn use_tree(
    toks: &[Tok],
    mut i: usize,
    mut line: usize,
    prefix: &mut Vec<String>,
    leaves: &mut Vec<UseLeaf>,
) -> usize {
    let outer = prefix.len();
    if path_sep_at(toks, i) {
        i += 2;
    }
    while let Some((name, at)) = ident_at(toks, i) {
        line = at;
        prefix.push(name.to_owned());
        i += 1;
        if !path_sep_at(toks, i) {
            break;
        }
        i += 2;
    }
    match toks.get(i) {
        Some(Tok::Open(Delimiter::Brace)) => {
            i += 1;
            while !matches!(toks.get(i), None | Some(Tok::Close)) {
                let next = use_tree(toks, i, line, prefix, leaves);
                // past the comma, or past a token no use tree has
                i = next.max(i) + usize::from(!matches!(toks.get(next), Some(Tok::Close)));
            }
            i += 1;
        }
        Some(Tok::Punct('*', _)) => {
            prefix.push("*".to_owned());
            leaves.push(UseLeaf {
                path: prefix.clone(),
                renamed: false,
                line,
            });
            i += 1;
        }
        _ if prefix.len() > outer => {
            let renamed = ident_at(toks, i).is_some_and(|(s, _)| s == "as");
            leaves.push(UseLeaf {
                path: prefix.clone(),
                renamed,
                line,
            });
            i += if renamed { 2 } else { 0 };
        }
        _ => {}
    }
    prefix.truncate(outer);
    i
}

/// The text of a string, byte string or C string literal, without the NUL a C API
/// lookup appends
pub(super) fn literal_text(lit: &str) -> Option<String> {
    let text = match syn::parse_str::<syn::Lit>(lit).ok()? {
        syn::Lit::Str(s) => s.value(),
        syn::Lit::ByteStr(b) => String::from_utf8(b.value()).ok()?,
        syn::Lit::CStr(c) => c.value().into_string().ok()?,
        _ => return None,
    };
    Some(text.trim_end_matches('\0').to_owned())
}

pub(super) fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            rust_files(&path, out)?;
        } else if path.extension().is_some_and(|x| x == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// The `src` directories of the CLI and every crate, which the rule `job` reads
pub(super) fn workspace_sources(root: &Path, job: &str, found: &mut Found) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let cli = root.join("src");
    if !crate_roots(&cli).is_empty() {
        out.push(cli);
    }
    let crates = root.join("crates");
    match fs::read_dir(&crates) {
        Ok(entries) => {
            for entry in entries.flatten() {
                let src = entry.path().join("src");
                if !crate_roots(&src).is_empty() {
                    out.push(src);
                }
            }
        }
        Err(e) => found.at_path(
            RuleKind::MissingSource,
            &rel(root, &crates),
            None,
            format!("cannot list the crates, so the {job} rule reads none: {e}"),
        ),
    }
    out.sort();
    out
}

pub(super) fn punct_at(toks: &[Tok], i: usize, c: char) -> bool {
    matches!(toks.get(i), Some(Tok::Punct(p, _)) if *p == c)
}

pub(super) fn paren_at(toks: &[Tok], i: usize) -> bool {
    matches!(toks.get(i), Some(Tok::Open(Delimiter::Parenthesis)))
}

/// Past the group that opens at `toks[open]`
pub(super) fn group_end(toks: &[Tok], open: usize) -> usize {
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(open) {
        match t {
            Tok::Open(_) => depth += 1,
            Tok::Close => {
                depth -= 1;
                if depth == 0 {
                    return i + 1;
                }
            }
            _ => {}
        }
    }
    toks.len()
}

/// The first place at or after `from`, outside any nested group, where `stop` holds
pub(super) fn at_level(toks: &[Tok], from: usize, stop: impl Fn(usize) -> bool) -> Option<usize> {
    let mut i = from;
    while i < toks.len() {
        if stop(i) {
            return Some(i);
        }
        match toks[i] {
            Tok::Open(_) => i = group_end(toks, i),
            Tok::Close => return None,
            _ => i += 1,
        }
    }
    None
}

pub(super) fn brace_at(toks: &[Tok], i: usize) -> bool {
    matches!(toks.get(i), Some(Tok::Open(Delimiter::Brace)))
}

pub(super) fn has_ident(toks: &[Tok], names: &[&str]) -> bool {
    toks.iter()
        .any(|t| matches!(t, Tok::Ident(s, _) if names.contains(&s.as_str())))
}
