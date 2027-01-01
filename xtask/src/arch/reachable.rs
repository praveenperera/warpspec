//! Public rules that production code never reaches

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

use proc_macro2::TokenStream;
use syn::Item;

use super::report::{Found, RuleKind};
use super::rules::{REACHABLE_CRATES, TEST_HELPERS};
use super::scan::{
    Omit, Tok, at_level, brace_at, crate_roots, flatten, group_end, ident_at, paren_at,
    path_sep_at, production_tokens, punct_at, rel, workspace_sources,
};

/// How production code can name a function
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum FnUse {
    /// `receiver.name(..)`
    Method(String),
    /// `Type::name`, with the type's own name in place of `Self`
    OnType(String, String),
    /// `name` or `module::name`
    Free(String),
    /// `name` through a qualifier the tokens do not settle, such as `<T>::name` or a macro's
    /// `$t::name`
    Unsettled(String),
}

/// A `pub fn` of a crate in [`REACHABLE_CRATES`]
pub(super) struct PublicFn {
    crate_dir: &'static str,
    path: PathBuf,
    line: usize,
    name: String,
    owner: FnOwner,
    /// The functions its signature and body name
    uses: BTreeSet<FnUse>,
}

/// Where a function is defined
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum FnOwner {
    Module,
    /// The inherent `impl` of the type of this name
    Type(String),
    /// A macro's body, which does not say what it expands into
    Macro,
}

impl fmt::Display for PublicFn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.owner {
            FnOwner::Type(ty) => write!(f, "{ty}::{}", self.name),
            FnOwner::Module | FnOwner::Macro => write!(f, "{}", self.name),
        }
    }
}

/// The types and renames that decide which function a qualified name can mean
#[derive(Default)]
pub(super) struct TypeNames {
    /// The types with a public function of their own in a crate the rule checks
    owners: BTreeSet<String>,
    /// Names `use .. as` and `type` introduce, which can stand for any type
    renamed: BTreeSet<String>,
}

impl TypeNames {
    /// Whether `used` can name `def`. A name shared with an unrelated function counts, so the
    /// rule can miss an unreached function but never reports a reached one
    fn can_name(&self, used: &FnUse, def: &PublicFn) -> bool {
        match (used, &def.owner) {
            (FnUse::Unsettled(name), _) => *name == def.name,
            (FnUse::Method(name), FnOwner::Type(_) | FnOwner::Macro) => *name == def.name,
            (FnUse::Free(name), FnOwner::Module | FnOwner::Macro) => *name == def.name,
            (FnUse::OnType(ty, name), FnOwner::Type(owner)) => {
                *name == def.name && (ty == owner || self.renamed.contains(ty))
            }
            (FnUse::OnType(ty, name), FnOwner::Macro) => {
                *name == def.name && !self.owners.contains(ty)
            }
            (FnUse::Method(_) | FnUse::OnType(..), FnOwner::Module)
            | (FnUse::Free(_), FnOwner::Type(_)) => false,
        }
    }
}

/// Past the `use` declaration at `toks[i]`, whose names are imports rather than uses
pub(super) fn past_import(toks: &[Tok], i: usize) -> Option<usize> {
    ident_at(toks, i).filter(|(s, _)| *s == "use")?;
    // `impl Trait + use<'a>` captures lifetimes
    if punct_at(toks, i + 1, '<') {
        return None;
    }
    at_level(toks, i, |j| punct_at(toks, j, ';'))
}

/// The functions `toks` can name, where `Self` is `this`
pub(super) fn fn_uses(toks: &[Tok], this: Option<&str>, out: &mut BTreeSet<FnUse>) {
    let mut i = 0;
    while i < toks.len() {
        if let Some(end) = past_import(toks, i) {
            // a renamed function is called by its new name
            for j in i..end {
                if ident_at(toks, j + 1).is_some_and(|(s, _)| s == "as")
                    && let Some((name, _)) = ident_at(toks, j)
                {
                    out.insert(FnUse::Free(name.to_owned()));
                }
            }
            i = end;
            continue;
        }
        if let Some(found) = fn_use_at(toks, i, this) {
            out.insert(found);
        }
        i += 1;
    }
}

pub(super) fn fn_use_at(toks: &[Tok], i: usize, this: Option<&str>) -> Option<FnUse> {
    let (name, _) = ident_at(toks, i)?;
    let name = name.to_owned();
    let before = |n: usize| i.checked_sub(n);
    if before(1).is_some_and(|j| ident_at(toks, j).is_some_and(|(s, _)| s == "fn")) {
        return None;
    }
    let calls = paren_at(toks, i + 1) || path_sep_at(toks, i + 1);
    if before(1).is_some_and(|j| punct_at(toks, j, '.')) {
        // `..name` ends a range or a struct update
        if !before(2).is_some_and(|j| punct_at(toks, j, '.')) {
            return calls.then_some(FnUse::Method(name));
        }
    }
    if before(2).is_some_and(|j| path_sep_at(toks, j)) {
        let Some((qualifier, _)) = before(3).and_then(|j| ident_at(toks, j)) else {
            return Some(FnUse::Unsettled(name));
        };
        if before(4).is_some_and(|j| punct_at(toks, j, '$')) {
            return Some(FnUse::Unsettled(name));
        }
        return Some(match (qualifier, this) {
            ("Self", Some(this)) => FnUse::OnType(this.to_owned(), name),
            ("Self", None) => FnUse::Unsettled(name),
            (q, _) if q.starts_with(char::is_uppercase) => FnUse::OnType(q.to_owned(), name),
            _ => FnUse::Free(name),
        });
    }
    // `name: T` declares a field, a parameter or a binding
    let declares = punct_at(toks, i + 1, ':') && !path_sep_at(toks, i + 1);
    (!declares).then_some(FnUse::Free(name))
}

/// The `pub fn`s `toks` defines: the tokens each spans and where its name is
pub(super) fn public_fns(toks: &[Tok]) -> Vec<(std::ops::Range<usize>, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        let Some(at) = public_fn_name(toks, i) else {
            i += 1;
            continue;
        };
        let open = at_level(toks, at, |j| brace_at(toks, j) || punct_at(toks, j, ';'));
        let end = match open {
            Some(j) if brace_at(toks, j) => group_end(toks, j),
            Some(j) => j + 1,
            None => toks.len(),
        };
        out.push((i..end, at));
        i = end;
    }
    out
}

/// The place of the name of the function that `pub` at `toks[i]` makes public everywhere
pub(super) fn public_fn_name(toks: &[Tok], i: usize) -> Option<usize> {
    ident_at(toks, i).filter(|(s, _)| *s == "pub")?;
    let mut at = i + 1;
    while ident_at(toks, at)
        .is_some_and(|(s, _)| matches!(s, "const" | "async" | "unsafe" | "extern"))
        || matches!(toks.get(at), Some(Tok::Lit(..)))
    {
        at += 1;
    }
    ident_at(toks, at).filter(|(s, _)| *s == "fn")?;
    ident_at(toks, at + 1).map(|_| at + 1)
}

/// What an item's functions belong to
pub(super) fn fn_owner(ts: &TokenStream) -> FnOwner {
    let holds_fns = ts.clone().into_iter().any(
        |t| matches!(t, proc_macro2::TokenTree::Ident(i) if i == "impl" || i == "macro_rules"),
    );
    if !holds_fns {
        return FnOwner::Module;
    }
    match syn::parse2::<Item>(ts.clone()) {
        Ok(Item::Impl(imp)) => match &*imp.self_ty {
            syn::Type::Path(p) => p
                .path
                .segments
                .last()
                .map_or(FnOwner::Macro, |s| FnOwner::Type(s.ident.to_string())),
            _ => FnOwner::Macro,
        },
        Ok(Item::Macro(_)) => FnOwner::Macro,
        _ => FnOwner::Module,
    }
}

/// Names `toks` gives to types and functions that have another name
pub(super) fn renames(toks: &[Tok], out: &mut BTreeSet<String>) {
    for i in 0..toks.len() {
        if let Some(end) = past_import(toks, i) {
            out.extend((i..end).filter_map(|j| {
                ident_at(toks, j).filter(|(s, _)| *s == "as")?;
                ident_at(toks, j + 1).map(|(s, _)| s.to_owned())
            }));
        }
        if ident_at(toks, i).is_some_and(|(s, _)| s == "type")
            && let Some((name, _)) = ident_at(toks, i + 1)
        {
            out.insert(name.to_owned());
        }
    }
}

/// Whether the code of the file at `path` names `name`, tests included
pub(super) fn file_names(path: &Path, name: &str) -> bool {
    let Some(ts) = fs::read_to_string(path)
        .ok()
        .and_then(|text| text.parse::<TokenStream>().ok())
    else {
        return false;
    };
    let mut toks = Vec::new();
    flatten(ts, &mut toks, true);
    (0..toks.len()).any(|i| ident_at(&toks, i).is_some_and(|(s, _)| s == name))
}

/// Reports each `pub fn` of [`REACHABLE_CRATES`] that no production code reaches. A use inside
/// a `pub fn` of those crates counts only once that function is itself reached
pub(super) fn check_reachable(root: &Path, found: &mut Found) {
    let mut fns: Vec<PublicFn> = Vec::new();
    let mut names = TypeNames::default();
    let mut live = BTreeSet::new();
    for crate_dir in REACHABLE_CRATES {
        let src = root.join(crate_dir).join("src");
        if crate_roots(&src).is_empty() {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, &src),
                None,
                "has no lib.rs or main.rs, so the unreached-function rule reads nothing; update \
                 REACHABLE_CRATES in xtask/src/arch/rules.rs if the crate moved"
                    .to_owned(),
            );
        }
    }
    for src in workspace_sources(root, "unreached-function", found) {
        let dir = src.parent().map(|p| rel(root, p)).unwrap_or_default();
        let checked = REACHABLE_CRATES.iter().find(|c| dir == Path::new(c));
        for (path, streams) in production_tokens(root, &src, Omit::TestsAndProofs, found) {
            for ts in streams {
                let owner = fn_owner(&ts);
                let this = match &owner {
                    FnOwner::Type(ty) => Some(ty.as_str()),
                    FnOwner::Module | FnOwner::Macro => None,
                };
                let mut toks = Vec::new();
                flatten(ts, &mut toks, true);
                renames(&toks, &mut names.renamed);
                let mut from = 0;
                for (span, at) in checked.map(|_| public_fns(&toks)).unwrap_or_default() {
                    fn_uses(&toks[from..span.start], this, &mut live);
                    from = span.end;
                    let mut uses = BTreeSet::new();
                    fn_uses(&toks[at + 1..span.end], this, &mut uses);
                    if let (Some(crate_dir), Some((name, line))) = (checked, ident_at(&toks, at)) {
                        fns.push(PublicFn {
                            crate_dir,
                            path: path.clone(),
                            line,
                            name: name.to_owned(),
                            owner: owner.clone(),
                            uses,
                        });
                    }
                }
                fn_uses(&toks[from..], this, &mut live);
            }
        }
    }
    names.owners = fns
        .iter()
        .filter_map(|f| match &f.owner {
            FnOwner::Type(ty) => Some(ty.clone()),
            FnOwner::Module | FnOwner::Macro => None,
        })
        .collect();

    let mut reached_fns: Vec<PublicFn> = Vec::new();
    let mut work: Vec<FnUse> = live.iter().cloned().collect();
    while let Some(used) = work.pop() {
        let (reached, rest): (Vec<_>, Vec<_>) =
            fns.into_iter().partition(|f| names.can_name(&used, f));
        fns = rest;
        for next in reached.iter().flat_map(|f| &f.uses) {
            if live.insert(next.clone()) {
                work.push(next.clone());
            }
        }
        reached_fns.extend(reached);
    }
    let mut unreached: BTreeMap<(&'static str, PathBuf), Vec<PublicFn>> = BTreeMap::new();
    for helper in TEST_HELPERS {
        let is_helper = |f: &PublicFn| f.to_string() == helper.function;
        let stale = if reached_fns.iter().any(is_helper) {
            "production code reaches it"
        } else if let Some(at) = fns.iter().position(is_helper) {
            let f = fns.remove(at);
            if file_names(&root.join(helper.used_by), &f.name) {
                continue;
            }
            "this file does not name it, so delete the function too"
        } else {
            "no checked crate defines it"
        };
        found.at_path(
            RuleKind::StaleTestHelper {
                function: helper.function,
            },
            Path::new(helper.used_by),
            None,
            format!(
                "remove the entry for `{}` from TEST_HELPERS in xtask/src/arch/rules.rs: {stale}",
                helper.function
            ),
        );
    }
    for f in fns {
        unreached
            .entry((f.crate_dir, f.path.clone()))
            .or_default()
            .push(f);
    }
    for ((crate_dir, path), fns) in unreached {
        let named: Vec<String> = fns.iter().map(|f| format!("`{f}`")).collect();
        let reason = format!(
            "no production code reaches {}; delete each with its tests and proofs, or make \
             production call it instead of its own copy of the rule",
            named.join(", ")
        );
        for f in fns {
            found.at_path(
                RuleKind::UnreachedFunction { crate_dir },
                &path,
                Some(f.line),
                reason.clone(),
            );
        }
    }
}
