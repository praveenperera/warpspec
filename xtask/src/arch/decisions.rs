//! Matches that must name every decision variant, however the file spells the type

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::str::FromStr;

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::{ParseStream, Parser};
use syn::spanned::Spanned;
use syn::{Item, Pat, Token, UseTree};

use super::report::{Found, RuleKind};
use super::rules::{DECISION_SURFACES, DecisionSurface, EXEMPT_FUNCTIONS};
use super::scan::{Tok, flatten, ident_at};

/// The names one file gives decision types and their variants
#[derive(Clone, Default, PartialEq, Eq)]
struct Spelling {
    /// The types, with every rename, alias and `Self` inside their own impls
    types: BTreeSet<String>,
    /// Variants imported by name
    variants: BTreeSet<String>,
    /// Whether a glob import brings in every variant
    glob: bool,
}

impl Spelling {
    fn import(&mut self, parent: Option<&str>, tree: &UseTree) {
        let of_decision = parent.is_some_and(|name| self.types.contains(name));
        match tree {
            UseTree::Path(path) => self.import(Some(&path.ident.to_string()), &path.tree),
            UseTree::Group(group) => {
                for tree in &group.items {
                    self.import(parent, tree);
                }
            }
            UseTree::Name(name) if of_decision => {
                self.variants.insert(name.ident.to_string());
            }
            UseTree::Name(_) => {}
            UseTree::Rename(rename) => {
                let new = rename.rename.to_string();
                if self.types.contains(&rename.ident.to_string())
                    || of_decision && rename.ident == "self"
                {
                    self.types.insert(new);
                } else if of_decision {
                    self.variants.insert(new);
                }
            }
            UseTree::Glob(_) => self.glob |= of_decision,
        }
    }

    fn learn(&mut self, input: ParseStream<'_>) -> syn::Result<()> {
        while !input.is_empty() {
            if input.peek(Token![use])
                && let Ok(item) = input.fork().parse::<syn::ItemUse>()
            {
                self.import(None, &item.tree);
            } else if input.peek(Token![type])
                && let Ok(item) = input.fork().parse::<syn::ItemType>()
                && self.names_type(&item.ty)
            {
                self.types.insert(item.ident.to_string());
            }
            if let TokenTree::Group(group) = input.parse()? {
                (|input: ParseStream<'_>| self.learn(input)).parse2(group.stream())?;
            }
        }
        Ok(())
    }

    fn names_type(&self, ty: &syn::Type) -> bool {
        matches!(ty, syn::Type::Path(ty) if ty
            .path
            .segments
            .last()
            .is_some_and(|s| self.types.contains(&s.ident.to_string())))
    }

    fn bare_variant(&self, name: &str) -> bool {
        self.variants.contains(name)
            || self.glob
                && name.starts_with(|c: char| c.is_ascii_uppercase())
                && !["Some", "None", "Ok", "Err"].contains(&name)
    }

    fn names_variant(&self, path: &syn::Path) -> bool {
        let mut names = path.segments.iter().rev().map(|s| s.ident.to_string());
        match (names.next(), names.next()) {
            (Some(_), Some(ty)) => self.types.contains(&ty),
            (Some(variant), None) => self.bare_variant(&variant),
            (None, _) => false,
        }
    }

    /// Whether `pat` names a variant, recording each wrapper such as `Some` it is inside
    fn selects(&self, pat: &Pat, wrappers: &mut BTreeSet<String>) -> bool {
        match pat {
            Pat::Path(p) => self.names_variant(&p.path),
            Pat::Struct(p) => self.names_variant(&p.path),
            Pat::TupleStruct(p) => {
                if self.names_variant(&p.path) {
                    return true;
                }
                let inside = self.any_selects(&p.elems, wrappers);
                if inside {
                    wrappers.insert(p.path.to_token_stream().to_string());
                }
                inside
            }
            Pat::Or(p) => self.any_selects(&p.cases, wrappers),
            Pat::Tuple(p) => self.any_selects(&p.elems, wrappers),
            Pat::Reference(p) => self.selects(&p.pat, wrappers),
            Pat::Paren(p) => self.selects(&p.pat, wrappers),
            Pat::Ident(p) => match &p.subpat {
                Some((_, pat)) => self.selects(pat, wrappers),
                None => self.bare_variant(&p.ident.to_string()),
            },
            _ => false,
        }
    }

    fn any_selects<'a>(
        &self,
        pats: impl IntoIterator<Item = &'a Pat>,
        wrappers: &mut BTreeSet<String>,
    ) -> bool {
        // every pattern is read, so each wrapper is recorded
        pats.into_iter()
            .fold(false, |found, pat| self.selects(pat, wrappers) | found)
    }

    /// Whether `pat` takes every variant that no earlier arm named
    fn takes_rest(&self, pat: &Pat, wrappers: &BTreeSet<String>) -> bool {
        match pat {
            Pat::Wild(_) | Pat::Rest(_) => true,
            Pat::Ident(p) => match &p.subpat {
                Some((_, pat)) => self.takes_rest(pat, wrappers),
                None => {
                    let name = p.ident.to_string();
                    !self.bare_variant(&name)
                        && name.starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
                }
            },
            Pat::Tuple(p) => p.elems.iter().all(|pat| self.takes_rest(pat, wrappers)),
            Pat::TupleStruct(p) => {
                wrappers.contains(&p.path.to_token_stream().to_string())
                    && p.elems.iter().all(|pat| self.takes_rest(pat, wrappers))
            }
            Pat::Or(p) => p.cases.iter().any(|pat| self.takes_rest(pat, wrappers)),
            Pat::Reference(p) => self.takes_rest(&p.pat, wrappers),
            Pat::Paren(p) => self.takes_rest(&p.pat, wrappers),
            _ => false,
        }
    }

    /// Adds the line of every arm of a decision match that takes the rest
    fn scan(&self, input: ParseStream<'_>, lines: &mut Vec<usize>) -> syn::Result<()> {
        while !input.is_empty() {
            if input.peek(Token![impl]) {
                let fork = input.fork();
                if let Ok(item) = fork.parse::<syn::ItemImpl>()
                    && self.names_type(&item.self_ty)
                {
                    let mut inside = self.clone();
                    inside.types.insert("Self".into());
                    for item in &item.items {
                        (|input: ParseStream<'_>| inside.scan(input, lines))
                            .parse2(item.to_token_stream())?;
                    }
                    input.parse::<syn::ItemImpl>()?;
                    continue;
                }
            }
            if input.peek(Token![match])
                && let Ok(expr) = input.fork().parse::<syn::ExprMatch>()
            {
                let mut wrappers = BTreeSet::new();
                if self.any_selects(expr.arms.iter().map(|arm| &arm.pat), &mut wrappers) {
                    lines.extend(
                        expr.arms
                            .iter()
                            .filter(|arm| self.takes_rest(&arm.pat, &wrappers))
                            .map(|arm| arm.pat.span().start().line),
                    );
                }
            }
            if let TokenTree::Group(group) = input.parse()? {
                (|input: ParseStream<'_>| self.scan(input, lines)).parse2(group.stream())?;
            }
        }
        Ok(())
    }
}

impl DecisionSurface {
    fn covers(&self, path: &Path) -> bool {
        let module = path.with_extension("");
        self.modules.iter().any(|m| module.starts_with(m))
    }
}

/// The names of the decision types the register binds the file at `path` to
fn decision_names(path: &Path) -> BTreeSet<&'static str> {
    DECISION_SURFACES
        .iter()
        .filter(|surface| surface.covers(path))
        .flat_map(|surface| surface.decisions.iter().map(|d| d.name))
        .collect()
}

/// Whether `text` holds one of `keywords` followed by `name`
fn introduces(text: &str, keywords: &[&str], name: &str) -> bool {
    let mut toks = Vec::new();
    if let Ok(ts) = TokenStream::from_str(text) {
        flatten(ts, &mut toks, true);
    }
    (1..toks.len()).any(|i| {
        ident_at(&toks, i).is_some_and(|(s, _)| s == name)
            && ident_at(&toks, i - 1).is_some_and(|(s, _)| keywords.contains(&s))
    })
}

/// Checks that each module, type and exempt function the register names still exists, since a
/// rule for one that moved would match nothing and pass
pub(super) fn check_register(root: &Path, found: &mut Found) {
    let mut gone = |path: &str, why: String| {
        found.at_path(RuleKind::MissingSource, Path::new(path), None, why);
    };
    let names = |file: &str, keywords: &[&str], name: &str| {
        fs::read_to_string(root.join(file)).is_ok_and(|text| introduces(&text, keywords, name))
    };
    for surface in DECISION_SURFACES {
        for module in surface.modules {
            let file = format!("{module}.rs");
            if !root.join(&file).is_file() && !root.join(module).is_dir() {
                gone(
                    &file,
                    "decides an outcome but is gone; update DECISION_SURFACES in \
                     xtask/src/arch/rules.rs if the module moved"
                        .into(),
                );
            }
        }
        for decision in surface.decisions {
            if !names(decision.named_in, &["enum", "struct", "as"], decision.name) {
                gone(
                    decision.named_in,
                    format!(
                        "no longer names the decision type {}; update its entry in \
                         xtask/src/arch/rules.rs if the type moved or was renamed",
                        decision.name
                    ),
                );
            }
        }
    }
    for exempt in EXEMPT_FUNCTIONS {
        if !names(exempt.file, &["fn"], exempt.function) {
            gone(
                exempt.file,
                format!(
                    "no longer defines {}; remove it from EXEMPT_FUNCTIONS in \
                     xtask/src/arch/rules.rs",
                    exempt.function
                ),
            );
        }
    }
}

/// Whether `item` of the file at `path` is a function the register exempts
fn is_exempt(path: &Path, item: &TokenStream) -> bool {
    let mut names = EXEMPT_FUNCTIONS
        .iter()
        .filter(|e| path == Path::new(e.file))
        .map(|e| e.function)
        .peekable();
    names.peek().is_some()
        && matches!(syn::parse2(item.clone()), Ok(Item::Fn(f)) if names.any(|name| f.sig.ident == name))
}

pub(super) fn check_decisions(
    path: &Path,
    streams: Vec<TokenStream>,
    toks: &[Tok],
    found: &mut Found,
) {
    let decisions = decision_names(path);
    if !toks
        .iter()
        .any(|t| matches!(t, Tok::Ident(name, _) if decisions.contains(name.as_str())))
    {
        return;
    }
    let mut spelling = Spelling {
        types: decisions.iter().map(|name| name.to_string()).collect(),
        ..Spelling::default()
    };
    // an alias can name a later alias
    loop {
        let before = spelling.clone();
        for ts in &streams {
            (|input: ParseStream<'_>| spelling.learn(input))
                .parse2(ts.clone())
                .expect("token tree");
        }
        if spelling == before {
            break;
        }
    }
    let mut lines = Vec::new();
    for ts in streams {
        if is_exempt(path, &ts) {
            continue;
        }
        (|input: ParseStream<'_>| spelling.scan(input, &mut lines))
            .parse2(ts)
            .expect("token tree");
    }
    for line in lines {
        found.at_path(
            RuleKind::WildcardDecision,
            path,
            Some(line),
            "name each decision variant instead of using a wildcard".into(),
        );
    }
}
