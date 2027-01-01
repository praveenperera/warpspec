//! Retired modules and the jobs one module does

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use proc_macro2::Delimiter;
use syn::Item;

use super::decisions::check_decisions;
use super::report::{Found, RuleKind};
use super::rules::{Pattern, RETIRED_MODULES, SINGLE_OWNERS, Scope, SingleOwner};
use super::scan::{
    Omit, Tok, crate_roots, flatten, ident_at, paren_at, parse, path_pairs, path_sep_at,
    production_tokens, punct_at, rel, workspace_sources,
};

pub(super) fn check_retired(root: &Path, found: &mut Found) {
    for retired in RETIRED_MODULES {
        let rule = RuleKind::RetiredModule {
            crate_dir: retired.crate_dir,
            module: retired.module,
        };
        let src = root.join(retired.crate_dir).join("src");
        for candidate in [
            src.join(format!("{}.rs", retired.module)),
            src.join(retired.module),
        ] {
            if candidate.exists() {
                found.at_path(
                    rule,
                    &rel(root, &candidate),
                    None,
                    format!(
                        "the {} module is retired: {}",
                        retired.module, retired.owner
                    ),
                );
            }
        }
        let roots = crate_roots(&src);
        if roots.is_empty() {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, &src),
                None,
                format!(
                    "has no lib.rs or main.rs, so the retired {} module rule reads nothing; \
                     update RETIRED_MODULES in xtask/src/arch/rules.rs if the crate moved",
                    retired.module
                ),
            );
        }
        for crate_root in roots {
            let Some((_, file)) = parse(root, &crate_root, found) else {
                continue;
            };
            for item in &file.items {
                if let Item::Mod(m) = item
                    && m.ident == retired.module
                {
                    found.at_path(
                        rule,
                        &rel(root, &crate_root),
                        Some(m.ident.span().start().line),
                        format!(
                            "declares the retired {} module: {}",
                            retired.module, retired.owner
                        ),
                    );
                }
            }
        }
    }
}

/// The `src` directories `scope` reads, each with crate roots, relative paths reported
/// missing where a crate the rule names is gone
pub(super) fn scope_sources(root: &Path, rule: &SingleOwner, found: &mut Found) -> Vec<PathBuf> {
    let missing = |found: &mut Found, src: &Path, what: String| {
        found.at_path(RuleKind::MissingSource, &rel(root, src), None, what);
    };
    match rule.scope {
        Scope::Crate(dir) => {
            let src = if dir == "." {
                root.join("src")
            } else {
                root.join(dir).join("src")
            };
            if crate_roots(&src).is_empty() {
                missing(
                    found,
                    &src,
                    format!(
                        "has no lib.rs or main.rs, so the {} rule reads nothing; update \
                         SINGLE_OWNERS in xtask/src/arch/rules.rs if the crate moved",
                        rule.job
                    ),
                );
                return Vec::new();
            }
            vec![src]
        }
        Scope::Workspace => workspace_sources(root, rule.job, found),
    }
}

/// What `pattern` looks like, for the report
pub(super) fn shown(pattern: Pattern) -> String {
    match pattern {
        Pattern::Enum(name) => format!("enum {name}"),
        Pattern::Struct(name) => format!("struct {name}"),
        Pattern::Function(name) => format!("fn {name}"),
        Pattern::Ident(name) => format!("`{name}`"),
        Pattern::Path(a, b) => format!("`{a}::{b}`"),
        Pattern::PathFrom(a) => format!("a path through `{a}::`"),
        Pattern::Field { base, field, .. } => format!("a read of `{base}.{field}`"),
        Pattern::Method { receiver, methods } => {
            format!("`{receiver}.{}(..)`", methods.join("|"))
        }
        Pattern::DistinctFromLength => "a collection length as the distinct count".into(),
        Pattern::Macro(name) => format!("`{name}!`"),
    }
}

/// The lines where `pattern` matches `toks`
pub(super) fn pattern_lines(toks: &[Tok], pattern: Pattern) -> Vec<usize> {
    let ident_is = |i: usize, name: &str| ident_at(toks, i).filter(|(s, _)| *s == name);
    let one_of =
        |i: usize, names: &[&str]| ident_at(toks, i).is_some_and(|(s, _)| names.contains(&s));
    let defined = |keyword: &str, name: &str| {
        (0..toks.len())
            .filter_map(|i| {
                ident_is(i, keyword)?;
                ident_is(i + 1, name).map(|(_, line)| line)
            })
            .collect()
    };
    match pattern {
        Pattern::Enum(name) => defined("enum", name),
        Pattern::Struct(name) => defined("struct", name),
        Pattern::Function(name) => defined("fn", name),
        Pattern::Path(a, b) => path_pairs(toks, a, b),
        Pattern::Ident(name) => (0..toks.len())
            .filter_map(|i| ident_is(i, name).map(|(_, line)| line))
            .collect(),
        Pattern::PathFrom(a) => (0..toks.len())
            .filter_map(|i| {
                let (_, line) = ident_is(i, a)?;
                let next = toks.get(i + 3);
                (path_sep_at(toks, i + 1)
                    && matches!(next, Some(Tok::Ident(..) | Tok::Open(Delimiter::Brace))))
                .then_some(line)
            })
            .collect(),
        Pattern::Field {
            base,
            field,
            presence,
        } => (0..toks.len())
            .filter_map(|i| {
                ident_is(i, base)?;
                let (_, line) = ident_is(i + 2, field).filter(|_| punct_at(toks, i + 1, '.'))?;
                let tests_presence =
                    punct_at(toks, i + 3, '.') && one_of(i + 4, presence) && paren_at(toks, i + 5);
                (!tests_presence).then_some(line)
            })
            .collect(),
        Pattern::Method { receiver, methods } => (0..toks.len())
            .filter_map(|i| {
                let (_, line) = ident_is(i, receiver)?;
                (punct_at(toks, i + 1, '.') && one_of(i + 2, methods) && paren_at(toks, i + 3))
                    .then_some(line)
            })
            .collect(),
        Pattern::DistinctFromLength => (0..toks.len())
            .filter_map(|i| {
                let (_, line) = ident_is(i, "distinct")?;
                let assigns = (punct_at(toks, i + 1, '=') && !punct_at(toks, i + 2, '='))
                    || (punct_at(toks, i + 1, ':') && !path_sep_at(toks, i + 1))
                    || (punct_at(toks, i + 1, '.')
                        && one_of(i + 2, &["set", "replace"])
                        && paren_at(toks, i + 3));
                if !assigns {
                    return None;
                }
                (i + 2..toks.len())
                    .take_while(|&j| !punct_at(toks, j, ';') && !punct_at(toks, j, ','))
                    .any(|j| {
                        punct_at(toks, j, '.')
                            && ident_is(j + 1, "len").is_some()
                            && paren_at(toks, j + 2)
                    })
                    .then_some(line)
            })
            .collect(),
        Pattern::Macro(name) => (0..toks.len())
            .filter_map(|i| {
                let (_, line) = ident_is(i, name)?;
                let called =
                    punct_at(toks, i + 1, '!') && matches!(toks.get(i + 2), Some(Tok::Open(_)));
                called.then_some(line)
            })
            .collect(),
    }
}

pub(super) fn check_single_owners(root: &Path, found: &mut Found) {
    let mut tokens: BTreeMap<PathBuf, BTreeMap<PathBuf, Vec<Tok>>> = BTreeMap::new();
    for rule in SINGLE_OWNERS {
        let kind = RuleKind::SingleOwner { job: rule.job };
        for src in scope_sources(root, rule, found) {
            if !tokens.contains_key(&src) {
                let files = production_tokens(root, &src, Omit::Tests, found)
                    .into_iter()
                    .map(|(path, streams)| {
                        let mut toks = Vec::new();
                        for ts in &streams {
                            flatten(ts.clone(), &mut toks, true);
                        }
                        check_decisions(&path, streams, &toks, found);
                        (path, toks)
                    })
                    .collect();
                tokens.insert(src.clone(), files);
            }
            for (path, toks) in &tokens[&src] {
                if rule.owners.iter().any(|o| path == Path::new(o)) {
                    continue;
                }
                for &pattern in rule.patterns {
                    for line in pattern_lines(toks, pattern) {
                        found.at_path(
                            kind,
                            path,
                            Some(line),
                            format!(
                                "{} outside {}: {}",
                                shown(pattern),
                                rule.owners.join(", "),
                                rule.why
                            ),
                        );
                    }
                }
            }
        }
    }
}
