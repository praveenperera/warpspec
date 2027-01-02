//! Static policy guardrails: single-owner environment variable reads and forbidden
//! `#[derive(Default)]` on soundness, dispatch, and admission policy types

use std::collections::BTreeMap;
use std::path::Path;

use syn::punctuated::Punctuated;
use syn::{Attribute, Item, Meta, Token};

use super::report::{Found, RuleKind};
use super::rules::{ENV_VAR_OWNERS, FORBIDDEN_DEFAULT_DERIVES};
use super::scan::{
    Omit, Tok, flatten, parse, path_pairs, production_tokens, use_leaves, workspace_sources,
};

/// The functions of `std::env` that read environment variables
const ENV_READS: &[&str] = &["var", "var_os", "vars", "vars_os"];

/// Each production read of an environment variable among `toks`, and each `use` that lets one
/// pass under a name this cannot see: a glob of `std::env`, or a rename of it or of `std`
fn env_reads(toks: &[Tok]) -> BTreeMap<String, Vec<usize>> {
    let mut reads = BTreeMap::new();
    for name in ENV_READS {
        let lines = path_pairs(toks, "env", name);
        if !lines.is_empty() {
            reads.insert(format!("env::{name}"), lines);
        }
    }
    for leaf in use_leaves(toks) {
        let path: Vec<&str> = leaf.path.iter().map(String::as_str).collect();
        let hides = match path.as_slice() {
            ["std", "env", "*"] => true,
            ["std"] | ["std", "self" | "env"] | ["std", "env", "self"] => leaf.renamed,
            _ => false,
        };
        if hides {
            let rename = if leaf.renamed { " as" } else { "" };
            reads
                .entry(format!("use {}{rename}", path.join("::")))
                .or_default()
                .push(leaf.line);
        }
    }
    reads
}

/// Flags any production read of an environment variable outside [`ENV_VAR_OWNERS`]
pub(super) fn check_env_owners(root: &Path, found: &mut Found) {
    for src in workspace_sources(root, "env-var-owner", found) {
        for (path, streams) in production_tokens(root, &src, Omit::Tests, found) {
            if ENV_VAR_OWNERS.iter().any(|o| path == Path::new(o.file)) {
                continue;
            }
            let mut toks = Vec::new();
            for ts in streams {
                flatten(ts, &mut toks, true);
            }
            let hint = ENV_VAR_OWNERS
                .iter()
                .find(|o| {
                    let owner_dir = Path::new(o.file).parent();
                    owner_dir.is_some() && path.parent() == owner_dir
                })
                .map(|o| format!(" (sibling owner `{}`: {})", o.file, o.why))
                .unwrap_or_default();
            for (name, lines) in env_reads(&toks) {
                for line in lines {
                    found.at_path(
                        RuleKind::UnownedEnvRead,
                        &path,
                        Some(line),
                        format!(
                            "`{name}` outside ENV_VAR_OWNERS; route environment \
                             parsing through a single-owner config/env module{hint} or register \
                             the owner in xtask/src/arch/rules.rs"
                        ),
                    );
                }
            }
        }
    }
}

/// Flags any policy struct or enum in [`FORBIDDEN_DEFAULT_DERIVES`] that derives `Default`
pub(super) fn check_forbidden_defaults(root: &Path, found: &mut Found) {
    for rule in FORBIDDEN_DEFAULT_DERIVES {
        let path = root.join(rule.file);
        if !path.is_file() {
            found.at_path(
                RuleKind::MissingSource,
                Path::new(rule.file),
                None,
                format!(
                    "policy file defining `{}` is missing; update FORBIDDEN_DEFAULT_DERIVES in \
                     xtask/src/arch/rules.rs if it moved",
                    rule.type_name
                ),
            );
            continue;
        }
        let Some((_, file)) = parse(root, &path, found) else {
            continue;
        };
        match find_policy_type(&file.items, rule.type_name) {
            PolicyTypeState::Missing => {
                found.at_path(
                    RuleKind::MissingSource,
                    Path::new(rule.file),
                    None,
                    format!(
                        "policy type `{}` is missing from {}; update FORBIDDEN_DEFAULT_DERIVES \
                         in xtask/src/arch/rules.rs if it was renamed",
                        rule.type_name, rule.file
                    ),
                );
            }
            PolicyTypeState::Clean => {}
            PolicyTypeState::DerivesDefault(line) => {
                found.at_path(
                    RuleKind::ForbiddenDefaultDerive {
                        type_name: rule.type_name,
                    },
                    Path::new(rule.file),
                    Some(line),
                    format!(
                        "`{}` must not `#[derive(Default)]`: {}",
                        rule.type_name, rule.why
                    ),
                );
            }
        }
    }
}

enum PolicyTypeState {
    Missing,
    Clean,
    DerivesDefault(usize),
}

fn find_policy_type(items: &[Item], type_name: &str) -> PolicyTypeState {
    for item in items {
        let attrs = match item {
            Item::Struct(s) if !Omit::Tests.omits(&s.attrs) && s.ident == type_name => &s.attrs,
            Item::Enum(e) if !Omit::Tests.omits(&e.attrs) && e.ident == type_name => &e.attrs,
            Item::Mod(m) if !Omit::Tests.omits(&m.attrs) => {
                if let Some((_, inner)) = &m.content {
                    let state = find_policy_type(inner, type_name);
                    if !matches!(state, PolicyTypeState::Missing) {
                        return state;
                    }
                }
                continue;
            }
            _ => continue,
        };
        return match default_derive_line(attrs) {
            Some(line) => PolicyTypeState::DerivesDefault(line),
            None => PolicyTypeState::Clean,
        };
    }
    PolicyTypeState::Missing
}

fn default_derive_line(attrs: &[Attribute]) -> Option<usize> {
    for attr in attrs {
        if !attr.path().is_ident("derive") {
            continue;
        }
        let Meta::List(list) = &attr.meta else {
            continue;
        };
        let Ok(paths) = list.parse_args_with(Punctuated::<syn::Path, Token![,]>::parse_terminated)
        else {
            continue;
        };
        for path in paths {
            if let Some(last) = path.segments.last()
                && last.ident == "Default"
            {
                return Some(last.ident.span().start().line);
            }
        }
    }
    None
}
