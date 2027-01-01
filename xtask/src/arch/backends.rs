//! Compiled backends, which never walk slots themselves

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use proc_macro2::TokenStream;

use super::report::{Found, RuleKind};
use super::rules::{BACKEND_CRATES, BUILD_DECODERS, SLOT_FUNCTIONS};
use super::scan::{
    Omit, Tok, crate_roots, flatten, ident_at, literal_text, production_tokens, rel,
};

pub(super) fn check_backends(root: &Path, found: &mut Found) {
    for crate_dir in BACKEND_CRATES {
        let src = root.join(crate_dir).join("src");
        if crate_roots(&src).is_empty() {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, &src),
                None,
                "has no lib.rs or main.rs, so the trace-walking rule reads nothing; update \
                 BACKEND_CRATES in xtask/src/arch/rules.rs if the backend moved"
                    .to_owned(),
            );
            continue;
        }
        let mut seen = BTreeSet::new();
        for (path, streams) in production_tokens(root, &src, Omit::Tests, found) {
            let mut toks = Vec::new();
            for ts in streams {
                flatten(ts, &mut toks, true);
            }
            scan_backend_file(root, &path, &toks, &mut seen, found);
        }
    }
}

/// Scans `toks`, the production code of `path`, and every file it pulls in with
/// `include!`, which the module walk does not see
pub(super) fn scan_backend_file(
    root: &Path,
    path: &Path,
    toks: &[Tok],
    seen: &mut BTreeSet<PathBuf>,
    found: &mut Found,
) {
    scan_backend(path, toks, found);
    for (include, line) in includes(toks) {
        let Include::File(target) = include else {
            found.at_path(
                RuleKind::MissingSource,
                path,
                Some(line),
                "includes a file by a computed path, which no backend rule can follow; \
                 include it by a literal path or declare it as a module"
                    .to_owned(),
            );
            continue;
        };
        let included = rel(
            root,
            &root.join(path).parent().unwrap_or(root).join(&target),
        );
        if !seen.insert(included.clone()) {
            continue;
        }
        let text = match fs::read_to_string(root.join(&included)) {
            Ok(text) => text,
            Err(e) => {
                found.at_path(
                    RuleKind::MissingSource,
                    path,
                    Some(line),
                    format!("includes `{target}`, which cannot be read, so no backend rule reads it: {e}"),
                );
                continue;
            }
        };
        match TokenStream::from_str(&text) {
            Ok(ts) => {
                let mut inner = Vec::new();
                flatten(ts, &mut inner, true);
                scan_backend_file(root, &included, &inner, seen, found);
            }
            Err(e) => found.at_path(
                RuleKind::UnparsableSource,
                &included,
                None,
                format!("does not lex: {e}"),
            ),
        }
    }
}

/// What an `include!` in a backend's production code pulls in
pub(super) enum Include {
    /// A path literal, relative to the including file
    File(String),
    /// A path a macro computes (`concat!(env!(..), ..)`), which the check cannot follow
    Computed,
}

/// Each `include!` in `toks`, with its line
pub(super) fn includes(toks: &[Tok]) -> Vec<(Include, usize)> {
    let mut out = Vec::new();
    for i in 0..toks.len() {
        let Some(("include", line)) = ident_at(toks, i) else {
            continue;
        };
        if !matches!(
            (toks.get(i + 1), toks.get(i + 2)),
            (Some(Tok::Punct('!', _)), Some(Tok::Open(_)))
        ) {
            continue;
        }
        let file = match (toks.get(i + 3), toks.get(i + 4)) {
            (Some(Tok::Lit(lit, _)), Some(Tok::Close)) => syn::parse_str::<syn::LitStr>(lit)
                .ok()
                .map(|target| target.value()),
            _ => None,
        };
        out.push((file.map_or(Include::Computed, Include::File), line));
    }
    out
}

pub(super) fn scan_backend(path: &Path, toks: &[Tok], found: &mut Found) {
    for tok in toks {
        match tok {
            Tok::Ident(name, line) => {
                if let Some(&symbol) = BUILD_DECODERS.iter().find(|d| **d == name) {
                    found.at_path(
                        RuleKind::BackendBuildDecode { symbol },
                        path,
                        Some(*line),
                        format!(
                            "decodes build's packed result with `{symbol}`; a compiled backend \
                             runs the traced successors warpspec-lir lowers once instead of \
                             reading slot results itself"
                        ),
                    );
                }
            }
            // naming a slot function is how a backend finds it to drive it, whatever the
            // lookup (`func`, `get`, a JIT symbol, a name comparison)
            Tok::Lit(lit, line) => {
                let Some(value) = literal_text(lit) else {
                    continue;
                };
                if let Some(&slot) = SLOT_FUNCTIONS.iter().find(|s| **s == value) {
                    found.at_path(
                        RuleKind::BackendSlotWalk { slot },
                        path,
                        Some(*line),
                        format!(
                            "names the slot function `{slot}` to drive a model's slots itself; a \
                             compiled backend runs the traced successors warpspec-lir lowers once"
                        ),
                    );
                }
            }
            _ => {}
        }
    }
}
