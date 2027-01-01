//! Repository paths the rules and the docs cite

use std::fs;
use std::path::{Path, PathBuf};

use super::decisions::check_register;
use super::report::{Found, RuleKind};
use super::rules::{SINGLE_OWNERS, SOURCE_DIRS};
use super::scan::rel;

/// Checks that every owner and decision a rule names and every source the contributor docs cite exists
pub(super) fn navigation(root: &Path, found: &mut Found) {
    for rule in SINGLE_OWNERS {
        for owner in rule.owners {
            if !root.join(owner).is_file() {
                found.at_path(
                    RuleKind::MissingSource,
                    Path::new(owner),
                    None,
                    format!(
                        "owns the {} job but is gone; update SINGLE_OWNERS in \
                         xtask/src/arch/rules.rs if the job moved",
                        rule.job
                    ),
                );
            }
        }
    }
    check_register(root, found);
    check_agents(root, found);
    check_architecture(root, found);
    check_readmes(root, found);
}

/// Reads a document the rules need, or records that it is gone
fn document(root: &Path, doc: &Path, found: &mut Found) -> Option<String> {
    fs::read_to_string(root.join(doc))
        .map_err(|e| found.at_path(RuleKind::MissingSource, doc, None, e.to_string()))
        .ok()
}

/// Calls `missing` for each path-like word of `text`, and records the ones it is true for. A
/// word that a `*` ends is a pattern, and `missing` gets it as the start of a name
fn check_words(doc: &Path, text: &str, found: &mut Found, missing: impl Fn(Cited<'_>) -> bool) {
    for (line, text) in text.lines().enumerate() {
        let mut rest = text;
        while !rest.is_empty() {
            let end = rest
                .find(|c: char| !c.is_ascii_alphanumeric() && !"/._-".contains(c))
                .unwrap_or(rest.len());
            let (word, after) = rest.split_at(end);
            let path = word.trim_end_matches('.');
            let cited = if after.starts_with('*') {
                Cited::Prefix(word)
            } else {
                Cited::Path(path)
            };
            if missing(cited) {
                found.at_path(
                    RuleKind::MissingSource,
                    doc,
                    Some(line + 1),
                    format!("cites missing path {path}"),
                );
            }
            rest = after.strip_prefix(|_: char| true).unwrap_or("");
        }
    }
}

/// A path a document spells
#[derive(Clone, Copy)]
enum Cited<'a> {
    Path(&'a str),
    /// The part of a pattern before its `*`
    Prefix(&'a str),
}

impl<'a> Cited<'a> {
    fn text(self) -> &'a str {
        match self {
            Self::Path(text) | Self::Prefix(text) => text,
        }
    }

    /// Whether the path, or something a pattern can match, is under `dir`
    fn exists_in(self, dir: &Path) -> bool {
        match self {
            Self::Path(path) => dir.join(path).exists(),
            Self::Prefix(prefix) => {
                let (parent, stem) = prefix.rsplit_once('/').unwrap_or(("", prefix));
                fs::read_dir(dir.join(parent)).is_ok_and(|entries| {
                    entries
                        .flatten()
                        .any(|e| e.file_name().to_string_lossy().starts_with(stem))
                })
            }
        }
    }
}

/// Every path in `AGENTS.md` is relative to the checkout
fn check_agents(root: &Path, found: &mut Found) {
    let doc = Path::new("AGENTS.md");
    let Some(text) = document(root, doc, found) else {
        return;
    };
    check_words(doc, &text, found, |word| {
        let path = word.text();
        let cited = path.split_once('/').is_some_and(|(dir, rest)| {
            !dir.is_empty() && (root.join(dir).is_dir() || rest.contains('.') || rest.contains('/'))
        }) || matches!(
            Path::new(path).extension().and_then(|ext| ext.to_str()),
            Some("rs" | "md" | "toml" | "json" | "yml" | "yaml" | "py" | "sh" | "tla" | "cfg")
        );
        cited && !word.exists_in(root)
    });
}

fn in_source_dir(path: &str) -> bool {
    path.split_once('/')
        .is_some_and(|(dir, rest)| SOURCE_DIRS.contains(&dir) && !rest.is_empty())
}

/// `docs/architecture.md` describes the crates one section at a time, so a path in it that
/// starts at one of [`SOURCE_DIRS`] is relative to the checkout or to the section's crate. A
/// model under `specs` may leave out its extension, and a `target` directory holds build outputs
fn check_architecture(root: &Path, found: &mut Found) {
    let doc = Path::new("docs/architecture.md");
    let Some(text) = document(root, doc, found) else {
        return;
    };
    let crates: Vec<PathBuf> = fs::read_dir(root.join("crates"))
        .map(|entries| entries.flatten().map(|entry| entry.path()).collect())
        .unwrap_or_default();
    check_words(doc, &text, found, |word| {
        let path = word.text();
        in_source_dir(path)
            && !path.split('/').any(|part| part == "target")
            && !word.exists_in(root)
            && !crates.iter().any(|dir| word.exists_in(dir))
            && !(path.starts_with("specs/") && root.join(format!("{path}.tla")).is_file())
    });
}

/// The READMEs that map the code for a reader cite live sources. A path starts at one of
/// [`SOURCE_DIRS`] and is relative to the checkout or, in a crate's README, to the crate.
/// Build outputs and downloads are no sources and may be absent
fn check_readmes(root: &Path, found: &mut Found) {
    let mut docs = vec![PathBuf::from("README.md"), PathBuf::from("src/README.md")];
    if let Ok(entries) = fs::read_dir(root.join("crates")) {
        docs.extend(
            entries
                .flatten()
                .map(|entry| rel(root, &entry.path().join("README.md")))
                .filter(|doc| root.join(doc).is_file()),
        );
    }
    docs.sort();
    for doc in docs {
        let Some(text) = document(root, &doc, found) else {
            continue;
        };
        let beside = doc.parent().unwrap_or(Path::new(""));
        check_words(&doc, &text, found, |word| {
            in_source_dir(word.text())
                && !word.exists_in(root)
                && !word.exists_in(&root.join(beside))
        });
    }
}
