//! Every corpus module with an algorithm, translated as `pcal.trans` does with no options and
//! the module's own `.cfg` beside it: the SHA-256 of the rewritten module and `.cfg` must be
//! those of pcal.trans's output in `corpus-oracle.tsv`, which
//! `cargo xtask verify pcal-parity --manifest pcal/tests/corpus-oracle.tsv` writes. Skipped
//! when the corpus is not checked out, and rows in its nested submodules when those are not

use std::fs;
use std::path::Path;

use sha2::{Digest, Sha256};
use warpspec_pcal::{Params, build_cfg, join_lines, split_lines, translate_source};

#[test]
fn corpus_matches_pcal_trans() {
    let pcal = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = pcal.parent().unwrap().parent().unwrap();
    let manifest = fs::read_to_string(pcal.join("tests/corpus-oracle.tsv")).unwrap();
    let rows: Vec<Vec<&str>> = manifest
        .lines()
        .skip(1)
        .map(|l| l.split('\t').collect())
        .collect();
    assert!(
        rows.len() >= 40,
        "the manifest lists {} modules",
        rows.len()
    );
    if !root.join(rows[0][0]).is_file() {
        eprintln!("corpus/examples is not checked out; skipping");
        return;
    }
    let sha = |s: &str| format!("{:x}", Sha256::digest(s.as_bytes()));
    let mut failures = Vec::new();
    let mut skipped = Vec::new();
    for row in &rows {
        let file = root.join(row[0]);
        let text = match fs::read_to_string(&file) {
            Ok(text) => text,
            Err(_) if in_empty_submodule(root, &file) => {
                skipped.push(row[0]);
                continue;
            }
            Err(e) => {
                failures.push(format!("{}: cannot read: {e}", row[0]));
                continue;
            }
        };
        let mut params = Params::default();
        let t = match translate_source(&text, &mut params) {
            Ok(t) => t,
            Err(e) => {
                failures.push(format!("{}: {e}", row[0]));
                continue;
            }
        };
        let existing = fs::read_to_string(file.with_extension("cfg"))
            .ok()
            .map(|c| split_lines(&c));
        let cfg = build_cfg(existing.as_deref(), &params, &t.flags);
        if sha(&join_lines(&t.lines)) != row[1] {
            failures.push(format!("{}: translated module differs", row[0]));
        }
        if sha(&join_lines(&cfg.lines)) != row[2] {
            failures.push(format!("{}: .cfg differs", row[0]));
        }
    }
    if !skipped.is_empty() {
        eprintln!(
            "skipped {} modules in submodules that are not checked out:\n{}",
            skipped.len(),
            skipped.join("\n")
        );
    }
    assert!(
        failures.is_empty(),
        "{} of {} differ from pcal.trans:\n{}",
        failures.len(),
        rows.len(),
        failures.join("\n")
    );
}

/// Whether `file` is missing because a directory above it is empty, as an optional nested
/// submodule of the corpus is when it was never initialized. Any other missing file is a
/// failure, so a manifest row that went stale is not skipped
fn in_empty_submodule(root: &Path, file: &Path) -> bool {
    file.ancestors()
        .skip(1)
        .take_while(|dir| *dir != root)
        .find(|dir| dir.is_dir())
        .is_some_and(|dir| fs::read_dir(dir).is_ok_and(|mut entries| entries.next().is_none()))
}

#[test]
fn only_an_uninitialized_submodule_is_skipped() {
    let root = tempfile::tempdir().unwrap();
    let root = root.path();
    fs::create_dir_all(root.join("specs/sub")).unwrap();
    fs::create_dir_all(root.join("specs/present")).unwrap();
    fs::write(root.join("specs/present/Other.tla"), "").unwrap();
    assert!(in_empty_submodule(
        root,
        &root.join("specs/sub/model/M.tla")
    ));
    assert!(!in_empty_submodule(root, &root.join("specs/present/M.tla")));
    assert!(!in_empty_submodule(root, &root.join("gone/M.tla")));
}
