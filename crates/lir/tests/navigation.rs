//! The README's map of the crate names files that exist, and every private module of the builder
//! and the emitters

use std::collections::BTreeSet;
use std::path::Path;

/// The spans of `text` between backticks
fn code_spans(text: &str) -> impl Iterator<Item = &str> {
    text.split('`').skip(1).step_by(2)
}

fn readme() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("README.md");
    let text = std::fs::read_to_string(path).expect("the crate's README");
    text.replace("```text", "").replace("```", "")
}

#[test]
fn every_path_in_the_readme_exists() {
    let readme = readme();
    let paths: BTreeSet<_> = code_spans(&readme)
        .filter(|s| s.starts_with("src/") || s.starts_with("tests/"))
        .collect();
    assert!(paths.contains("src/analysis/arith.rs"), "{paths:?}");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let stale: Vec<_> = paths.iter().filter(|p| !root.join(p).exists()).collect();
    assert!(stale.is_empty(), "stale paths in README.md: {stale:?}");
}

#[test]
fn the_readme_lists_every_private_module_of_a_facade() {
    let readme = readme();
    for dir in ["src/build/", "src/c/", "src/rust_emit/"] {
        let (_, rest) = readme
            .split_once(&format!("- `{dir}`:"))
            .unwrap_or_else(|| panic!("README.md has no entry for {dir}"));
        let entry = &rest[..rest
            .find("\n- ")
            .or(rest.find("\n\n"))
            .unwrap_or(rest.len())];
        let listed: BTreeSet<String> = code_spans(&format!("`{dir}`:{entry}"))
            .filter(|s| s.ends_with(".rs"))
            .map(str::to_owned)
            .collect();
        let files: BTreeSet<String> = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(dir)
            .read_dir()
            .expect("the module's directory")
            .map(|f| {
                f.expect("an entry")
                    .file_name()
                    .into_string()
                    .expect("a UTF-8 name")
            })
            .collect();
        assert_eq!(listed, files, "{dir}");
    }
}
