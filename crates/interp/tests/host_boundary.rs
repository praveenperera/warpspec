//! Every read or change of the host an evaluation makes goes through `src/host.rs`, which only a
//! live authority reaches: no other module of the crate names the environment, the file
//! system, child processes or standard output, so a machine with no host cannot reach one
//! through a path that skips its capability

use std::path::{Path, PathBuf};

/// What reaches the host directly
const HOST_ACCESS: &[&str] = &[
    "std::env::",
    "std::fs::",
    "std::process::",
    "env::var",
    "env::vars",
    "fs::read",
    "fs::write",
    "File::open",
    "File::create",
    "OpenOptions",
    "Command::new",
    "io::stdout",
    "io::stderr",
    "println!",
    "eprintln!",
    "print!(",
    "eprint!(",
];

/// The modules allowed to touch the host, and why
const ALLOWED: &[(&str, &str)] = &[
    ("host.rs", "the one adapter every live effect goes through"),
    (
        "load.rs",
        "reads the spec and cfg files its caller names, before any evaluation",
    ),
    (
        "diag.rs",
        "writes the state dump its caller asks for, outside any evaluation",
    ),
];

fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("read the source directory") {
        let path = entry.expect("a directory entry").path();
        if path.is_dir() {
            sources(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

/// The lines of `text` before its test module, with comments dropped
fn code_lines(text: &str) -> impl Iterator<Item = (usize, &str)> {
    text.lines()
        .enumerate()
        .take_while(|(_, l)| l.trim() != "#[cfg(test)]")
        .map(|(i, l)| (i + 1, l.split("//").next().unwrap_or("")))
}

#[test]
fn only_the_host_adapter_reaches_the_host() {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files = Vec::new();
    sources(&src, &mut files);
    assert!(files.len() > 20, "found only {} sources", files.len());
    let mut found = Vec::new();
    for f in &files {
        let rel = f.strip_prefix(&src).expect("under src");
        if ALLOWED.iter().any(|(name, _)| rel == Path::new(name)) {
            continue;
        }
        let text = std::fs::read_to_string(f).expect("read a source");
        for (line, code) in code_lines(&text) {
            for pat in HOST_ACCESS {
                if code.contains(pat) {
                    found.push(format!("{}:{line}: {pat}", rel.display()));
                }
            }
        }
    }
    assert_eq!(found, Vec::<String>::new());
}

/// The scan finds host access where there is some, so an empty result above means none
#[test]
fn the_scan_finds_host_access() {
    let host = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/host.rs");
    let text = std::fs::read_to_string(host).expect("read host.rs");
    let hits: Vec<&str> = HOST_ACCESS
        .iter()
        .copied()
        .filter(|pat| code_lines(&text).any(|(_, code)| code.contains(pat)))
        .collect();
    assert!(hits.contains(&"std::env::"), "{hits:?}");
    assert!(hits.contains(&"std::process::"), "{hits:?}");
}
