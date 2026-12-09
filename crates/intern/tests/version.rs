//! The crate's version is spelled out rather than inherited, since the host runner crate
//! depends on it by path from outside the workspace; a release that bumps the workspace
//! version without it leaves the runner's `--locked` build with a stale lock file

#[test]
fn the_version_follows_the_workspace() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let manifest = std::fs::read_to_string(root.join("Cargo.toml")).expect("workspace Cargo.toml");
    let workspace = manifest
        .split("[workspace.package]")
        .nth(1)
        .and_then(|s| s.lines().find_map(|l| l.strip_prefix("version = ")))
        .expect("a workspace version")
        .trim_matches('"');
    assert_eq!(env!("CARGO_PKG_VERSION"), workspace);
    let lock = std::fs::read_to_string(root.join("crates/host/Cargo.lock"))
        .expect("crates/host/Cargo.lock");
    assert!(
        lock.contains(&format!(
            "name = \"warpspec-intern\"\nversion = \"{workspace}\""
        )),
        "crates/host/Cargo.lock pins another warpspec-intern version"
    );
}
