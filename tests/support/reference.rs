//! The checker that builds each model with rustc (`crates/reference`), for differential tests

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

/// The reference checker of this checkout, which Cargo builds once for every test binary that
/// asks for it and only checks for changes after that
fn reference() -> &'static Path {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        // found from this file, so every package's tests name the same checkout
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|dir| dir.join("crates/reference/Cargo.toml").is_file())
            .expect("the checkout that holds crates/reference");
        // not `env!("CARGO")`, which names a toolchain's own cargo: run outside `cargo test`, as
        // CI's shards run a suite, that one leaves rustup to pick a toolchain in each
        // dependency's directory, and a dependency can name another one there
        let mut cargo = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
        cargo.args(["build", "--locked", "--package", "warpspec-reference"]);
        cargo.args(["--message-format", "json-render-diagnostics"]);
        if !cfg!(debug_assertions) {
            cargo.arg("--release");
        }
        let built = cargo
            .current_dir(root)
            .stdin(Stdio::null())
            .output()
            .expect("run cargo");
        let errors = String::from_utf8_lossy(&built.stderr);
        assert!(built.status.success(), "build the reference:\n{errors}");
        String::from_utf8_lossy(&built.stdout)
            .lines()
            .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
            .filter(|m| m["target"]["name"] == "warpspec-reference")
            .find_map(|m| m["executable"].as_str().map(PathBuf::from))
            .expect("cargo names the reference it built")
    })
}

/// The program that checks on `backend`: the reference for `rustc`, which `warpspec` refuses,
/// and `warpspec` for every other name
pub fn checker<'a>(backend: &str, warpspec: &'a Path) -> &'a Path {
    match backend {
        "rustc" => reference(),
        _ => warpspec,
    }
}
