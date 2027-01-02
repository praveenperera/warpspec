//! Shared release `warpspec` binary locator for xtask integration tests

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

/// A release `warpspec` built from this checkout (respecting `CARGO_TARGET_DIR`), or `$WARPSPEC_BIN`
pub fn warpspec() -> &'static Path {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        if let Some(bin) = std::env::var_os("WARPSPEC_BIN") {
            return PathBuf::from(bin);
        }
        let repo = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("xtask has a parent");
        let target = std::env::var_os("CARGO_TARGET_DIR")
            .filter(|dir| !dir.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| repo.join("target"));
        let status = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()))
            .args([
                "build",
                "--locked",
                "--release",
                "--quiet",
                "-p",
                "warpspec",
                // the checks on rustc run it from beside warpspec
                "-p",
                "warpspec-reference",
            ])
            .arg("--manifest-path")
            .arg(repo.join("Cargo.toml"))
            .arg("--target-dir")
            .arg(&target)
            .status()
            .expect("run cargo build for warpspec");
        assert!(status.success(), "building warpspec failed");
        target.join("release/warpspec")
    })
}
