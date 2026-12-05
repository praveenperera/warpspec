//! What the `warpspec` integration tests share: the checkout, a generator built from it, a
//! runner cache, and the JSON report's fields. Each test crate includes this file and uses
//! only part of it
#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

use serde_json::Value;

/// The repository root
pub fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("cli/ sits in the repository root")
        .to_path_buf()
}

/// The workspace's target directory, where the tests keep their generator build and cache
pub fn target() -> PathBuf {
    std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("target"))
}

/// A release `tla-gpu-gen` built from this checkout, in a target directory of its own so the
/// nested cargo never waits on the one running the tests
pub fn generator() -> &'static Path {
    static GEN: OnceLock<PathBuf> = OnceLock::new();
    GEN.get_or_init(|| {
        let dir = target().join("cli-test-gen");
        let status = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()))
            .args([
                "build",
                "--release",
                "--quiet",
                "-p",
                "tla-gpu-gen",
                "--manifest-path",
            ])
            .arg(repo().join("Cargo.toml"))
            .env("CARGO_TARGET_DIR", &dir)
            .env("CARGO_BUILD_BUILD_DIR", &dir)
            .status()
            .expect("run cargo build for tla-gpu-gen");
        assert!(status.success(), "building tla-gpu-gen failed");
        dir.join("release")
            .join(format!("tla-gpu-gen{}", std::env::consts::EXE_SUFFIX))
    })
}

/// The cache every test shares, so the runner's dependencies compile once per checkout
pub fn cache_dir() -> PathBuf {
    target().join("cli-test-cache")
}

pub fn warpspec(args: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.args(args)
        .arg("--cache-dir")
        .arg(cache_dir())
        .env("WARPSPEC_GEN", generator())
        .env_remove("WARPSPEC_CACHE_DIR")
        // the tests check the compiled pipeline, which tier 0 would stand in for on a cold
        // check; tests of tier 0 turn it back on with `tier0`
        .env("WARPSPEC_TIER0", "off")
        .current_dir(repo());
    cmd
}

/// `warpspec(args)` with tier 0 on, as a user's check runs
pub fn tier0(args: &[&str]) -> Command {
    let mut cmd = warpspec(args);
    cmd.env_remove("WARPSPEC_TIER0");
    cmd
}

pub fn run(args: &[&str]) -> Output {
    warpspec(args).output().expect("run warpspec")
}

pub fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

pub fn json(o: &Output) -> Value {
    serde_json::from_str(stdout(o).trim()).unwrap_or_else(|e| {
        panic!(
            "stdout is not one JSON object ({e}): {}\nstderr: {}",
            stdout(o),
            String::from_utf8_lossy(&o.stderr)
        )
    })
}

/// distinct, generated and depth from a JSON report
pub fn counts(v: &Value) -> (u64, u64, u64) {
    let s = &v["stats"];
    (
        s["distinct"].as_u64().expect("distinct"),
        s["generated"].as_u64().expect("generated"),
        s["depth"].as_u64().expect("depth"),
    )
}
