//! What the soundness audit's modules share: a spec written to a temporary directory and the
//! CPU backends each check runs on
#![allow(dead_code)]

use std::path::{Path, PathBuf};

use crate::harness::{json, run};

/// The CPU backends every audit case runs on
pub const BACKENDS: [&str; 2] = ["jit", "rustc"];

/// A spec's `.tla` and `.cfg` written under `dir` as `name`
pub fn write_spec(dir: &Path, name: &str, tla: &str, cfg: &str) -> (PathBuf, PathBuf) {
    let p = dir.join(format!("{name}.tla"));
    let c = dir.join(format!("{name}.cfg"));
    std::fs::write(&p, tla).expect("write the spec");
    std::fs::write(&c, cfg).expect("write the config");
    (p, c)
}

/// A path as the `&str` the harness's `run` takes
pub fn arg(p: &Path) -> &str {
    p.to_str().expect("a UTF-8 path")
}

/// The storage modes a check runs under: exact, `--compact` and `--spill`, the spill
/// directory under `dir`
pub fn modes(dir: &Path, name: &str) -> [Vec<String>; 3] {
    let spill = dir.join(format!("spill-{name}"));
    let compact = ["--compact", "16", "--skip-liveness"].map(String::from);
    let mut spilled: Vec<String> = ["--compact", "16", "--slots", "64", "--spill"]
        .map(String::from)
        .to_vec();
    spilled.push(arg(&spill).to_string());
    spilled.extend(["--spill-ram", "0", "--skip-liveness"].map(String::from));
    [Vec::new(), compact.to_vec(), spilled]
}

/// `tla`/`cfg` checked on `backend` with extra arguments `extra`, as JSON
pub fn check(
    tla: &Path,
    cfg: &Path,
    backend: &str,
    extra: &[String],
) -> (Option<i32>, serde_json::Value) {
    let mut args = vec![
        "check",
        arg(tla),
        arg(cfg),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend(extra.iter().map(String::as_str));
    let out = run(&args);
    (out.status.code(), json(&out))
}
