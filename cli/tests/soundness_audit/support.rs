//! What the soundness audit's modules share: a spec written to a temporary directory and the
//! CPU backends each check runs on
#![allow(dead_code)]

use std::path::{Path, PathBuf};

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

/// A module `name` whose body is `text`, written under `dir`
pub fn write_module(dir: &Path, name: &str, text: &str) {
    std::fs::write(
        dir.join(format!("{name}.tla")),
        format!("---- MODULE {name} ----\n{text}\n====\n"),
    )
    .expect("write the module");
}

/// The exit code and output of `warpspec tlc -workers 1 -fp 0 args` run in `dir` on
/// `backend`, with no GPU
pub fn tlc(dir: &Path, backend: &str, args: &[&str]) -> (Option<i32>, String) {
    let mut full = vec!["tlc", "-workers", "1", "-fp", "0"];
    full.extend_from_slice(args);
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir)
        .args(&full)
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_CPU_BACKEND", backend)
        .env("WARPSPEC_GEN", crate::harness::generator())
        .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
        .output()
        .expect("warpspec tlc runs");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.code(), text)
}

/// The lines of `text` from the one starting `from` up to, not including, the first holding
/// `to` after it
pub fn between(text: &str, from: &str, to: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let Some(start) = lines.iter().position(|l| l.starts_with(from)) else {
        return String::new();
    };
    let end = lines[start..]
        .iter()
        .position(|l| l.contains(to))
        .map_or(lines.len(), |i| start + i);
    lines[start..end].join("\n")
}
