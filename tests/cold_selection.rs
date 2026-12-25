//! Which engine answers a `--cpu` check: on `--cpu-backend auto`, tier 0's probe where the
//! cache holds no image of the model and the compiled model where it does; the engine
//! `--cpu-backend` names otherwise, and the compiled model where `WARPSPEC_TIER0` turns tier 0
//! off or its limits stop the probe. Each answer carries TLC's counts, trace and prints once

#[path = "support/harness.rs"]
mod harness;

use std::fs;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};
use tempfile::TempDir;

use harness::{counts, tier0};

/// A head start no debug build on a loaded runner outlasts, so the probe settles before
/// the check looks for its answer rather than racing the native build by timing
const WAIT: (&str, &str) = ("WARPSPEC_TIER0_MAX_MS", "600000");

/// Ten states that every CPU engine holds, with TLC's distinct, generated and depth
const RING: &str = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 10\nSmall == x < 5\n====\n";
const RING_COUNTS: (u64, u64, u64) = (10, 11, 10);

/// The ring with a print at startup, which a probe may not make
const NOISY: &str = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME PrintT(\"start\")\nInit == x = 0\nNext == x' = (x + 1) % 10\n====\n";

struct Model {
    _dir: TempDir,
    tla: PathBuf,
    cfg: PathBuf,
}

fn model(text: &str, cfg: &str) -> Model {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg_path) = (dir.path().join("M.tla"), dir.path().join("M.cfg"));
    fs::write(&tla, text).unwrap();
    fs::write(&cfg_path, cfg).unwrap();
    Model {
        _dir: dir,
        tla,
        cfg: cfg_path,
    }
}

/// `warpspec check --cpu --json` of `m` with tier 0 on, `args` and the variables `env`
fn check(m: &Model, args: &[&str], env: &[(&str, &str)]) -> (Option<i32>, Value) {
    let out = tier0(&["check"])
        .arg(&m.tla)
        .arg(&m.cfg)
        .args(["--cpu", "--json"])
        .args(args)
        .envs(env.iter().copied())
        .output()
        .unwrap();
    let report = harness::json(&out);
    (out.status.code(), report)
}

fn cold(m: &Model, backend: &str, env: &[(&str, &str)]) -> Value {
    let (code, v) = check(m, &["--no-cache", "--cpu-backend", backend], env);
    assert_eq!(code, Some(0), "{backend} {env:?}: {v}");
    assert_eq!(counts(&v), RING_COUNTS, "{backend} {env:?}: {v}");
    v
}

#[test]
fn a_cold_auto_check_takes_the_probes_answer_and_a_named_engine_its_own() {
    let m = model(RING, "INIT Init\nNEXT Next\n");
    for (backend, env, engine) in [
        ("auto", &[WAIT][..], "interp"),
        ("interp", &[WAIT], "interp"),
        ("jit", &[WAIT], "jit"),
        ("auto", &[WAIT, ("WARPSPEC_TIER0", "off")], "jit"),
        // a probe stopped at its state limit leaves the check to the compiled model
        ("auto", &[("WARPSPEC_TIER0_MAX_STATES", "0")], "jit"),
    ] {
        let v = cold(&m, backend, env);
        assert_eq!(v["cpu_backend"], engine, "{backend} {env:?}: {v}");
        assert_eq!(v["prints"], json!([]), "{backend} {env:?}: {v}");
    }
}

#[test]
fn a_probes_violation_is_the_compiled_models() {
    let m = model(RING, "INIT Init\nNEXT Next\nINVARIANT Small\n");
    let violation = |backend: &str| {
        let (code, v) = check(&m, &["--no-cache", "--cpu-backend", backend], &[WAIT]);
        // TLC's exit code for a safety violation
        assert_eq!(code, Some(12), "{backend}: {v}");
        let trace = v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("{backend}: {v}"))
            .clone();
        (v["cpu_backend"].clone(), trace)
    };
    let (engine, probe) = violation("auto");
    assert_eq!(engine, "interp");
    assert_eq!(probe.len(), 6, "{probe:?}");
    assert_eq!(probe[5]["vars"], json!({"x": 5}));
    let (engine, compiled) = violation("jit");
    assert_eq!(engine, "jit");
    assert_eq!(probe, compiled);
}

#[test]
fn a_warm_auto_check_runs_the_cached_image() {
    let m = model(RING, "INIT Init\nNEXT Next\n");
    let cache = tempfile::tempdir().unwrap();
    let dir = cache.path().to_str().unwrap();
    let images = |root: &Path| fs::read_dir(root.join("v1/code")).map_or(0, |d| d.count());
    let (code, v) = check(&m, &["--cache-dir", dir, "--cpu-backend", "jit"], &[WAIT]);
    assert_eq!(code, Some(0), "{v}");
    assert!(images(cache.path()) > 0, "the JIT cached no image");
    let (code, v) = check(&m, &["--cache-dir", dir, "--cpu-backend", "auto"], &[WAIT]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(counts(&v), RING_COUNTS);
}

#[test]
fn a_corrupt_cached_image_does_not_cancel_tier0() {
    let m = model(RING, "INIT Init\nNEXT Next\n");
    let cache = tempfile::tempdir().unwrap();
    let dir = cache.path().to_str().unwrap();
    let (code, v) = check(&m, &["--cache-dir", dir, "--cpu-backend", "jit"], &[WAIT]);
    assert_eq!(code, Some(0), "{v}");
    let key = v["cache"]["key"].as_str().expect("cached key");
    let image_path = cache.path().join(format!("v1/code/{key}.wscode"));
    assert!(image_path.is_file());

    // corrupt the cached .wscode file; automatic mode must treat it as cold and let tier 0 win
    fs::write(&image_path, b"corrupt truncated wscode").unwrap();
    let (code, v) = check(&m, &["--cache-dir", dir, "--cpu-backend", "auto"], &[WAIT]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(v["speculative"], "tier0", "{v}");
    assert_eq!(counts(&v), RING_COUNTS);
}

#[test]
fn a_probe_that_would_print_leaves_the_print_to_the_check() {
    let m = model(NOISY, "INIT Init\nNEXT Next\n");
    for (backend, engine) in [("auto", "jit"), ("interp", "interp"), ("jit", "jit")] {
        let v = cold(&m, backend, &[WAIT]);
        assert_eq!(v["cpu_backend"], engine, "{backend}: {v}");
        assert_eq!(v["prints"], json!(["\"start\""]), "{backend}: {v}");
    }
}
