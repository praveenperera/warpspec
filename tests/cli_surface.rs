//! Exercise CLI parsing, preflight refusals and backend selection
use serde_json::{Value, json};
use std::{fs, process::Command};
use tempfile::TempDir;

fn model() -> TempDir {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("Ring.tla"), "---- MODULE Ring ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nInv == x < 2\n====\n").unwrap();
    fs::write(dir.path().join("Ring.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    dir
}

fn check(dir: &TempDir) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir.path())
        .args(["check", "Ring.tla", "--json"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX");
    cmd
}

fn run(cmd: &mut Command, code: i32) -> Value {
    let out = cmd.output().unwrap();
    assert_eq!(out.status.code(), Some(code), "{cmd:?}: {out:?}");
    let r: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(r["exit_code"], code);
    r
}

#[test]
fn backend_selection() {
    let dir = model();
    for (requested, actual) in [
        ("auto", "jit"),
        ("jit", "jit"),
        ("cranelift", "jit"),
        ("rustc", "rustc"),
        ("interp", "interp"),
    ] {
        let r = run(check(&dir).args(["--cpu", "--cpu-backend", requested]), 0);
        assert_eq!(r["result"], "ok");
        assert_eq!(r["cpu_backend"], actual);
        assert_eq!(r["stats"]["generated"], 4);
        assert_eq!(r["stats"]["distinct"], 3);
    }
}

#[test]
fn unsupported_requests_stop_without_search_results() {
    let dir = model();
    for flags in [
        &["--compact", "2^10"][..],
        &["--spill", "spill"],
        &["--spill", "spill", "--spill-ram", "1GiB"],
        &["--dfid", "3"],
        &["--simulate"],
        &["--continue"],
        &["--gpu"],
        &[
            "--generate",
            "--traces",
            "2^4",
            "--depth",
            "-1",
            "--seed",
            "2",
            "--replay",
            "0",
        ],
        &["--no-cache"],
        &["--cache-dir", "cache"],
        &["--cache-max", "unlimited"],
        &["--checkpoint", "save", "--checkpoint-interval", "0"],
        &["--dump-dot", "x.dot"],
        &["--coverage"],
        &["--gpu-report"],
        &["--build-only"],
    ] {
        let r = run(check(&dir).args(flags), 1);
        assert_eq!(r["result"], "stopped", "{flags:?}");
        assert_eq!(r["error"]["reason"], "unsupported");
        assert_eq!(r["prints"], json!([]));
        for key in ["stats", "trace", "violation", "cpu_backend", "simulation"] {
            assert!(r.get(key).is_none(), "{flags:?}: {r}");
        }
    }
    assert!(!dir.path().join("x.dot").exists());
}

#[test]
fn usage_errors_do_not_start_a_check() {
    let dir = model();
    for args in [
        &["--cpu", "--gpu"][..],
        &["--cpu-backend", "auto", "--gpu"],
        &["--threads", "0"],
        &["--threads", "2147483648"],
        &["--threads", "many"],
        &["--int-bits", "0"],
        &["--int-bits", "33"],
        &["--tlc-ints", "--int-bits", "8"],
        &["--slots", "0"],
        &["--slots", "2^33"],
        &["--slots", "2^64"],
        &["--dfid", "0"],
        &["--dfid", "1", "--continue"],
        &["--simulate", "--compact", "10"],
        &["--simulate", "--depth", "0"],
        &["--seed", "5"],
        &["--generate", "--replay", "0"],
        &["--compact", "0"],
        &["--spill-ram", "512M"],
        &["--checkpoint", "x", "--gpu"],
        &["--cache-max", "bogus"],
        &["--gpu-device", "65536"],
        &["--cpu-backend", "bad"],
        &["--unknown"],
        &["--cpu-backend"],
        &["--threads"],
        &["--dfid"],
        &["--compact"],
        &["--spill"],
        &["--slots"],
        &["--lib"],
        &["--cache-dir"],
    ] {
        let out = check(&dir).args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
        assert!(!out.stderr.is_empty());
    }
}

#[test]
fn backend_environment_and_precedence() {
    let dir = model();
    let key = "WARPSPEC_CPU_BACKEND";
    let out = check(&dir).env(key, "bogus").output().unwrap();
    assert_eq!(out.status.code(), Some(2));
    let error = String::from_utf8(out.stderr).unwrap();
    assert!(error.contains(key) && error.contains("bogus"), "{error}");
    for value in [" Tier0 ", "INTERPRETER", "interp"] {
        let r = run(check(&dir).env(key, value), 0);
        assert_eq!(r["cpu_backend"], "interp");
        assert_eq!(r["stats"]["distinct"], 3);
    }
    let r = run(
        check(&dir).env(key, "bogus").args(["--cpu-backend", "jit"]),
        0,
    );
    assert_eq!(r["cpu_backend"], "jit");
}

#[test]
fn only_auto_can_fall_back_from_compiled_execution() {
    let dir = model();
    for flags in [&["--slots", "2^6"][..], &["--threads", "2"]] {
        let r = run(check(&dir).args(flags), 0);
        assert_eq!(r["cpu_backend"], "interp");
        assert!(r["decline"].is_string());
        assert_eq!(r["stats"]["generated"], 4);
        assert_eq!(r["stats"]["distinct"], 3);
        for cpu in ["jit", "rustc"] {
            let r = run(check(&dir).args(flags).args(["--cpu-backend", cpu]), 1);
            assert_eq!(r["result"], "stopped");
            assert_eq!(r["error"]["reason"], "unsupported");
            assert!(r.get("stats").is_none());
        }
    }
}

#[test]
fn check_options_reach_the_search_and_report() {
    let dir = model();
    fs::write(
        dir.path().join("Inv.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    let flags = [
        "Inv.cfg",
        "--threads",
        "1",
        "--no-deadlock",
        "--lib",
        ".",
        "--int-bits",
        "8",
        "-q",
    ];
    let r = run(check(&dir).args(flags), 12);
    assert_eq!(r["violation"]["property"], "Inv");
    assert_eq!(r["trace"].as_array().unwrap().len(), 3);
    let r = run(check(&dir).args(flags).arg("--no-trace"), 12);
    assert_eq!(r["violation"]["property"], "Inv");
    assert!(r.get("trace").is_none());
}

#[test]
fn refusals_never_run_the_search() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.tla"),
        r#"---- MODULE Ring ----
EXTENDS Naturals, TLC
ASSUME PrintT("startup")
VARIABLE x
Init == x = 0
Next == PrintT("search") /\ x' = (x + 1) % 3
====
"#,
    )
    .unwrap();
    let control = run(check(&dir).args(["--cpu-backend", "interp"]), 0);
    assert_eq!(
        control["prints"],
        json!(["\"startup\"", "\"search\"", "\"search\"", "\"search\""])
    );
    let gpu = run(check(&dir).arg("--gpu"), 1);
    assert_eq!(gpu["prints"], json!(["\"startup\""]));
    let spill = run(check(&dir).args(["--spill", "disk"]), 1);
    assert_eq!(spill["prints"], json!([]));
}

#[test]
fn cache_environment_cannot_silently_enable_a_check() {
    let dir = model();
    for (key, value) in [
        ("WARPSPEC_CACHE_DIR", "cache"),
        ("WARPSPEC_CACHE_MAX", "2GiB"),
    ] {
        let r = run(check(&dir).env(key, value), 1);
        assert_eq!(r["result"], "stopped");
        assert_eq!(r["error"]["reason"], "unsupported");
        assert!(r.get("stats").is_none());
    }
    let out = check(&dir)
        .env("WARPSPEC_CACHE_MAX", "bad")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(
        String::from_utf8(out.stderr)
            .unwrap()
            .contains("WARPSPEC_CACHE_MAX")
    );
}
