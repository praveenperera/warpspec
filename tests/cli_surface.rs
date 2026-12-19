//! Exercise CLI parsing, preflight refusals and backend selection
use serde_json::{Value, json};
use std::{fs, process::Command};
use tempfile::TempDir;

fn model() -> TempDir {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("Ring.tla"),
        "---- MODULE Ring ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nInv == x < 2\n====\n",
    )
    .unwrap();
    fs::write(dir.path().join("Ring.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    dir
}

fn check(dir: &TempDir) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir.path())
        .args(["check", "Ring.tla", "--json"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .env_remove("WARPSPEC_CUDA_BACKEND");
    cmd
}

fn check_text(dir: &TempDir) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir.path())
        .args(["check", "Ring.tla"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .env_remove("WARPSPEC_CUDA_BACKEND");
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
    // default automatic selection without --cpu or --cpu-backend
    let default_run = run(check(&dir).env("WARPSPEC_CUDA_BACKEND", "oxide"), 0);
    assert_eq!(default_run["gpu_ineligible"]["outcome"], "cpu_fallback");
    assert_eq!(default_run["result"], "ok");
    assert_eq!(default_run["cpu_backend"], "jit");
    assert_eq!(default_run["stats"]["generated"], 4);
    assert_eq!(default_run["stats"]["distinct"], 3);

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
        &["--compact", "2^10", "--slots", "2^16"],
        &["--spill", "spill"],
        &["--spill", "spill", "--spill-ram", "1GiB"],
        &["--dfid", "3"],
        &["--simulate"],
        &["--continue"],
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
        &["--dump-trace-tla", "Trace.tla"],
        &["--coverage"],
        &["--gpu-report"],
        &["--build-only"],
    ] {
        let r = run(check(&dir).args(flags), 1);
        assert_eq!(r["result"], "stopped", "{flags:?}");
        assert_eq!(r["error"]["reason"], "unsupported", "{flags:?}: {r}");
        assert_eq!(r["prints"], json!([]));
        for key in ["stats", "trace", "violation", "cpu_backend", "simulation"] {
            assert_eq!(r.get(key), Some(&Value::Null), "{flags:?}: {r}");
        }
    }
    assert!(!dir.path().join("x.dot").exists());
}

#[test]
fn usage_errors_exit_1_and_report_json_when_requested() {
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
        &["--seq-words", "0"],
        &["--seq-words", "17"],
        &["--set-cap", "0"],
        &["--set-cap", "65"],
        &["--slots", "0"],
        &["--slots", "2^33"],
        &["--slots", "2^64"],
        &["--dfid", "0"],
        &["--dfid", "1", "--continue"],
        &["--simulate", "--generate"],
        &["--simulate", "--compact", "10"],
        &["--simulate", "--depth", "0"],
        &["--seed", "5"],
        &["--generate", "--replay", "0"],
        &["--compact", "0"],
        &["--spill-ram", "512M"],
        &["--checkpoint", "x", "--gpu"],
        &["--checkpoint-interval", "10"],
        &["--unsafe-symmetry-liveness", "--skip-liveness"],
        &["--build-only", "--no-cache"],
        &["--dump-trace-tla", "123.tla"],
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
        let r = run(check(&dir).args(args), 1);
        assert_eq!(r["result"], "stopped", "{args:?}: {r}");
        assert_eq!(r["error"]["kind"], "usage", "{args:?}: {r}");
        assert!(r["error"].get("reason").is_none(), "{args:?}: {r}");
        assert_eq!(r["prints"], json!([]));
    }
    let text_out = check_text(&dir).args(["--cpu", "--gpu"]).output().unwrap();
    assert_eq!(text_out.status.code(), Some(1));
    assert!(text_out.stdout.is_empty());
    assert!(!text_out.stderr.is_empty());
}

#[test]
fn pcal_help_and_json_usage_errors_keep_their_contract() {
    let dir = model();
    let help = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args(["pcal", "--help"])
        .output()
        .unwrap();
    assert_eq!(help.status.code(), Some(0), "{help:?}");
    let help_text = String::from_utf8(help.stdout).unwrap();
    assert!(help_text.contains("Usage:"), "{help_text}");

    let err = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args(["pcal", "--json", "--wf", "--sf", "Ring.tla"])
        .output()
        .unwrap();
    assert_eq!(err.status.code(), Some(1), "{err:?}");
    let v: Value = serde_json::from_slice(&err.stdout).unwrap();
    assert_eq!(v["ok"], Value::Bool(false));
    assert_eq!(v["error"]["kind"], "options");
    assert!(v.get("result").is_none(), "{v}");
}

#[test]
fn backend_environment_and_precedence() {
    let dir = model();
    let key = "WARPSPEC_CPU_BACKEND";
    let r = run(check(&dir).env(key, "bogus"), 1);
    assert_eq!(r["error"]["kind"], "usage");
    assert!(r["error"]["message"].as_str().unwrap().contains(key));

    for (value, actual) in [
        ("", "jit"),
        ("   ", "jit"),
        ("auto", "jit"),
        ("cranelift", "jit"),
        ("rust", "rustc"),
        (" Tier0 ", "interp"),
        ("INTERPRETER", "interp"),
        ("interp", "interp"),
    ] {
        let r = run(check(&dir).arg("--cpu").env(key, value), 0);
        assert_eq!(r["cpu_backend"], actual, "value={value:?}: {r}");
        assert_eq!(r["stats"]["distinct"], 3);
    }
    let r = run(
        check(&dir)
            .env(key, "bogus")
            .args(["--cpu", "--cpu-backend", "jit"]),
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
        assert_eq!(r["backend"], "cpu");
        assert!(r.get("decline").is_none());
        assert_eq!(r["stats"]["generated"], 4);
        assert_eq!(r["stats"]["distinct"], 3);
        for cpu in ["jit", "rustc"] {
            let r = run(check(&dir).args(flags).args(["--cpu-backend", cpu]), 1);
            assert_eq!(r["result"], "stopped");
            assert_eq!(r["error"]["reason"], "unsupported");
            assert_eq!(r.get("stats"), Some(&Value::Null));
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
    let r = run(check(&dir).args(["Inv.cfg", "--cpu", "--threads", "1"]), 12);
    assert_eq!(r["violation"]["property"], "Inv");
    assert_eq!(r["trace"].as_array().unwrap().len(), 3);
    let r = run(check(&dir).args(["Inv.cfg", "--cpu", "--no-trace"]), 12);
    assert_eq!(r["violation"]["property"], "Inv");
    assert_eq!(r.get("trace"), Some(&Value::Null));

    // --no-deadlock suppresses exit 11 on a deadlocking spec
    fs::write(
        dir.path().join("Dead.tla"),
        "---- MODULE Dead ----\nVARIABLE x\nInit == x = 0\nNext == x = 1 /\\ x' = 1\n====\n",
    )
    .unwrap();
    fs::write(dir.path().join("Dead.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir.path())
        .args(["check", "Dead.tla", "--json", "--cpu"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .env_remove("WARPSPEC_CUDA_BACKEND");
    assert_eq!(run(&mut cmd, 11)["result"], "deadlock");
    assert_eq!(run(cmd.arg("--no-deadlock"), 0)["result"], "ok");

    // --lib resolves a module located outside the spec directory
    let extra = tempfile::tempdir().unwrap();
    fs::write(
        extra.path().join("Helper.tla"),
        "---- MODULE Helper ----\nVal == 0\n====\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("UsesLib.tla"),
        "---- MODULE UsesLib ----\nEXTENDS Helper\nVARIABLE x\nInit == x = Val\nNext == x' = x\n====\n",
    )
    .unwrap();
    fs::write(dir.path().join("UsesLib.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let lib_cmd = || {
        let mut c = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        c.current_dir(dir.path())
            .args(["check", "UsesLib.tla", "--json", "--cpu"])
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_CACHE_DIR")
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("WARPSPEC_LIVE_SPILL_RAM")
            .env_remove("WARPSPEC_CUDA_BACKEND");
        c
    };
    assert_eq!(run(&mut lib_cmd(), 150)["result"], "stopped");
    assert_eq!(
        run(lib_cmd().arg("--lib").arg(extra.path()), 0)["result"],
        "ok"
    );

    // --skip-liveness skips a violated temporal PROPERTY
    fs::write(
        dir.path().join("Live.tla"),
        "---- MODULE Live ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nProp == <>(x = 2)\n====\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("Live.cfg"),
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    )
    .unwrap();
    let live_cmd = || {
        let mut c = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        c.current_dir(dir.path())
            .args(["check", "Live.tla", "--json", "--cpu"])
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_CACHE_DIR")
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("WARPSPEC_LIVE_SPILL_RAM")
            .env_remove("WARPSPEC_CUDA_BACKEND");
        c
    };
    assert_eq!(run(&mut live_cmd(), 13)["result"], "violation");
    assert_eq!(run(live_cmd().arg("--skip-liveness"), 0)["result"], "ok");

    // compile options (--tlc-ints, --int-bits, --seq-words, --set-cap) reach compilation cleanly
    let r = run(
        check(&dir).args([
            "--cpu",
            "--cpu-backend",
            "jit",
            "--tlc-ints",
            "--seq-words",
            "2",
            "--set-cap",
            "8",
        ]),
        0,
    );
    assert_eq!(r["cpu_backend"], "jit");
    let r = run(
        check(&dir).args(["--cpu", "--cpu-backend", "jit", "--int-bits", "8"]),
        0,
    );
    assert_eq!(r["cpu_backend"], "jit");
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
    let forced_jit = run(check(&dir).args(["--cpu-backend", "jit"]), 1);
    assert_eq!(forced_jit["result"], "stopped");
    assert_eq!(forced_jit["prints"], json!(["\"startup\""]));
    let spill = run(check(&dir).args(["--spill", "disk"]), 1);
    assert_eq!(spill["prints"], json!([]));

    // --gpu still preserves startup prints when startup settles on a false ASSUME
    fs::write(
        dir.path().join("Settled.tla"),
        "---- MODULE Settled ----\nEXTENDS TLC\nASSUME PrintT(\"startup\") /\\ FALSE\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
    )
    .unwrap();
    fs::write(dir.path().join("Settled.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let mut settled = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    settled
        .current_dir(dir.path())
        .args(["check", "Settled.tla", "--json", "--gpu"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .env_remove("WARPSPEC_CUDA_BACKEND");
    let settled_gpu = run(&mut settled, 1);
    assert_eq!(settled_gpu["result"], "stopped");
    assert_eq!(settled_gpu["prints"], json!(["\"startup\""]));
}

#[test]
fn environment_policies_cannot_be_silently_ignored() {
    let dir = model();
    for (key, value) in [
        ("WARPSPEC_CACHE_DIR", "cache"),
        ("WARPSPEC_CACHE_MAX", "2GiB"),
        ("WARPSPEC_CODE_CACHE_MAX", "0"),
        ("WARPSPEC_LIVE_SPILL_RAM", "512M"),
    ] {
        let r = run(check(&dir).env(key, value), 1);
        assert_eq!(r["result"], "stopped", "{key}={value}: {r}");
        assert_eq!(r["error"]["reason"], "unsupported", "{key}={value}: {r}");
        assert!(
            r["error"]["message"].as_str().unwrap().contains(key),
            "{key}={value}: {r}"
        );
        assert_eq!(r.get("stats"), Some(&Value::Null));
    }
    // whitespace-only values are treated as unset
    for key in [
        "WARPSPEC_CACHE_MAX",
        "WARPSPEC_CODE_CACHE_MAX",
        "WARPSPEC_LIVE_SPILL_RAM",
        "WARPSPEC_CUDA_BACKEND",
    ] {
        let r = run(
            check(&dir)
                .args(["--cpu", "--cpu-backend", "jit"])
                .env(key, "   "),
            0,
        );
        assert_eq!(r["result"], "ok", "{key}: {r}");
    }
    // --cpu ignores WARPSPEC_CUDA_BACKEND
    let cpu_run = run(
        check(&dir)
            .env("WARPSPEC_CUDA_BACKEND", "bogus")
            .arg("--cpu"),
        0,
    );
    assert_eq!(cpu_run["result"], "ok");

    // invalid values fail as usage errors (exit 1)
    for key in [
        "WARPSPEC_CACHE_MAX",
        "WARPSPEC_CODE_CACHE_MAX",
        "WARPSPEC_LIVE_SPILL_RAM",
        "WARPSPEC_CUDA_BACKEND",
    ] {
        let r = run(check(&dir).env(key, "bad"), 1);
        assert_eq!(r["result"], "stopped", "{key}: {r}");
        assert_eq!(r["error"]["kind"], "usage", "{key}: {r}");
        assert!(
            r["error"]["message"].as_str().unwrap().contains(key),
            "{key}: {r}"
        );
    }
}
