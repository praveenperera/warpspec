//! Exercise CLI parsing, preflight refusals and backend selection
#[path = "support/harness.rs"]
mod harness;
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
fn continued_search_reports_shortest_traces() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in ["auto", "interp", "jit", "rustc"] {
        let r = run(
            check(&dir).args(["--continue", "--cpu-backend", backend]),
            12,
        );
        assert_eq!(r["stats"]["generated"], 4);
        assert_eq!(r["violations"][0]["name"], "Inv");
        assert_eq!(r["violations"][0]["depth"], 3);
        assert_eq!(r["trace"][2]["vars"]["x"], 2);
    }
}

#[test]
fn continued_next_error_reuses_the_admitted_trace() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.tla"),
        r#"---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 \div (1 - x)
Inv == x # 1
====
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in ["auto", "interp", "jit", "rustc"] {
        for (flags, code) in [(&[][..], 11), (&["--no-deadlock"], 255)] {
            let r = run(
                check(&dir)
                    .args(["--continue", "--cpu-backend", backend])
                    .args(flags),
                code,
            );
            assert_eq!(r["invariants_before_stop"], json!(["Inv"]));
            assert_eq!(harness::continued_stop(&r)["generated"], 2);
            assert_eq!(harness::continued_stop(&r)["distinct"], 2);
            assert_eq!(harness::continued_stop(&r)["queue"], 0);
            assert_eq!(r["trace"][1]["vars"]["x"], 1);
            let error = if code == 11 {
                "error_before_stop"
            } else {
                "error"
            };
            assert_eq!(r[error]["kind"], "next_evaluation");
        }
    }
}

#[test]
fn tlc_continues_in_occurrence_order_and_exits_zero() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in ["auto", "interp", "jit", "rustc"] {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args(["tlc", "-workers", "1", "-continue", "-tool", "Ring.tla"])
            .env("WARPSPEC_CPU_BACKEND", backend)
            .output()
            .unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(0), "{text}");
        assert_eq!(text.matches("@!@!@STARTMSG 2110:1").count(), 1, "{text}");
        assert!(
            text.contains("4 states generated, 3 distinct states found"),
            "{text}"
        );
    }
}

#[test]
fn unsupported_requests_stop_without_search_results() {
    let dir = model();
    for flags in [
        &["--gpu", "--simulate"][..],
        &[
            "--gpu",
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
        &["--simulate", "--continue"],
        &["--generate", "--continue"],
        &["--simulate", "--generate"],
        &["--simulate", "--compact", "10"],
        &["--simulate", "--depth", "0"],
        &["--seed", "5"],
        &["--generate", "--replay", "0"],
        &["--compact", "0"],
        &["--compact", "16", "--fp128"],
        &["--compact", "16", "--no-dense-bitmap"],
        &["--compact", "16", "--auto-ram", "1K"],
        &["--spill", "disk", "--auto-ram", "1K"],
        &["--slots", "16", "--auto-ram", "1K"],
        &["--frontier", "0"],
        &["--fp128", "--no-dense-bitmap"],
        &["--spill-ram", "512M"],
        &["--checkpoint", "x", "--gpu"],
        &["--dfid", "3", "--checkpoint", "save"],
        &["--checkpoint-interval", "10"],
        &["--build-only", "--no-cache"],
        &["--dump-trace-tla", "123.tla"],
        &["--cache-max", "bogus"],
        &["--gpu-device", "65536"],
        &["--cpu-backend", "bad"],
        &["--unsafe-symmetry-liveness"],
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
fn cpu_storage_and_depth_are_resolved_before_device_selection() {
    let dir = model();
    for flags in [
        &["--compact", "2^10"][..],
        &["--compact", "2^10", "--slots", "1"],
        &["--spill", "spill"],
        &["--spill", "spill", "--spill-ram", "0"],
        &["--auto-ram", "0"],
        &["--fp128"],
        &["--no-dense-bitmap"],
        &["--dfid", "4"],
        &["--slots", "2^6"],
        &["--frontier", "1"],
        &["--threads", "2"],
    ] {
        let refused = run(check(&dir).args(flags).arg("--gpu"), 1);
        assert_eq!(refused["gpu_ineligible"]["outcome"], "refused", "{refused}");
        assert_eq!(refused["gpu_ineligible"]["blockers"][0]["kind"], "mode");
        assert_eq!(
            refused["gpu_ineligible"]["blockers"][0]["subject"]["name"],
            flags[0]
        );
        assert_eq!(refused["error"]["reason"], "unsupported");
        assert!(refused["stats"].is_null());
        for cpu in ["auto", "jit", "rustc"] {
            let r = run(check(&dir).args(flags).args(["--cpu-backend", cpu]), 0);
            assert_eq!(
                r["cpu_backend"],
                if cpu == "rustc" { cpu } else { "jit" },
                "{flags:?}: {r}"
            );
            if cpu == "auto" {
                assert_eq!(r["gpu_ineligible"]["outcome"], "cpu_fallback");
            } else {
                assert!(r["gpu_ineligible"].is_null());
            }
            assert_eq!(r["result"], "ok");
            let kind = &r["runner"]["index"]["kind"];
            match flags {
                ["--compact", ..] => assert_eq!(kind, "compact", "{r}"),
                ["--fp128"] => assert_eq!(kind, "wide", "{r}"),
                ["--threads", ..] => assert_eq!(kind, "bitmap", "{r}"),
                ["--slots", ..] | ["--no-dense-bitmap"] => assert_eq!(kind, "narrow", "{r}"),
                ["--auto-ram", "0"] | ["--spill", _, "--spill-ram", "0"] => {
                    assert_eq!(kind, "spill", "{r}")
                }
                _ => {}
            }
            assert_eq!(
                r["stats"]["generated"],
                if flags[0] == "--dfid" { 7 } else { 4 }
            );
            assert_eq!(r["stats"]["distinct"], 3);
            assert_eq!(r["stats"]["depth"], 3);
        }
    }
}

#[test]
fn exhausted_storage_and_failed_writes_never_retry_with_defaults() {
    let dir = model();
    for cpu in ["auto", "jit", "rustc"] {
        let cmd = || {
            let mut c = check(&dir);
            c.args(["--cpu-backend", cpu]);
            c
        };
        let full = run(cmd().args(["--slots", "1"]), 1);
        assert_eq!(full["error"]["kind"], "capacity", "{full}");
        assert!(full["stats"].is_null());
        let broken = run(cmd().args(["--spill", "Ring.tla", "--spill-ram", "0"]), 1);
        assert_eq!(broken["error"]["reason"], "fault", "{broken}");
        assert!(broken["stats"].is_null());
        assert!(broken["trace"].is_null());
    }
}

#[test]
fn storage_preserves_a_violation_on_a_pruned_successor() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.tla"),
        include_str!("../specs/regress/SpillFullPruned.tla").replace("SpillFullPruned", "Ring"),
    )
    .unwrap();
    fs::write(
        dir.path().join("Ring.cfg"),
        include_str!("../specs/regress/SpillFullPruned.cfg"),
    )
    .unwrap();
    for cpu in ["interp", "jit", "rustc"] {
        for flags in [
            &[][..],
            &["--compact", "16"],
            &["--dfid", "3"],
            &["--no-dense-bitmap"],
            &["--fp128"],
            &["--auto-ram", "0"],
            &["--spill", "disk", "--spill-ram", "0"],
            &["--threads", "4"],
        ] {
            let mut cmd = check(&dir);
            cmd.args(["--cpu", "--cpu-backend", cpu]).args(flags);
            if cpu == "interp"
                && matches!(
                    flags.first(),
                    Some(&("--compact" | "--auto-ram" | "--spill"))
                )
            {
                let r = run(&mut cmd, 1);
                assert_eq!(r["error"]["reason"], "unsupported");
                assert!(r["stats"].is_null());
                continue;
            }
            let r = run(&mut cmd, 12);
            assert_eq!(r["cpu_backend"], cpu);
            assert_eq!(r["stats"]["generated"], 66, "{r}");
            assert_eq!(r["stats"]["distinct"], 64);
            assert_eq!(r["stats"]["depth"], 2);
            assert_eq!(r["violation"]["property"], "Inv");
            assert_eq!(
                r["trace"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|step| step["vars"]["x"].as_u64().unwrap())
                    .collect::<Vec<_>>(),
                [0, 64]
            );
        }
    }
    let full = run(check(&dir).args(["--frontier", "1"]), 1);
    assert_eq!(full["error"]["kind"], "capacity", "{full}");
    assert!(full["stats"].is_null());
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
    assert_eq!(spill["prints"], json!(["\"startup\""]));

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
        let r = run(check(&dir).env(key, value), 0);
        assert_eq!(r["result"], "ok", "{key}={value}: {r}");
        assert_eq!(r["stats"]["distinct"], 3);
    }
    for flag in [
        &["--cache-dir", "cache"][..],
        &["--cache-max", "unlimited"],
        &["--no-cache"],
    ] {
        let r = run(
            check(&dir)
                .args(flag)
                .args(["--cpu-backend", "jit", "--fp128"]),
            0,
        );
        assert_eq!(r["runner"]["index"]["kind"], "wide", "{r}");
        assert_eq!(r["stats"]["distinct"], 3);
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

#[test]
fn continued_initial_totals_follow_the_raising_operation() {
    let dir = model();
    for (site, x, expr, generated) in [
        ("INVARIANT", 1, "<<1>>[x+4]", 4),
        ("CONSTRAINT", 2, "<<1>>[x+4]", 4),
        ("INVARIANT", 1, "1 \\div 0", 2),
    ] {
        fs::write(
            dir.path().join("Ring.tla"),
            format!(
                r#"---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..3
Next == x' = x
Earlier == x # 0
Bad == IF x = {x} THEN {expr} = 1 ELSE TRUE
====
"#
            ),
        )
        .unwrap();
        for earlier in ["", "INVARIANT Earlier"] {
            fs::write(
                dir.path().join("Ring.cfg"),
                format!("INIT Init NEXT Next {earlier} {site} Bad"),
            )
            .unwrap();
            for backend in ["auto", "interp"] {
                let report = run(
                    check(&dir).args(["--cpu", "--continue", "--cpu-backend", backend]),
                    75,
                );
                let totals = if earlier.is_empty() && site == "CONSTRAINT" {
                    &report["stats"]
                } else {
                    harness::continued_stop(&report)
                };
                assert_eq!(totals["generated"], generated, "{report}");
                assert_eq!(totals["distinct"], 2, "{report}");
                assert_eq!(totals["queue"], 2, "{report}");
                if !earlier.is_empty() {
                    assert_eq!(report["invariants_before_stop"], json!(["Earlier"]));
                    assert_eq!(report["violations"][0]["states"], 1);
                }
                let reason = report["error"]["message"].as_str().unwrap();
                assert!(
                    reason.contains(if generated == 4 {
                        "out of bounds"
                    } else {
                        "\\div is 0"
                    }),
                    "{report}"
                );
            }
        }
    }
}

#[test]
fn continued_diagnostics_are_not_search_violations() {
    let dir = model();
    for (next, inv, cfg, code, earlier) in [
        (
            "x' = 1 \\/ x' = <<1>>[x+4]",
            "x # 1",
            "CONSTRAINT Keep",
            75,
            json!(["Inv"]),
        ),
        (
            "x = 0 /\\ x' \\in {1,2}",
            "IF x = 1 THEN <<1>>[x+4] = 1 ELSE x # 2",
            "",
            255,
            json!([]),
        ),
    ] {
        fs::write(dir.path().join("Ring.tla"),format!("---- MODULE Ring ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == {next}\nKeep == x # 1\nInv == {inv}\n====\n")).unwrap();
        fs::write(
            dir.path().join("Ring.cfg"),
            format!("INIT Init NEXT Next INVARIANT Inv {cfg} CHECK_DEADLOCK FALSE"),
        )
        .unwrap();
        for backend in ["auto", "interp"] {
            let report = run(
                check(&dir).args(["--cpu", "--continue", "--cpu-backend", backend]),
                code,
            );
            assert_eq!(report["invariants_before_stop"], earlier, "{report}");
            assert_eq!(harness::continued_stop(&report)["generated"], 2);
            assert!(
                report["error"]["message"]
                    .as_str()
                    .unwrap()
                    .contains("out of bounds"),
                "{report}"
            );
            if code == 75 {
                let failure = &report["failures_before_stop"][0];
                assert_eq!(failure["states"], 1);
                assert_eq!(failure["trace"][1]["vars"]["x"], 1);
            } else {
                assert_eq!(report["trace"][1]["vars"]["x"], 1);
                assert_eq!(report["violations"].as_array().unwrap().len(), 1);
            }
        }
    }
}
