//! Failures and effects in TLC's order: TLC checks Init's states one at a time and stops on the
//! first that fails, and it runs a state's invariants, with their `PrintT`s, as the state is
//! admitted. A search that checks a batch of initial states and keeps the lowest-coded failure,
//! that defers checks while its table has no room, or that starts the runtime before refusing
//! a mode, answers or prints differently

use std::process::Command;

use serde_json::Value;

use crate::harness::{gen_cmd, json, repo, run, stdout};
use crate::support::{BACKENDS, arg, write_spec};

/// B fails on x = 1, Init's first state, and A on x = 2: TLC 2026.11.28 with one worker
/// reports B's violation on x = 1 and exits 12
const INIT_RANK_TLA: &str = r#"---- MODULE InitRank ----
EXTENDS Naturals
VARIABLE x
Init == x \in {1, 2}
Next == UNCHANGED x
A == x # 2
B == x # 1
====
"#;
const INIT_RANK_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT A B\nCHECK_DEADLOCK FALSE\n";

/// Init prints once: TLC prints "Init effect" and passes
const PRINT_INIT_TLA: &str = r#"---- MODULE PrintInit ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ PrintT("Init effect")
Next == UNCHANGED x
====
"#;
const PRINT_INIT_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// Init and Next both print: TLC prints "Init effect" and then "step" for each successor
const PRINT_STEP_TLA: &str = r#"---- MODULE PrintStep ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ PrintT("Init effect")
Next == PrintT("step") /\ UNCHANGED x
====
"#;

/// Next prints each successor and Inv each state it checks: TLC 2026.11.28 with one worker
/// prints check 0, then emit i and check i in turn up to 16, where Inv fails (exit 12)
const PRINT_ROOM_TLA: &str = r#"---- MODULE PrintRoom ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ \E i \in 1..20 : PrintT(<<"emit", i>>) /\ x' = i
Inv == PrintT(<<"check", x>>) /\ x # 16
====
"#;
const PRINT_ROOM_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// The lines TLC prints on PrintRoom before it stops
fn print_room_tlc() -> Vec<String> {
    std::iter::once("<<\"check\", 0>>".to_owned())
        .chain((1..=16).flat_map(|i| [format!("<<\"emit\", {i}>>"), format!("<<\"check\", {i}>>")]))
        .collect()
}

fn prints(v: &Value) -> Vec<&str> {
    v["prints"]
        .as_array()
        .expect("prints")
        .iter()
        .map(|p| p.as_str().expect("a line"))
        .collect()
}

#[test]
fn the_first_failing_initial_state_in_inits_order_wins() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "InitRank", INIT_RANK_TLA, INIT_RANK_CFG);
    let spill = dir.path().join("spill");
    let modes: [&[&str]; 4] = [
        &["--threads", "1"],
        &[],
        &["--threads", "1", "--compact", "64"],
        &[
            "--threads",
            "1",
            "--compact",
            "64",
            "--spill",
            arg(&spill),
            "--spill-ram",
            "0",
        ],
    ];
    for backend in BACKENDS {
        for mode in modes {
            let base = [
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            let out = run(&[&base[..], mode].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{backend} {mode:?}: {v}");
            assert_eq!(v["violation"]["property"], "B", "{backend} {mode:?}: {v}");
            let xs: Vec<_> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["vars"]["x"].clone())
                .collect();
            assert_eq!(xs, [Value::from(1)], "{backend} {mode:?}: {v}");
        }

        // under the cfg's VIEW, x = 0's error evaluating A comes before B fails on x = 1 and
        // before the VIEW faults on x = 2: TLC exits 75 on x = 0
        for threads in [&["--threads", "1"][..], &[]] {
            let base = [
                "check",
                "tests/specs/ViewInitRank.tla",
                "tests/specs/ViewInitRank.cfg",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            let out = run(&[&base[..], threads].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(75), "{backend} {threads:?}: {v}");
            assert_eq!(
                v["error"]["kind"], "evaluation",
                "{backend} {threads:?}: {v}"
            );
            assert!(
                v["error"]["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("invariant A failed on an initial state")),
                "{backend} {threads:?}: {v}"
            );
            let xs: Vec<_> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["vars"]["x"].clone())
                .collect();
            assert_eq!(xs, [Value::from(0)], "{backend} {threads:?}: {v}");
        }
    }
}

/// A model whose only print is Init's runs under `--compact` and `--spill` on one worker,
/// printing it once as TLC does, while one that prints as it searches is refused before Init
/// runs, so the refused run has printed nothing
#[test]
fn init_prints_run_compact_and_spill_and_a_refusal_prints_nothing() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "PrintInit", PRINT_INIT_TLA, PRINT_INIT_CFG);
    let (step_tla, step_cfg) = write_spec(dir.path(), "PrintStep", PRINT_STEP_TLA, PRINT_INIT_CFG);
    let spill = dir.path().join("spill");
    let modes: [&[&str]; 2] = [
        &["--compact", "64"],
        &[
            "--compact",
            "64",
            "--spill",
            arg(&spill),
            "--spill-ram",
            "0",
        ],
    ];
    for backend in BACKENDS {
        let base = [
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ];
        let out = run(&base);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(prints(&v), ["\"Init effect\""], "{backend}: {v}");

        // Init's print is done in Init's order before the compact set or the spill tier
        // takes the states, once
        for mode in modes {
            let _ = std::fs::remove_dir_all(&spill);
            let out = run(&[&base[..], mode].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend} {mode:?}: {v}");
            assert_eq!(prints(&v), ["\"Init effect\""], "{backend} {mode:?}: {v}");
        }

        // the refusal comes before Init runs, so a refused run has printed nothing
        let step = [
            "check",
            arg(&step_tla),
            arg(&step_cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ];
        for mode in modes {
            let _ = std::fs::remove_dir_all(&spill);
            let out = run(&[&step[..], mode].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{backend} {mode:?}: {v}");
            assert!(
                v["error"]["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("PrintT")),
                "{backend} {mode:?}: {v}"
            );
            assert!(prints(&v).is_empty(), "{backend} {mode:?}: {v}");
        }
    }
}

#[test]
fn a_table_short_of_room_keeps_tlcs_print_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "PrintRoom", PRINT_ROOM_TLA, PRINT_ROOM_CFG);
    let want = print_room_tlc();
    for backend in BACKENDS {
        for with_ck in [false, true] {
            let ck = dir.path().join(format!("ck-{backend}"));
            let _ = std::fs::remove_dir_all(&ck);
            let mut args = vec![
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ];
            if with_ck {
                args.extend(["--checkpoint", arg(&ck)]);
            }
            let out = run(&args);
            let v = json(&out);
            assert_eq!(
                out.status.code(),
                Some(12),
                "{backend} checkpoint={with_ck}: {v}"
            );
            assert_eq!(prints(&v), want, "{backend} checkpoint={with_ck}: {v}");
        }
    }

    // a table of 16 slots and 256 bytes has no room for x = 0's 20 successors, so the run
    // must grow it in place and check each successor as it is admitted, with or without a
    // checkpoint, not defer the checks until Next returns. The model's one-word dense bitmap
    // never fills, so the run keeps the table
    let model = dir.path().join("model.rs");
    let generated = gen_cmd()
        .arg(&tla)
        .arg(&cfg)
        .arg(&model)
        .arg("--emit-lir")
        .arg(dir.path().join("model.lir"))
        .output()
        .expect("run the generator");
    assert!(
        generated.status.success(),
        "{}",
        String::from_utf8_lossy(&generated.stderr)
    );
    for with_ck in [false, true] {
        let ck = dir.path().join("ck-runner");
        let _ = std::fs::remove_dir_all(&ck);
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.arg("__runner")
            .arg("--model")
            .arg(&model)
            .arg("--description")
            .arg(dir.path().join("model.json"))
            .args([
                "--",
                "gen-cpu-bfs",
                "--installed",
                "--threads",
                "1",
                "--auto-start",
                "16",
                "--auto-ram",
                "256",
                "--no-dense-bitmap",
            ])
            .current_dir(repo());
        if with_ck {
            cmd.arg("--checkpoint").arg(&ck);
        }
        let out = cmd.output().expect("run the zero-rustc runner");
        let text = stdout(&out);
        let got: Vec<&str> = text
            .lines()
            .filter_map(|l| l.strip_prefix("print: "))
            .collect();
        assert_eq!(got, want, "checkpoint={with_ck}:\n{text}");
        let v: Value = serde_json::from_str(text.lines().last().expect("a summary"))
            .unwrap_or_else(|e| panic!("{e}: {text}"));
        assert_eq!(v["violation"]["name"], "Inv", "checkpoint={with_ck}: {v}");
        let xs: Vec<_> = v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| s["vars"]["x"].clone())
            .collect();
        assert_eq!(
            xs,
            [Value::from(0), Value::from(16)],
            "checkpoint={with_ck}: {v}"
        );
    }
}
