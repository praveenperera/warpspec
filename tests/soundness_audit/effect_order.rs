//! Failures and effects in TLC's order: TLC checks Init's states one at a time and stops on the
//! first that fails, and it runs a state's invariants, with their `PrintT`s, as the state is
//! admitted. A search that checks a batch of initial states and keeps the lowest-coded failure,
//! that defers checks while its table has no room, or that starts the runtime before refusing
//! a mode, answers or prints differently

use std::process::Command;

use serde_json::Value;

use crate::harness::{AUTO_COLD, gen_cmd, json, repo, run, stdout};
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
        // the printer and worker each finish the whole action, without Inv
        .chain((0..2).flat_map(|_| (1..=20).map(|i| format!("<<\"emit\", {i}>>"))))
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

/// Next's first disjunct fails on x = 1 and its second prints: TLC 2026.11.28, with one worker
/// or four, repeats `<<"later", 0>>` for each recovery walk, but never prints x = 1
/// because the later action is not reached. `LaterError` raises an Assert there (exit 14); `LaterInv`
/// reaches x = 7, which violates `Inv` (exit 12), and `LaterPruned` reaches it past the
/// CONSTRAINT, where TLC still checks `Inv` (exit 12)
const LATER_DISJUNCT: [(&str, &str, &str, i32); 3] = [
    (
        "LaterError",
        "(x = 1 /\\ Assert(FALSE, \"boom\") /\\ x' = x)",
        "",
        14,
    ),
    ("LaterInv", "(x = 1 /\\ x' = 7)", "", 12),
    ("LaterPruned", "(x = 1 /\\ x' = 7)", "CONSTRAINT Keep\n", 12),
];

/// A search on several workers checks no fixed order of a level's states, but no worker runs
/// a state's later actions after it fails, so the compact set, which checks a level's
/// successors once its states are expanded, stops the model's prints at the failure as the
/// exact search does
#[test]
fn no_later_disjunct_prints_after_a_failure_in_exact_or_compact() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, first, constraint, want) in LATER_DISJUNCT {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == \\/ {first}\n        \\/ (x < 3 /\\ PrintT(<<\"later\", x>>) /\\ x' = x + 1)\nInv == x # 7\nKeep == x < 5\n====\n"
        );
        let cfg =
            format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{constraint}CHECK_DEADLOCK FALSE\n");
        let (tla, cfg) = write_spec(dir.path(), name, &tla, &cfg);
        let modes: [(&str, &[&str]); 2] = [("exact", &[]), ("compact", &["--compact", "16"])];
        for backend in BACKENDS {
            for (label, mode) in modes {
                // tier 0 runs no compact search
                if backend == AUTO_COLD && label != "exact" {
                    continue;
                }
                let base = [
                    "check",
                    arg(&tla),
                    arg(&cfg),
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--threads",
                    "4",
                    "--json",
                ];
                let out = run(&[&base[..], mode].concat());
                let v = json(&out);
                let at = format!("{name} on {backend} {label}");
                assert_eq!(out.status.code(), Some(want), "{at}: {v}");
                if want == 12 {
                    assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                }
                let walks = if want == 14 { 1 } else { 2 };
                assert_eq!(
                    prints(&v),
                    vec![r#"<<"later", 0>>"#; 1 + walks],
                    "{at}: {v}"
                );
            }
        }
    }
}

/// The compact set checks a new successor's invariants as Next generates it, to stop the
/// prints there, and its filter checks them again with no prints. TLC 2026.11.28 on four
/// workers prints each of `LevelPrint`'s four states once (exit 0), and only `Stop`'s line
/// at `x = 8, y = 20`, which fails `Inv` before `x = 8`'s later action prints (exit 12)
#[test]
fn compact_prints_each_invariant_check_once() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases: [(&str, &str, &str, i32, &[&str]); 2] = [
        (
            "LevelPrint",
            "---- MODULE LevelPrint ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x < 3 /\\ x' = x + 1 /\\ y' = TLCGet(\"level\")' * 10 + TLCGet(\"level\")\nInv == PrintT(<<x, y>>)\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            0,
            &["<<0, 0>>", "<<1, 21>>", "<<2, 32>>", "<<3, 43>>"],
        ),
        (
            "Stop",
            "---- MODULE Stop ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == \\/ x = 0 /\\ x' \\in 1..8 /\\ y' = 0\n        \\/ x \\in 1..8 /\\ y = 0 /\\ x' = x /\\ y' \\in 1..20\n        \\/ x = 8 /\\ y = 0 /\\ PrintT(\"later\") /\\ UNCHANGED <<x, y>>\nInv == (x = 8 /\\ y = 20) => (PrintT(\"invariant stopping\") /\\ FALSE)\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            12,
            &["\"invariant stopping\""],
        ),
    ];
    for (name, tla, cfg, want, printed) in cases {
        let (tla, cfg) = write_spec(dir.path(), name, tla, cfg);
        for backend in ["jit", "rustc"] {
            let out = run(&[
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "4",
                "--compact",
                "16",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(want), "{name} {backend}: {v}");
            let mut lines = prints(&v);
            lines.sort_unstable();
            assert_eq!(lines, printed, "{name} {backend}: {v}");
        }
    }
}

/// The spill tier runs a span of states again when their successors overflow its level
/// table, and tells a new successor from a visited one only once the level is expanded, so
/// it cannot print each line once and stop the prints where TLC stops. It refuses any model
/// that prints, before Init runs, whether the model passes (`Rerun`, where TLC 2026.11.28
/// prints 421 lines once each), fails (`LaterInv`) or prints under a SYMMETRY (`SymPrint`)
#[test]
fn the_spill_tier_refuses_a_model_that_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let specs = [
        (
            "Rerun",
            "---- MODULE Rerun ----\nEXTENDS Integers, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x < 3 /\\ PrintT(<<\"from\", x, y>>) /\\ x' = x + 1 /\\ \\E k \\in 1..20 : y' = y * 20 + k\n====\n".to_string(),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n".to_string(),
        ),
        (
            "LaterInv",
            "---- MODULE LaterInv ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == \\/ (x = 1 /\\ x' = 7)\n        \\/ (x < 3 /\\ PrintT(<<\"later\", x>>) /\\ x' = x + 1)\nInv == x # 7\n====\n".to_string(),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n".to_string(),
        ),
        (
            "SymPrint",
            SYM_PRINT_TLA.to_string(),
            SYM_PRINT_CFG.to_string(),
        ),
    ];
    for (name, tla, cfg) in specs {
        let (tla, cfg) = write_spec(dir.path(), name, &tla, &cfg);
        for backend in ["jit", "rustc"] {
            let _ = std::fs::remove_dir_all(&spill);
            let out = run(&[
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "4",
                "--int-bits",
                "14",
                "--compact",
                "16",
                "--slots",
                "64",
                "--spill",
                arg(&spill),
                "--spill-ram",
                "0",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{name} {backend}: {v}");
            assert!(
                v["error"]["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("prints with Print or PrintT")
                        && m.contains("run without --spill")),
                "{name} {backend}: {v}"
            );
            assert!(prints(&v).is_empty(), "{name} {backend}: {v}");
        }
    }
}

/// `b` is a copy of the visited `a` under the SYMMETRY: TLC never checks `Inv` on it
const SYM_PRINT_TLA: &str = "---- MODULE SymPrint ----\nEXTENDS TLC\nCONSTANTS a, b\nVARIABLE p\nInit == p = \"x\"\nNext == \\/ (p = \"x\" /\\ p' = a)\n        \\/ (p = a /\\ p' = b)\n        \\/ (p = a /\\ PrintT(<<\"after\", p>>) /\\ p' = p)\nInv == p # b\nSym == Permutations({a, b})\n====\n";
const SYM_PRINT_CFG: &str = "CONSTANTS a = a\n b = b\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";

/// `b` is a copy of the visited `a` under the SYMMETRY, so TLC 2026.11.28 never checks `Inv`
/// on it and prints `<<"after", a>>` from the later action (exit 0, 2 distinct states); the
/// compact set, which holds every visited state, must not stop the print at it
#[test]
fn a_symmetric_copy_stops_no_compact_print() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "SymPrint", SYM_PRINT_TLA, SYM_PRINT_CFG);
    for backend in ["jit", "rustc"] {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "4",
            "--compact",
            "16",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 2, "{backend}: {v}");
        assert_eq!(prints(&v), ["<<\"after\", a>>"], "{backend}: {v}");
    }
}

/// A search under a memory budget too small for `Budget`'s 512 waiting successors, which a
/// printing model cannot spill, checks them in order once its level ends, and stops at
/// `x = 130` as TLC 2026.11.28 does on four workers (exit 12), printing `0` to `130`
#[test]
fn a_failing_waiting_state_stops_the_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (budget_tla, budget_cfg) = write_spec(
        dir.path(),
        "Budget",
        "---- MODULE Budget ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x = 0 /\\ x' \\in 1..512\nInv == PrintT(x) /\\ x # 130\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let tlc: Vec<String> = (0..=130).map(|i| i.to_string()).collect();
    for backend in ["jit", "rustc"] {
        let out = run(&[
            "check",
            arg(&budget_tla),
            arg(&budget_cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "4",
            "--auto-ram",
            "2048",
            "--no-dense-bitmap",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "Budget {backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "Budget {backend}: {v}");
        let mut lines = prints(&v);
        lines.sort_by_key(|l| l.parse::<u32>().expect("a number"));
        assert_eq!(lines, tlc, "Budget {backend}: {v}");
    }
}
