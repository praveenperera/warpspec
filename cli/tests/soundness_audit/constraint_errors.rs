//! An error evaluating the CONSTRAINT on an initial state: TLC checks each initial state as
//! Init finds it, so the error stops computing the initial states (exit 75), after an earlier
//! state's invariant violation where there is one (exit 12). The generator once refused it as
//! an internal error (exit 1)

use serde_json::Value;
use tempfile::tempdir;

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// `Con` divides by zero at x = 1
fn spec(name: &str, init: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in {init}\nNext == x < 2 /\\ x' = x + 1\nInv == x # 0\nCon == 1 \\div (x - 1) # 7\n====\n"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n";

fn check(name: &str, init: &str, backend: &str) -> (Option<i32>, Value) {
    let dir = tempdir().unwrap();
    let (p, c) = write_spec(dir.path(), name, &spec(name, init), CFG);
    let out = run(&[
        "check",
        arg(&p),
        arg(&c),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ]);
    (out.status.code(), json(&out))
}

/// TLC 2.19 on `Init == x \in {1, 2}` stops on the division by zero (exit 75) before any state
#[test]
fn a_constraint_error_on_the_first_initial_state_stops_init() {
    for b in BACKENDS {
        let (code, v) = check("CN2", "{1, 2}", b);
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{b}: {v}");
        let message = v["error"]["message"].as_str().expect("a message");
        assert!(
            message.starts_with("Error: Evaluating Init failed: ")
                && message.contains("division by zero"),
            "{b}: {message}"
        );
    }
}

/// TLC 2.19 on `Init == x \in {0, 1}` checks x = 0 before the CONSTRAINT fails on x = 1, so it
/// reports `Inv` violated by the initial state x = 0 (exit 12)
#[test]
fn a_constraint_error_after_a_violating_initial_state_reports_the_violation() {
    for b in BACKENDS {
        let (code, v) = check("CN1", "{0, 1}", b);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 1, "{b}: {v}");
        assert_eq!(trace[0]["vars"]["x"], 0, "{b}: {v}");
    }
}

/// Prints emitted inside a CONSTRAINT before an assertion error on the first or a later
/// initial state must be preserved alongside exit 75 (`init_evaluation`), as TLC prints them
#[test]
fn a_constraint_error_preserves_pre_error_prints() {
    let first = "---- MODULE CP1 ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 1\nNext == UNCHANGED x\nCon == PrintT(x) /\\ Assert(FALSE, \"constraint failed\")\n====\n";
    let later = "---- MODULE CP2 ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nCon == PrintT(x) /\\ (IF x = 1 THEN Assert(FALSE, \"constraint failed\") ELSE TRUE)\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for (name, tla, want_prints) in [
            ("CP1", first, serde_json::json!(["1"])),
            ("CP2", later, serde_json::json!(["0", "1"])),
        ] {
            let dir = tempdir().unwrap();
            let (p, c) = write_spec(dir.path(), name, tla, cfg);
            let out = run(&[
                "check",
                arg(&p),
                arg(&c),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(75), "{name} on {b}: {v}");
            assert_eq!(v["error"]["kind"], "init_evaluation", "{name} on {b}: {v}");
            assert_eq!(v["prints"], want_prints, "{name} on {b}: {v}");
        }
    }
}

/// TLC checks initial states in Init order, stopping at `x = 0` violating `B` (exit 12) even
/// though `x = 1` violates earlier-declared `A` and `x = 2` fails `CONSTRAINT Keep`: across
/// exact, compact, spill, DFID, simulate, and `--no-trace` on both CPU backends
#[test]
fn initial_states_report_first_violation_in_init_order_before_later_constraint_error() {
    let tla = "---- MODULE IR1 ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in 0..2\nNext == x' = x\nKeep == IF x = 2 THEN Assert(FALSE, \"boom\") ELSE TRUE\nA == x # 1\nB == x # 0\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS A B\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n";
    let modes: [(&str, &[&str]); 6] = [
        ("exact", &[]),
        ("compact", &["--compact", "16"]),
        (
            "spill",
            &[
                "--compact",
                "16",
                "--slots",
                "64",
                "--spill",
                "SPILL",
                "--spill-ram",
                "0",
            ],
        ),
        ("dfid", &["--dfid", "5"]),
        (
            "simulate",
            &["--simulate", "--seed", "1", "--traces", "5", "--depth", "5"],
        ),
        ("no-trace", &["--no-trace"]),
    ];
    for b in BACKENDS {
        for (label, mode) in modes {
            let dir = tempdir().unwrap();
            let (p, c) = write_spec(dir.path(), "IR1", tla, cfg);
            let spill = dir.path().join("spill");
            let mut args = vec![
                "check",
                arg(&p),
                arg(&c),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ];
            for a in mode {
                args.push(if *a == "SPILL" { arg(&spill) } else { a });
            }
            let out = run(&args);
            let v = json(&out);
            let at = format!("{b} {label}");
            assert_eq!(out.status.code(), Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "B", "{at}: {v}");
            if label == "no-trace" {
                assert_eq!(v["trace"], Value::Null, "{at}: {v}");
            } else {
                let trace = v["trace"].as_array().expect("a trace");
                assert_eq!(trace.len(), 1, "{at}: {v}");
                assert_eq!(trace[0]["vars"]["x"], 0, "{at}: {v}");
            }
        }
    }
}
