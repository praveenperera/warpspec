//! An error evaluating the CONSTRAINT on an initial state: TLC checks each initial state as
//! Init finds it, so the error stops computing the initial states (exit 75), after an earlier
//! state's invariant violation where there is one (exit 12). The generator once refused it as
//! an internal error (exit 1)

use serde_json::Value;
use tempfile::tempdir;

use crate::gen_error_class::{Answer, Decline, EVERY_BACKEND, forced};
use crate::harness::{AUTO_COLD, counts, json, run};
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
    for b in EVERY_BACKEND {
        let (code, v) = check("CN2", "{1, 2}", b);
        crate::evaluation_order::assert_answer(
            b,
            code,
            &v,
            &crate::evaluation_order::Answer::error(75, "init_evaluation", (0, 1, 1), &[]),
        );
        assert_eq!(v["error"]["kind"], "init_evaluation", "{b}: {v}");
        let message = v["error"]["message"].as_str().expect("a message");
        assert_eq!(message, r"The second argument of \div is 0.", "{b}");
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
/// initial state must be preserved alongside exit 75 (`init_evaluation`), as TLC prints them.
/// A compiled search asked for by name is granted no effects, so it declines
#[test]
fn a_constraint_error_preserves_pre_error_prints() {
    let first = "---- MODULE CP1 ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 1\nNext == UNCHANGED x\nCon == PrintT(x) /\\ Assert(FALSE, \"constraint failed\")\n====\n";
    let later = "---- MODULE CP2 ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nCon == PrintT(x) /\\ (IF x = 1 THEN Assert(FALSE, \"constraint failed\") ELSE TRUE)\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n";
    for b in EVERY_BACKEND {
        for (name, tla, want) in [
            ("CP1", first, Answer::new(75, (0, 1, 1)).prints(&["1"])),
            ("CP2", later, Answer::new(75, (1, 2, 1)).prints(&["0", "1"])),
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
            let at = format!("{name} on {b}");
            if forced(b) {
                Decline::Effects.assert(&at, out.status.code(), &v);
                continue;
            }
            want.assert(&at, out.status.code(), &v);
            assert_eq!(v["error"]["kind"], "init_evaluation", "{name} on {b}: {v}");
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
    for b in EVERY_BACKEND {
        for (label, mode) in modes {
            if b == "interp" && matches!(label, "compact" | "spill") {
                continue;
            }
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
            if forced(b) && matches!(label, "dfid" | "simulate") {
                use crate::evaluation_order::{
                    Decline, assert_decline_noted, assert_declined, leaves_initial_open,
                };
                let why = match label {
                    "dfid" => Decline::Runner("incomplete Init batch"),
                    _ => Decline::Generation(
                        "compiled walks require safety checks and a complete initial vector without VIEW",
                    ),
                };
                if !leaves_initial_open(&v) {
                    assert_declined(&at, out.status.code(), &v, why);
                    continue;
                }
                assert_decline_noted(&at, &v, why);
            }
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

/// A CONSTRAINT error on a later initial state, where Init's branches after it raise an error
/// or print. TLC's breadth-first search stops computing Init there. For LateError the normal
/// search reports `Inv` violated by x = 0 (exit 12). Like TLC's `-continue`, `check --continue`
/// reports that violation and then stops on the CONSTRAINT error at x = 1, exiting 75 after 2
/// states generated and 1 distinct. LateCut stops on the CONSTRAINT error (exit 75) after
/// the two Init and CONSTRAINT print pairs. DFID and simulation compute all of Init
/// first and print its three lines before the two CONSTRAINT lines, and name x = 1 as the
/// state the CONSTRAINT error happened in
#[test]
fn a_later_constraint_error_refuses_modes_that_compute_all_of_init() {
    use crate::evaluation_order::{
        Decline, assert_decline_noted, assert_declined, leaves_initial_open,
    };

    let late_error = "---- MODULE LateError ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == (x = 0) \\/ (x = 1) \\/ (x = 2 /\\ Assert(FALSE, \"late init\"))\nNext == UNCHANGED x\nKeep == x = 1 => Assert(FALSE, \"constraint\")\nInv == x # 0\n====\n";
    let late_cut = "---- MODULE LateCut ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in 0..2 /\\ PrintT(<<\"init\", x>>)\nNext == UNCHANGED x\nKeep == PrintT(<<\"keep\", x>>) /\\ (x = 1 => Assert(FALSE, \"constraint\"))\n====\n";
    let error_cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let cut_cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n";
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
        ("continue", &["--continue"]),
        ("dfid", &["--dfid", "5"]),
        (
            "simulate",
            &["--simulate", "--num-traces", "1", "--depth", "5"],
        ),
    ];
    let cut_prints = serde_json::json!([
        "<<\"init\", 0>>",
        "<<\"keep\", 0>>",
        "<<\"init\", 1>>",
        "<<\"keep\", 1>>"
    ]);
    let simulated_cut_prints = serde_json::json!([
        "<<\"init\", 0>>",
        "<<\"init\", 1>>",
        "<<\"init\", 2>>",
        "<<\"keep\", 0>>",
        "<<\"keep\", 1>>"
    ]);
    for b in EVERY_BACKEND {
        for (name, tla, cfg) in [
            ("LateError", late_error, error_cfg),
            ("LateCut", late_cut, cut_cfg),
        ] {
            for (label, mode) in modes {
                if b == "interp" && mode.contains(&"--compact") {
                    continue;
                }
                let dir = tempdir().unwrap();
                let (p, c) = write_spec(dir.path(), name, tla, cfg);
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
                let at = format!("{name} on {b} {label}");
                let decline = match (name, label) {
                    ("LateError", "dfid") if forced(b) => {
                        Some(Decline::Runner("incomplete Init batch"))
                    }
                    ("LateError", "simulate") if forced(b) => Some(Decline::Generation(
                        "compiled walks require safety checks and a complete initial vector without VIEW",
                    )),
                    ("LateCut", "simulate") if forced(b) => Some(Decline::Generation(
                        "this walk requires the interpreter for TLC runtime operations, properties or seeded draws",
                    )),
                    ("LateCut", "continue") if forced(b) => Some(Decline::Generation(
                        "continued checks with properties or runtime effects require the interpreter",
                    )),
                    ("LateCut", _) if forced(b) || mode.contains(&"--compact") => {
                        Some(Decline::Effects)
                    }
                    _ => None,
                };
                if let Some(why) = decline {
                    if (name, label) != ("LateError", "dfid") || !leaves_initial_open(&v) {
                        assert_declined(&at, out.status.code(), &v, why);
                        continue;
                    }
                    // the interpreter computes all of Init here too before it checks a state
                    assert_decline_noted(&at, &v, why);
                }
                match (name, label) {
                    (_, "simulate") => {
                        assert_eq!(out.status.code(), Some(255), "{at}: {v}");
                        assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
                        if b == AUTO_COLD {
                            assert_eq!(v["tier0"]["outcome"], "fallback", "{at}: {v}");
                        }
                        if name == "LateCut" {
                            assert_eq!(v["simulation"]["states_generated"], 3, "{at}: {v}");
                            assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{at}: {v}");
                            assert_eq!(v["trace"][0]["vars"]["x"], 1, "{at}: {v}");
                        }
                        let message = v["error"]["message"].as_str().expect("a message");
                        let (raised, prints) = match name {
                            "LateError" => ("\"late init\"", serde_json::json!([])),
                            _ => ("\"constraint\"", simulated_cut_prints.clone()),
                        };
                        assert!(message.contains(raised), "{at}: {message}");
                        assert_eq!(v["prints"], prints, "{at}: {v}");
                    }
                    (_, "dfid") => {
                        assert_eq!(out.status.code(), Some(75), "{at}: {v}");
                        assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
                        let (totals, prints) = if name == "LateCut" {
                            assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{at}: {v}");
                            assert_eq!(v["trace"][0]["vars"]["x"], 1, "{at}: {v}");
                            ((1, 3, 1), simulated_cut_prints.clone())
                        } else {
                            assert!(v["trace"].is_null(), "{at}: {v}");
                            ((0, 0, 0), serde_json::json!([]))
                        };
                        assert_eq!(counts(&v), totals, "{at}: {v}");
                        assert_eq!(v["prints"], prints, "{at}: {v}");
                    }
                    ("LateError", "continue") => {
                        assert_eq!(out.status.code(), Some(75), "{at}: {v}");
                        assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
                        assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}");
                        let kinds: Vec<_> = v["violations"]
                            .as_array()
                            .expect("violations")
                            .iter()
                            .map(|f| f["kind"].as_str().expect("violation kind"))
                            .collect();
                        assert_eq!(kinds, ["invariant", "init_evaluation"], "{at}: {v}");
                        assert_eq!(v["violations"][0]["trace"][0]["vars"]["x"], 0, "{at}: {v}");
                    }
                    ("LateError", _) => {
                        assert_eq!(out.status.code(), Some(12), "{at}: {v}");
                        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                        let trace = v["trace"].as_array().expect("a trace");
                        assert_eq!(trace.len(), 1, "{at}: {v}");
                        assert_eq!(trace[0]["vars"]["x"], 0, "{at}: {v}");
                    }
                    _ => {
                        assert_eq!(out.status.code(), Some(75), "{at}: {v}");
                        assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
                        assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}");
                        assert!(v["trace"].is_null(), "{at}: {v}");
                        assert_eq!(v["prints"], cut_prints, "{at}: {v}");
                    }
                }
            }
        }
    }
}
