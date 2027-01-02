//! How an action composition `A \cdot B` stops, and a successor that leaves a variable
//! unassigned: TLC collects all of A's successors before it counts any of them or runs B, so
//! an error in A stops the run with none of A's successors counted, and any error but a false
//! `Assert` raised in the composition is TLC's general error (exit 255). A successor that
//! leaves a variable unassigned, in a composition or in a plain Next, is generated and then
//! rejected (exit 75), so it counts. Checked on both CPU backends, in memory, in the compact
//! set and spilled, with and without a trace, and beside a liveness PROPERTY

use serde_json::{Value, json};

use crate::evaluation_order::{Decline, assert_declined, forces_compiled};
use crate::gen_error_class::EVERY_BACKEND;
use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, check_modes, write_spec};

/// A Next over x and y, and TLC 2.19's answer with one worker and
/// `-Dtlc2.tool.impl.Tool.cdot=true`: exit code, error kind, (generated, distinct, queue,
/// depth) and the trace's (x, y), y null where the successor left it unassigned
struct Case {
    name: &'static str,
    /// Why the compiled backends decline, where they do
    decline: Option<Decline>,
    defs: &'static str,
    exit: i32,
    kind: &'static str,
    totals: (u64, u64, u64, u64),
    trace: &'static [(i64, Option<i64>)],
}

const CASES: [Case; 5] = [
    // A's second branch divides by zero after its first built x = 1: TLC's general error,
    // with A's x = 1 never counted
    Case {
        name: "CdotEarlyFail",
        decline: None,
        defs: r"A == (x' = 1 /\ y' = 0) \/ (x = 0 /\ x' = 1 \div y /\ y' = 0)
B == x' = 0 /\ y' = 0
Next == A \cdot B",
        exit: 255,
        kind: "composed_evaluation",
        totals: (1, 1, 0, 1),
        trace: &[(0, Some(0))],
    },
    // A's third branch raises after the first two built their successors
    Case {
        name: "CdotLateFail",
        decline: None,
        defs: r"A == (x' = 1 /\ y' = 0) \/ (x' = 2 /\ y' = 0) \/ (x' = 3 /\ y' = 1 \div y)
B == x' = 0 /\ y' = 0
Next == A \cdot B",
        exit: 255,
        kind: "composed_evaluation",
        totals: (1, 1, 0, 1),
        trace: &[(0, Some(0))],
    },
    // B leaves y unassigned: A's x = 1 counts, then B's successor counts and is rejected
    Case {
        name: "CdotPartialB",
        decline: Some(Decline::Runner("missing unassigned successor evidence")),
        defs: r"A == x' = 1 /\ y' = 0
B == x' = 0
Next == A \cdot B",
        exit: 75,
        kind: "incomplete_successor",
        totals: (3, 1, 0, 1),
        trace: &[(0, Some(0)), (0, None)],
    },
    // the second branch leaves y unassigned from x = 1, after the first found it
    Case {
        name: "PartialNext",
        decline: Some(Decline::Runner("missing unassigned successor evidence")),
        defs: r"Next == (x = 0 /\ x' = 1 /\ y' = 0) \/ (x = 1 /\ x' = 2)",
        exit: 75,
        kind: "incomplete_successor",
        totals: (3, 2, 0, 2),
        trace: &[(0, Some(0)), (1, Some(0)), (2, None)],
    },
    // a false Assert in A is TLC's Assert error, in a composition too
    Case {
        name: "CdotAssert",
        decline: None,
        defs: r#"A == (x' = 1 /\ y' = 0) \/ (x' = 2 /\ Assert(FALSE, "no") /\ y' = 0)
B == x' = 0 /\ y' = 0
Next == A \cdot B"#,
        exit: 14,
        kind: "assert",
        totals: (1, 1, 0, 1),
        trace: &[(0, Some(0))],
    },
];

/// The case's module name, spec and cfg, with a liveness PROPERTY beside it where `property`
fn spec(c: &Case, property: bool) -> (String, String, String) {
    let name = format!("{}{}", c.name, if property { "Live" } else { "" });
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n{}\nEv == <>(x > 100)\n====\n",
        c.defs
    );
    let cfg = format!(
        "INIT Init\nNEXT Next\n{}",
        if property { "PROPERTY Ev\n" } else { "" }
    );
    (name, tla, cfg)
}

/// TLC's totals, where `check --json` reports where the search stopped
fn stopped(v: &Value) -> (u64, u64, u64, u64) {
    let s = crate::support::stop_totals(v);
    let n = |k: &str| {
        s[k].as_u64()
            .unwrap_or_else(|| panic!("stopped_bfs.{k}: {v}"))
    };
    (n("generated"), n("distinct"), n("queue"), n("depth"))
}

/// The (x, y) of each state of the report's trace
fn trace(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| json!([s["vars"]["x"], s["vars"]["y"]]))
        .collect()
}

/// TLC's exit code, error, totals and trace for each case, on both CPU backends
#[test]
fn a_composition_or_an_incomplete_successor_stops_as_tlc_does() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let safety: &[&[&str]] = &[
        &[],
        &["--no-trace"],
        &["--compact", "64"],
        &["--compact", "64", "--no-trace"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
    ];
    let liveness: &[&[&str]] = &[
        &[],
        &["--no-trace"],
        &["--spill", spill, "--spill-ram", "0"],
    ];
    for b in EVERY_BACKEND {
        for c in &CASES {
            for (property, modes) in [(false, safety), (true, liveness)] {
                let (name, tla, cfg) = spec(c, property);
                let (p, f) = write_spec(dir.path(), &name, &tla, &cfg);
                for extra in modes {
                    let storage = extra.contains(&"--compact") || extra.contains(&"--spill");
                    if b == "interp" && storage {
                        continue;
                    }
                    let _ = std::fs::remove_dir_all(spill);
                    let mut args = vec![
                        "check",
                        arg(&p),
                        arg(&f),
                        "--cpu",
                        "--threads",
                        "1",
                        "--cpu-backend",
                        b,
                        "--json",
                    ];
                    args.extend(*extra);
                    let out = run(&args);
                    let v = json(&out);
                    let at = format!("{name} {b} {extra:?}: {v}");
                    if (forces_compiled(b) || storage)
                        && let Some(why) = c.decline
                    {
                        assert_declined(&at, out.status.code(), &v, why);
                        assert!(v["compiled_bfs"].is_null(), "{at}");
                        continue;
                    }
                    assert_eq!(out.status.code(), Some(c.exit), "{at}");
                    assert_eq!(v["result"], "error", "{at}");
                    assert_eq!(v["error"]["kind"], c.kind, "{at}");
                    assert_eq!(stopped(&v), c.totals, "{at}");
                    assert_eq!(v["prints"], json!([]), "{at}");
                    // the trace names the action, which a run without one leaves out
                    if !extra.contains(&"--no-trace") {
                        assert_eq!(v["error"]["action"], "Next", "{at}");
                        let want: Vec<Value> =
                            c.trace.iter().map(|&(x, y)| json!([x, y])).collect();
                        assert_eq!(trace(&v), want, "{at}");
                    } else {
                        assert!(v["trace"].is_null(), "{at}");
                    }
                }
            }
        }
    }
}

/// `TLCSet`, `TLCGet`, and `PrintT` inside `A \cdot B` execute in TLC's left-to-right order
/// across all branches of `A` before any successor of `A` is counted or `B` runs, and keep
/// persistent register state into later branches of `A` and into `B` (as confirmed against
/// `tla2tools.jar -workers 1 -Dtlc2.tool.impl.Tool.cdot=true`)
#[test]
fn a_composition_keeps_tlc_register_and_print_order() {
    struct RtCase {
        name: &'static str,
        tla: &'static str,
        cfg: &'static str,
        exit: i32,
        result: &'static str,
        totals: (u64, u64, u64, u64),
        trace_x: &'static [i64],
        prints: &'static [&'static str],
    }

    let cases = [
        // A1 sets register 0 to 1, A2 reads it and emits x = 2, B takes x = 2 to 4 (violating Inv)
        RtCase {
            name: "ComposeSetGuard",
            tla: r#"---- MODULE ComposeSetGuard ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
A1 == x' = 1 /\ TLCSet(0, 1)
A2 == TLCGet(0) = 1 /\ x' = 2
A == A1 \/ A2
B == x' = x + 2
Next == IF x = 0 THEN A \cdot B ELSE UNCHANGED x
Inv == x < 4
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            exit: 12,
            result: "violation",
            totals: (5, 3, 1, 2),
            trace_x: &[0, 4],
            prints: &[],
        },
        // A1 sets register 0 to 1, causing A2 to take the THEN branch and divide by zero in A
        RtCase {
            name: "ComposeSetError",
            tla: r#"---- MODULE ComposeSetError ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
A1 == x' = 1 /\ TLCSet(0, 1)
A2 == IF TLCGet(0) = 1 THEN (x \div x = 1 /\ x' = 2) ELSE x' = 2
A == A1 \/ A2
B == x' = x + 2
Next == IF x = 0 THEN A \cdot B ELSE UNCHANGED x
Inv == x < 5
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            exit: 255,
            result: "error",
            totals: (1, 1, 0, 1),
            trace_x: &[0],
            prints: &[],
        },
        // A1 reads register 0 (= 0) before A2 sets it to 1, and B sees register 0 = 1
        RtCase {
            name: "ComposeGetBeforeSet",
            tla: r#"---- MODULE ComposeGetBeforeSet ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
A1 == TLCGet(0) = 0 /\ x' = 1
A2 == TLCSet(0, 1) /\ x' = 2
B == x' = x + TLCGet(0) + 1
Next == IF x = 0 THEN (A1 \/ A2) \cdot B ELSE UNCHANGED x
Inv == x < 4
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            exit: 12,
            result: "violation",
            totals: (5, 3, 1, 2),
            trace_x: &[0, 4],
            prints: &[],
        },
        // A1 and A2 both print before B runs on either intermediate state
        RtCase {
            name: "ComposePrintOrder",
            tla: r#"---- MODULE ComposePrintOrder ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
A1 == PrintT("a1") /\ x' = 1
A2 == PrintT("a2") /\ x' = 2
B == PrintT(x) /\ x' = x + 10
Next == IF x = 0 THEN (A1 \/ A2) \cdot B ELSE UNCHANGED x
Inv == x < 100
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            exit: 0,
            result: "ok",
            totals: (7, 3, 0, 2),
            trace_x: &[],
            prints: &["\"a1\"", "\"a2\"", "1", "2"],
        },
        // A pruned successor after TLCSet in A must still be traced accurately on both backends
        RtCase {
            name: "ComposeSetPrunedTrace",
            tla: r#"---- MODULE ComposeSetPrunedTrace ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
A1 == x' = 1 /\ TLCSet(0, 1)
A2 == TLCGet(0) = 1 /\ x' = 2
B == x' = x + 2
Next == IF x = 0 THEN (A1 \/ A2) \cdot B ELSE UNCHANGED x
Inv == x < 4
Bound == x # 4
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Bound\n",
            exit: 12,
            result: "violation",
            totals: (5, 2, 1, 2),
            trace_x: &[0, 4],
            prints: &[],
        },
        // An error in A stops before any PrintT after it in the same branch runs
        RtCase {
            name: "ComposeErrThenPrint",
            tla: r#"---- MODULE ComposeErrThenPrint ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
A1 == x \div x = 1 /\ PrintT("NOPE") /\ x' = 1
B == x' = x + 1
Next == IF x = 0 THEN A1 \cdot B ELSE UNCHANGED x
====
"#,
            cfg: "INIT Init\nNEXT Next\n",
            exit: 255,
            result: "error",
            totals: (1, 1, 0, 1),
            trace_x: &[0],
            prints: &[],
        },
    ];

    let dir = tempfile::tempdir().expect("temp dir");
    for b in EVERY_BACKEND {
        for c in &cases {
            let (p, f) = write_spec(dir.path(), c.name, c.tla, c.cfg);
            for extra in [&[][..], &["--no-trace"]] {
                let mut args = vec![
                    "check",
                    arg(&p),
                    arg(&f),
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{} {b} {extra:?}: {v}", c.name);
                assert_eq!(out.status.code(), Some(c.exit), "{at}");
                assert_eq!(v["result"], c.result, "{at}");
                let got_totals = if c.result == "ok" {
                    (
                        v["stats"]["generated"].as_u64().expect("generated"),
                        v["stats"]["distinct"].as_u64().expect("distinct"),
                        0,
                        v["stats"]["depth"].as_u64().expect("depth"),
                    )
                } else {
                    stopped(&v)
                };
                assert_eq!(got_totals, c.totals, "{at}");
                let got_prints: Vec<&str> = v["prints"]
                    .as_array()
                    .expect("prints")
                    .iter()
                    .map(|p| p.as_str().expect("print string"))
                    .collect();
                assert_eq!(got_prints, c.prints, "{at}");
                if !extra.contains(&"--no-trace") && !c.trace_x.is_empty() {
                    let got_x: Vec<i64> = v["trace"]
                        .as_array()
                        .unwrap_or_else(|| panic!("trace: {at}"))
                        .iter()
                        .map(|s| s["vars"]["x"].as_i64().expect("x"))
                        .collect();
                    assert_eq!(got_x, c.trace_x, "{at}");
                }
            }
        }
    }
}

/// Next assigns x' and then evaluates `A \cdot B` as a test of that successor, and A prints
/// (`CdotAssignPrint`): TLC prints once and passes with 2 generated and 1 distinct. The test
/// searches A as ENABLED searches an action, and warpspec once refused A's print there as a
/// print inside ENABLED or a liveness PROPERTY (exit 1). Confirmed with TLC 2026.11.28 and
/// `-Dtlc2.tool.impl.Tool.cdot=true`
#[test]
fn a_print_in_a_composition_tested_by_next_runs_as_nexts() {
    let tla = r#"---- MODULE CdotAssignPrint ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
A == PrintT("first half") /\ x' = 0
B == x' = 0
Next == x' = 0 /\ (A \cdot B)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, f) = write_spec(dir.path(), "CdotAssignPrint", tla, cfg);
    for b in EVERY_BACKEND {
        let out = run(&[
            "check",
            arg(&p),
            arg(&f),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let v = json(&out);
        let at = format!("{b}: {v}");
        assert_eq!(crate::harness::counts(&v), (1, 2, 1), "{at}");
        assert_eq!(out.status.code(), Some(0), "{at}");
        assert_eq!(v["result"], "ok", "{at}");
        assert_eq!(v["stats"]["generated"], 2, "{at}");
        assert_eq!(v["stats"]["distinct"], 1, "{at}");
        assert_eq!(v["prints"], json!(["\"first half\""]), "{at}");
    }
}

/// `A \cdot B` after Next has assigned every variable is a test of that successor (Tool.java
/// getNextStatesAllAssigned, then eval's OPCODE_cdot): TLC collects every successor of A from
/// the current state into an empty one, running A's prints and register writes in A's order,
/// then evaluates B from each until one holds. warpspec once evaluated A and B as Booleans
/// over the step before composing them, which ran B's `TLCSet` and print an extra time and
/// dropped A's prints, so register invariants passed or failed where TLC's did not. Each case
/// is TLC 2026.11.28 with one worker and `-Dtlc2.tool.impl.Tool.cdot=true`
#[test]
fn a_composition_after_every_variable_is_assigned_runs_b_until_one_holds() {
    struct AssignedCase {
        name: &'static str,
        defs: &'static str,
        inv: &'static str,
        exit: i32,
        /// generated, distinct, queue, depth
        totals: (u64, u64, u64, u64),
        trace_x: &'static [i64],
        prints: &'static [&'static str],
    }

    let ab = r"A == (x' = 0) \/ (x' = 1)";
    let cases = [
        // A builds x = 0 then x = 1, and B holds on x = 0 so it sets register 0 once
        AssignedCase {
            name: "CdotReachesBOnce",
            defs: r"B == TLCSet(0, TLCGet(0) + 1)
Next == x' = 1 /\ (A \cdot B)",
            inv: "x = 0 \\/ TLCGet(0) = 2",
            exit: 12,
            totals: (2, 2, 0, 2),
            trace_x: &[0, 1],
            prints: &[],
        },
        AssignedCase {
            name: "CdotRegRepeat",
            defs: r"B == TLCSet(0, TLCGet(0) + 1) /\ (x = 0)
Next == x = 0 /\ x' = 1 /\ (A \cdot B)",
            inv: "x = 0 \\/ TLCGet(0) = 1",
            exit: 0,
            totals: (2, 2, 0, 2),
            trace_x: &[],
            prints: &[],
        },
        AssignedCase {
            name: "CdotRegRepeatPass",
            defs: r"B == TLCSet(0, TLCGet(0) + 1) /\ (x = 0)
Next == x = 0 /\ x' = 1 /\ (A \cdot B)",
            inv: "x = 0 \\/ TLCGet(0) = 2",
            exit: 12,
            totals: (2, 2, 0, 2),
            trace_x: &[0, 1],
            prints: &[],
        },
        AssignedCase {
            name: "CdotRegRepeatClean",
            defs: r"B == TLCSet(0, TLCGet(0) + 1)
Next == x = 0 /\ x' = 1 /\ (A \cdot B)",
            inv: "x = 0 \\/ TLCGet(0) = 2",
            exit: 12,
            totals: (2, 2, 0, 2),
            trace_x: &[0, 1],
            prints: &[],
        },
        // A builds x = 1 first, on which B already holds
        AssignedCase {
            name: "CdotRegRepeatReversed",
            defs: r"AR == (x' = 1) \/ (x' = 0)
B == TLCSet(0, TLCGet(0) + 1) /\ (x \in 0..1)
Next == x = 0 /\ x' = 1 /\ (AR \cdot B)",
            inv: "x = 0 \\/ TLCGet(0) = 2",
            exit: 12,
            totals: (2, 2, 0, 2),
            trace_x: &[0, 1],
            prints: &[],
        },
        // the register B set once enables Bad, after Step from the same state. TLC finds the
        // violation with these totals but fails to print its trace, as replaying Next reads
        // the register again; the only path to x = 2 is Bad from the initial state
        AssignedCase {
            name: "CdotRegFalseStep",
            defs: r"B == TLCSet(0, TLCGet(0) + 1) /\ (x = 0)
Step == x = 0 /\ x' = 1 /\ (A \cdot B)
Bad == x = 0 /\ x' = 2 /\ TLCGet(0) = 1
Next == Step \/ Bad",
            inv: "x # 2",
            exit: 12,
            totals: (3, 3, 1, 2),
            trace_x: &[0, 2],
            prints: &[],
        },
        // both of A's prints run as TLC collects A, then B's once, as B holds on x = 0
        AssignedCase {
            name: "CdotShortPrint",
            defs: r#"AP == (x' = 0 /\ PrintT("A first")) \/ (x' = 1 /\ PrintT("A later"))
B == PrintT("B") /\ (x = 0)
Next == x' = x /\ (AP \cdot B)"#,
            inv: "TRUE",
            exit: 0,
            totals: (2, 1, 0, 1),
            trace_x: &[],
            prints: &["\"A first\"", "\"A later\"", "\"B\""],
        },
        // A's print runs only where the guard before the composition holds, and its
        // disjunction stops at the first print, as A has assigned x by then
        AssignedCase {
            name: "CdotPrimelessA",
            defs: r#"AP == (x' = 0) /\ (PrintT("A first") \/ PrintT("A later"))
B == TRUE
Next == x = 0 /\ x' = 1 /\ (AP \cdot B)"#,
            inv: "x >= 0",
            exit: 0,
            totals: (2, 2, 0, 2),
            trace_x: &[],
            prints: &["\"A first\""],
        },
    ];

    for c in &cases {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nASSUME TLCSet(0, 0)\nInit == x = 0\n{ab}\n{}\nInv == {}\n====\n",
            c.defs, c.inv
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";
        for b in EVERY_BACKEND {
            for (mode, (code, v)) in check_modes(&tla, cfg, &[], b) {
                let at = format!("{} on {mode}: {v}", c.name);
                assert_eq!(code, Some(c.exit), "{at}");
                let totals = if c.exit == 0 {
                    assert_eq!(v["result"], "ok", "{at}");
                    (
                        v["stats"]["generated"].as_u64().expect("generated"),
                        v["stats"]["distinct"].as_u64().expect("distinct"),
                        0,
                        v["stats"]["depth"].as_u64().expect("depth"),
                    )
                } else {
                    assert_eq!(v["result"], "violation", "{at}");
                    assert_eq!(v["violation"]["property"], "Inv", "{at}");
                    stopped(&v)
                };
                assert_eq!(totals, c.totals, "{at}");
                assert_eq!(v["prints"], json!(c.prints), "{at}");
                if !c.trace_x.is_empty() {
                    let got: Vec<i64> = v["trace"]
                        .as_array()
                        .unwrap_or_else(|| panic!("a trace: {at}"))
                        .iter()
                        .map(|s| s["vars"]["x"].as_i64().expect("x"))
                        .collect();
                    assert_eq!(got, c.trace_x, "{at}");
                }
            }
        }
    }
}

/// `TLCGet("level")'` in the first action of a composition tells of the state the action is
/// building, which TLC gives the level its buffer starts with and, past the first state it
/// collected, the level after the source's. The buffer starts at the source's level where Next
/// walks the composition and at an initial state's where an ACTION_CONSTRAINT tests it
/// (TLC 2026.12.27, one worker, `-Dtlc2.tool.impl.Tool.cdot=true`)
#[test]
fn a_composition_reads_the_level_of_the_state_it_builds() {
    let body = r#"EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
A == (x' = x + 1 \/ x' = x + 2 \/ x' = x + 3)
     /\ PrintT(<<"A", x, x', TLCGet("level"), TLCGet("level")'>>)
B == x' = x /\ PrintT(<<"B", x, TLCGet("level"), TLCGet("level")'>>)
Walked == x < 3 /\ (A \cdot B)
Stepped == x < 2 /\ x' = x + 1
Test == A \cdot B
"#;
    let cases: [(&str, &str, (u64, u64, u64), &[&str]); 2] = [
        (
            "CdotWalkedLevels",
            "INIT Init\nNEXT Walked\nCHECK_DEADLOCK FALSE\n",
            (6, 19, 3),
            &[
                r#"<<"A", 0, 1, 1, 1>>"#,
                r#"<<"A", 0, 2, 1, 2>>"#,
                r#"<<"A", 0, 3, 1, 2>>"#,
                r#"<<"B", 1, 2, 2>>"#,
                r#"<<"B", 2, 2, 2>>"#,
                r#"<<"B", 3, 2, 2>>"#,
                r#"<<"A", 1, 2, 2, 2>>"#,
                r#"<<"A", 1, 3, 2, 3>>"#,
                r#"<<"A", 1, 4, 2, 3>>"#,
                r#"<<"B", 2, 3, 3>>"#,
                r#"<<"B", 3, 3, 3>>"#,
                r#"<<"B", 4, 3, 3>>"#,
                r#"<<"A", 2, 3, 2, 2>>"#,
                r#"<<"A", 2, 4, 2, 3>>"#,
                r#"<<"A", 2, 5, 2, 3>>"#,
                r#"<<"B", 3, 3, 3>>"#,
                r#"<<"B", 4, 3, 3>>"#,
                r#"<<"B", 5, 3, 3>>"#,
            ],
        ),
        (
            "CdotTestedLevels",
            "INIT Init\nNEXT Stepped\nACTION_CONSTRAINT Test\nCHECK_DEADLOCK FALSE\n",
            (3, 3, 3),
            &[
                r#"<<"A", 0, 1, 1, 1>>"#,
                r#"<<"A", 0, 2, 1, 2>>"#,
                r#"<<"A", 0, 3, 1, 2>>"#,
                r#"<<"B", 1, 2, 2>>"#,
                r#"<<"A", 1, 2, 2, 1>>"#,
                r#"<<"A", 1, 3, 2, 3>>"#,
                r#"<<"A", 1, 4, 2, 3>>"#,
                r#"<<"B", 2, 3, 3>>"#,
            ],
        ),
    ];
    for (name, cfg, counts, prints) in cases {
        let tla = format!("---- MODULE M ----\n{body}====\n");
        for b in EVERY_BACKEND {
            for (mode, (code, v)) in check_modes(&tla, cfg, &[], b) {
                let at = format!("{name} {b} on {mode}: {v}");
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(crate::harness::counts(&v), counts, "{at}");
                assert_eq!(v["prints"], json!(prints), "{at}");
            }
        }
    }
}

/// Chained action composition `A({1,2}) \cdot A({3,4}) \cdot A({5})` matches TLC
/// (`-Dtlc2.tool.impl.Tool.cdot=true -workers 1`) on exit code, deadlock verdict, counts,
/// and trace length across backends including `auto-cold`
#[test]
fn chained_cdot_matches_tlc() {
    let tla = r#"---- MODULE ChainedCdots ----
EXTENDS Naturals, TLC
ASSUME TLCSet(0, 0)
VARIABLE x
Init == x = 0
A(S) == \E n \in S : x' = x + n /\ TLCSet(0, TLCGet(0) + x')
Next == x = 0 /\ A({1, 2}) \cdot A({3, 4}) \cdot A({5})
Spec == Init /\ [][Next]_x
PostCondition == TLCSet(42, TLCGet("generated")) /\ TLCGet(0) = 63
====
"#;
    let cfg = "SPECIFICATION Spec\nPOSTCONDITION PostCondition\n";
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, f) = write_spec(dir.path(), "ChainedCdots", tla, cfg);
    for b in BACKENDS {
        let out = run(&[
            "check",
            arg(&p),
            arg(&f),
            "--cpu",
            "--tlc-ints",
            "--threads",
            "1",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let v = json(&out);
        let at = format!("ChainedCdots {b}: {v}");
        if b == "auto-cold" {
            assert_eq!(out.status.code(), Some(11), "{at}");
            assert_eq!(v["result"], "deadlock", "{at}");
            assert_eq!(v["cpu_backend"], "interp", "{at}");
            assert_eq!(stopped(&v), (9, 4, 2, 2), "{at}");
            let states = v["trace"].as_array().expect("deadlock trace");
            assert_eq!(states.len(), 2, "{at}");
        } else {
            // compiled tiers do not yet lower nested `\cdot` and must refuse rather than diverge
            assert_eq!(out.status.code(), Some(1), "{at}");
            assert_eq!(v["error"]["kind"], "generation", "{at}");
        }
    }
}

/// A first action that takes one path for each member of a set only the state tells, and a right
/// action that quantifies over one or applies a function there, give TLC 2026.12.01's answers
/// with `-Dtlc2.tool.impl.Tool.cdot=true`
#[test]
fn a_composition_loops_over_sets_of_the_state() {
    struct Loop {
        defs: &'static str,
        next: &'static str,
        /// (generated, distinct, queue, depth), none where the first action raises
        totals: Option<(u64, u64, u64, u64)>,
        prints: Vec<String>,
    }
    let quiet = |defs, next, totals| Loop {
        defs,
        next,
        totals: Some(totals),
        prints: vec![],
    };
    let members = |x: u64, last: u64, level: u64| {
        (0..=last).map(move |n| format!("<<\"b\", {x}, {n}, {level}>>"))
    };
    let cases = [
        quiet(
            "",
            r"(\E m \in s : x < 3 /\ x' = x + m /\ s' = s \ {m}) \cdot (x' = x /\ s' = s \cup {1})",
            (15, 7, 0, 4),
        ),
        quiet(
            "",
            r"x < 3 /\ ((x' = x + 1 /\ s' = s) \cdot (\A m \in s : m < 9 /\ x' = x /\ s' = s))",
            (7, 4, 0, 4),
        ),
        quiet(
            r"F == [i \in 0..5 |-> i < 4]",
            r"x < 3 /\ ((x' = x + 1 /\ s' = s) \cdot (F[x] /\ x' = x /\ s' = s))",
            (7, 4, 0, 4),
        ),
        // the second member divides by zero once the first built its state
        Loop {
            defs: "",
            next: r"(\E m \in s : x' = x + 4 \div (2 - m) /\ s' = s) \cdot (x' = x /\ s' = s)",
            totals: None,
            prints: vec![],
        },
        Loop {
            defs: "",
            next: r#"x < 3 /\ ((\E m \in s : PrintT(<<"a", m>>) /\ x' = x + m /\ s' = s)
                       \cdot (PrintT(<<"b", x>>) /\ x' = x /\ s' = s))"#,
            totals: Some((13, 5, 0, 3)),
            prints: (0..3)
                .flat_map(|x| {
                    let a = [1, 2].map(|m| format!("<<\"a\", {m}>>"));
                    a.into_iter()
                        .chain([1, 2].map(|m| format!("<<\"b\", {}>>", x + m)))
                })
                .collect(),
        },
        Loop {
            defs: "",
            next: r#"x < 3 /\ ((\E m \in s : x' = x + m /\ s' = s \cup {x})
                       \cdot (\E n \in s : PrintT(<<"b", x, n, TLCGet("level")>>)
                                            /\ n > 1 /\ x' = x /\ s' = s))"#,
            totals: Some((17, 5, 0, 3)),
            prints: [
                (1, 2),
                (2, 2),
                (1, 3),
                (2, 3),
                (3, 3),
                (2, 3),
                (3, 3),
                (4, 3),
            ]
            .into_iter()
            .flat_map(|(x, level)| members(x, 2, level))
            .collect(),
        },
    ];
    for case in cases {
        let (defs, next) = (case.defs, case.next);
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLES x, s\n{defs}\n\
             Init == x = 0 /\\ s = {{1, 2}}\nNext == {next}\n====\n"
        );
        for backend in EVERY_BACKEND {
            let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
            for (mode, (code, v)) in check_modes(&tla, cfg, &[], backend) {
                let at = format!("{next} {mode}: {v}");
                let exit = if case.totals.is_some() { 0 } else { 255 };
                assert_eq!(code, Some(exit), "{at}");
                match case.totals {
                    Some(totals) => {
                        let count = |k: &str| v["stats"][k].as_u64().expect("the search's totals");
                        let counted = ["generated", "distinct", "queue", "depth"].map(count);
                        assert_eq!(counted, <[u64; 4]>::from(totals), "{at}");
                    }
                    None => assert_eq!(stopped(&v), (1, 1, 0, 1), "{at}"),
                }
                assert_eq!(v["prints"], json!(case.prints), "{at}");
            }
        }
    }
}
