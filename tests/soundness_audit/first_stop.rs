//! The search that writes `_POSSIBLE`'s witness log met every failure of a level and then
//! reported the one it ranked first, a deadlock or the invariant earliest in the cfg, while
//! its witnesses and totals stopped at the first failure one-worker TLC meets; the verdict,
//! its trace and the witnesses now all come from that first failure. An action property's
//! failure is placed among the invariants' by its successor, the totals count the successors
//! a CONSTRAINT prunes up to the stop rather than falling back to the level's start, and a
//! stop whose place TLC alone knows is refused. An error Next raises on a successor counts in
//! that order too, ahead of a later deadlock, and one in the stop's own action after the
//! failing successor is the error TLC raises rebuilding the trace's last step: it keeps the
//! verdict, prints the states before that step and checks no postcondition. Copies a
//! CONSTRAINT prunes between two traced successors split them, so each witness is counted
//! where TLC counts it

use serde_json::{Value, json};

use crate::evaluation_order::{Answer, assert_answer, forces_compiled};
use crate::gen_error_class::transcript;
use crate::harness::{AUTO_COLD, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// TLC (2026.11.28): x = 0 expands first, so Inv fails at x = 2 before the deadlock at x = 1,
/// exit 12, `[Seen |-> 1, Never |-> 0]`
const INV_BEFORE_DEADLOCK: &str = "---- MODULE InvBeforeDeadlock ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x \\in {0, 1}
Next == x = 0 /\\ x' = 2
Inv == x # 2
Seen == x = 2
Never == x = 3
====
";

/// TLC (2026.11.28): x = 1 comes first among x = 0's successors, so B fails before A, exit
/// 12, `[Seen |-> 1, Late |-> 0]`
const INV_ORDER: &str = "---- MODULE InvOrder ----
EXTENDS Naturals, _Possible
VARIABLE x
Init == x = 0
Next == (x' = 1) \\/ (x' = 2)
A == x # 2
B == x # 1
Seen == x = 1
Late == x = 2
====
";

/// TLC (2026.11.28): x = 1 breaks the action property A before x = 2 breaks I, exit 13,
/// `[Seen |-> 1, Late |-> 0]`, 2 / 2 / 0 at depth 2
const ACTION_FIRST: &str = "---- MODULE ActionFirst ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN (x' = 1) \\/ (x' = 2) ELSE UNCHANGED x
A == [][x' # 1]_x
I == x # 2
Seen == x = 1
Late == x = 2
====
";

/// TLC (2026.11.28): Keep prunes x = 1, which counts as generated before x = 2 breaks I,
/// exit 12, 3 / 2 / 0 at depth 2
const PRUNED_BEFORE_STOP: &str = "---- MODULE PrunedBeforeStop ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x' = 1) \\/ (x' = 2)
Keep == x # 1
I == x # 2
P == x = 2
====
";

/// TLC (2026.11.28): both initial states break an invariant and TLC reports B at x = 0,
/// exit 12; which state it checks first is not something warpspec knows
const INIT_FIRST: &str = "---- MODULE InitFirst ----
EXTENDS Naturals
VARIABLE x
Init == x \\in {0, 1}
Next == UNCHANGED x
A == x # 1
B == x # 0
Never == x = 2
====
";

/// TLC (2026.11.28): x = 0 and x = 1 both break Inv while x = 2 raises an Assert in P; TLC
/// evaluates P on x = 0, stops on Inv (exit 12) and never reaches x = 2. Because warpspec
/// does not know TLC's initial-state enumeration order when >1 initial state fails, it must
/// refuse cleanly (exit 1) and never report P's unreached error on x = 2 (exit 75)
const UNKNOWN_INIT_STOP: &str = "---- MODULE UnknownInitStop ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in {0, 1, 2}
Next == UNCHANGED x
Inv == x = 2
P == IF x = 2 THEN Assert(FALSE, \"later witness fault\") ELSE x = 2
====
";

/// TLC (2026.11.28): only x = 1 breaks Inv and P never holds or fails, so exit 12 with
/// `[P |-> 0]` regardless of initial-state order
const ORDER_INIT_STOP: &str = "---- MODULE OrderInitStop ----
EXTENDS Naturals, TLC, _Possible
VARIABLE x
Init == x \\in 0..3
Next == UNCHANGED x
Inv == x # 1
P == x = 9
====
";

/// TLC (2026.12.04): x = 1 breaks I before Next's Assert fails on x = 2, exit 12 with
/// 2 / 2 / 0 at depth 2; rebuilding the step to x = 1 raises the Assert, so TLC prints only
/// x = 0 and then the error
const NEXT_AFTER_INVARIANT: &str = "---- MODULE NextAfterInvariant ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' \\in {1, 2} /\\ IF x' = 1 THEN TRUE ELSE Assert(FALSE, \"late\")
I == x # 1
Seen == x = 1
Late == x = 2
====
";

/// TLC (2026.11.28): Big's x = 2 breaks Small before Div divides by zero, exit 12 with the
/// whole trace, since TLC rebuilds the step from Big alone, `[Seen |-> 1, Never |-> 0]`,
/// 2 / 2 / 0 at depth 2
const LATER_ACTION: &str = "---- MODULE LaterAction ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Big == x' = 2
Div == x' = 1 \\div x
Next == Big \\/ Div
Small == x < 2
Seen == x = 2
Never == x = 3
====
";

/// TLC (2026.12.04): x = 0's successor x = 1 \div 0 fails before x = 1 deadlocks, exit 255
/// with the trace x = 0 and 2 / 2 / 1 at depth 1
const HEAD_FAULT: &str = "---- MODULE WitnessHeadFault ----
EXTENDS Naturals
VARIABLE x
Init == x \\in {0, 1}
Next == x = 0 /\\ x' = 1 \\div x
P == x = 0
====
";

/// TLC (2026.12.04): x = 1 breaks I, then rebuilding that step meets the Assert on x = 2:
/// exit 12, x = 0 and the error printed, 2 / 2 / 0 at depth 2, and no `_Counts` printed
const FAULT_ORDER: &str = "---- MODULE WitnessFaultOrder ----
EXTENDS Naturals, TLC, TLCExt, _Possible
VARIABLE x
Init == x = 0
Next == x' \\in {1, 2} /\\ (x' = 1 \\/ Assert(FALSE, \"Next fault\"))
I == x # 1
P == x >= 0
Post == PrintT(_Counts)
====
";

/// TLC (2026.12.05): on x = 1, P raises Assert("first witness fault") BEFORE TLC checks I or
/// rebuilds the step (where the late Next fault lives): exit 14, 2 / 1 / 0, with P's error and
/// the state before the step, never I and the rebuild's error
const WITNESS_BEFORE_REBUILD: &str = "---- MODULE WitnessBeforeRebuild ----
EXTENDS Naturals, TLC, _Possible
VARIABLE x
Init == x = 0
Next == x' \\in {1, 2} /\\ (x' = 1 \\/ Assert(FALSE, \"late Next fault\"))
I == x # 1
P == x = 0 \\/ Assert(FALSE, \"first witness fault\")
Post == PrintT(_Counts)
====
";

/// TLC (2026.12.05): P raises an Assert on the initial state x = 0 BEFORE the search ever
/// reaches x = 1 (which violates I and fails rebuilding the step): exit 75, 1 / 0 / 0 at
/// depth 1
const WITNESS_INIT_BEFORE_REBUILD: &str = "---- MODULE WitnessInitBeforeRebuild ----
EXTENDS Naturals, TLC, _Possible
VARIABLE x
Init == x = 0
Next == x' \\in {1, 2} /\\ (x' = 1 \\/ Assert(FALSE, \"late Next fault\"))
I == x # 1
P == Assert(FALSE, \"init witness fault\")
Post == PrintT(_Counts)
====
";

/// TLC (2026.12.04): exit 12 at x = 0 from n = 3, 4 / 3 / 2 at depth 2, `[Seen |-> 1]`; the
/// successors Keep prunes sit between those the witness search traces, so pairing them by
/// position alone counts a witness where TLC does not
const CURSOR_GAP: &str = "---- MODULE WitnessCursorGap ----
EXTENDS Naturals, TLC, TLCExt, _Possible
VARIABLE x, n
Init == x = 2 /\\ n \\in {3, 4}
Next == \\E i \\in 1..n: x' = i % 2 /\\ UNCHANGED n
Keep == x # 0
I == x # 0
Seen == x = 1
Post == PrintT(_Counts)
====
";

/// Asserts the run `at` stopped before any search, because no compiled search counts a
/// `_POSSIBLE` predicate's witnesses, with no part of an answer
fn assert_counter_declined(at: &str, code: Option<i32>, v: &Value) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["kind"], "generation", "{at}: {v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
    assert_eq!(v["prints"], json!([]), "{at}: {v}");
    for answer in [
        "stats",
        "stopped_bfs",
        "compiled_bfs",
        "violation",
        "trace",
        "postcondition",
    ] {
        assert!(v[answer].is_null(), "{answer} at {at}: {v}");
    }
}

/// The exit code and report of checking `tla` with `cfg` on `backend`, one thread
fn check(
    dir: &std::path::Path,
    name: &str,
    tla: &str,
    cfg: &str,
    backend: &str,
) -> (Option<i32>, Value) {
    check_with(dir, name, tla, cfg, backend, &[])
}

/// As [`check`], with the further options `more`
fn check_with(
    dir: &std::path::Path,
    name: &str,
    tla: &str,
    cfg: &str,
    backend: &str,
    more: &[&str],
) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    args.extend_from_slice(more);
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// The search's totals where it stopped, as TLC prints them
fn stopped(v: &Value) -> Value {
    let s = if v["stopped_bfs"].is_null() {
        &v["runner"]["stopped_bfs"]
    } else {
        &v["stopped_bfs"]
    };
    json!([s["generated"], s["distinct"], s["queue"], s["depth"]])
}

/// The trace's states, as the values of `x`
fn xs(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .map(|t| t.iter().map(|s| s["vars"]["x"].clone()).collect())
        .unwrap_or_default()
}

#[test]
fn a_witness_search_reports_the_failure_tlc_meets_first() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n_POSSIBLE Seen Never\n";
        let (code, v) = check(dir.path(), "InvBeforeDeadlock", INV_BEFORE_DEADLOCK, cfg, b);
        if forces_compiled(b) {
            assert_counter_declined(b, code, &v);
        } else {
            let trace = [json!({"x": "0"}), json!({"x": "2"})];
            let want =
                Answer::violated("Inv", (3, 3, 2), &trace).printing(&["[Seen |-> 1, Never |-> 0]"]);
            assert_answer(b, code, &v, &want);
            assert_eq!(
                v["postcondition"]["printed"],
                json!(["[Seen |-> 1, Never |-> 0]"]),
                "{b}: {v}"
            );
        }

        let cfg = "INIT Init\nNEXT Next\nINVARIANTS A B\n_POSSIBLE Seen Late\n";
        let (code, v) = check(dir.path(), "InvOrder", INV_ORDER, cfg, b);
        if forces_compiled(b) {
            assert_counter_declined(b, code, &v);
            continue;
        }
        let trace = [json!({"x": "0"}), json!({"x": "1"})];
        let want = Answer::violated("B", (2, 2, 2), &trace).printing(&["[Seen |-> 1, Late |-> 0]"]);
        assert_answer(b, code, &v, &want);
        assert_eq!(
            v["postcondition"]["printed"],
            json!(["[Seen |-> 1, Late |-> 0]"]),
            "{b}: {v}"
        );
    }
}

#[test]
fn a_witness_search_stops_where_tlc_does_with_its_totals() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill).to_string();
    for b in BACKENDS {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT I\nPROPERTY A\n_POSSIBLE Seen Late\n";
        let (code, v) = check(dir.path(), "ActionFirst", ACTION_FIRST, cfg, b);
        if forces_compiled(b) {
            assert_counter_declined(b, code, &v);
        } else {
            assert_eq!(code, Some(13), "{b}: {v}");
            assert_eq!(
                v["violation"],
                json!({"kind": "action", "property": "A"}),
                "{b}: {v}"
            );
            assert_eq!(xs(&v), [json!(0), json!(1)], "{b}: {v}");
            assert_eq!(stopped(&v), json!([2, 2, 0, 2]), "{b}: {v}");
            assert_eq!(
                v["postcondition"]["printed"],
                json!(["[Seen |-> 1, Late |-> 0]"]),
                "{b}: {v}"
            );
        }

        let pruning = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT I\n_POSSIBLE P\n";
        let (code, v) = check(
            dir.path(),
            "PrunedBeforeStop",
            PRUNED_BEFORE_STOP,
            pruning,
            b,
        );
        if forces_compiled(b) {
            assert_counter_declined(b, code, &v);
        } else {
            assert_eq!(code, Some(12), "{b}: {v}");
            assert_eq!(v["violation"]["property"], "I", "{b}: {v}");
            assert_eq!(xs(&v), [json!(0), json!(2)], "{b}: {v}");
            assert_eq!(stopped(&v), json!([3, 2, 0, 2]), "{b}: {v}");
        }

        let cfg = "INIT Init\nNEXT Next\nINVARIANT Small\n_POSSIBLE Seen Never\n";
        let (code, v) = check(dir.path(), "LaterAction", LATER_ACTION, cfg, b);
        if forces_compiled(b) {
            assert_counter_declined(b, code, &v);
        } else {
            assert_eq!(code, Some(12), "{b}: {v}");
            assert_eq!(v["violation"]["property"], "Small", "{b}: {v}");
            assert_eq!(xs(&v), [json!(0), json!(2)], "{b}: {v}");
            assert_eq!(stopped(&v), json!([2, 2, 0, 2]), "{b}: {v}");
            assert_eq!(
                v["postcondition"]["printed"],
                json!(["[Seen |-> 1, Never |-> 0]"]),
                "{b}: {v}"
            );
        }

        // a compiled search counts no witness under any store
        let _ = std::fs::remove_dir_all(&spill);
        let modes: [&[&str]; 2] = [
            &["--compact", "16", "--skip-liveness"],
            &[
                "--compact",
                "16",
                "--slots",
                "64",
                "--spill",
                &spill,
                "--spill-ram",
                "0",
                "--skip-liveness",
            ],
        ];
        for mode in modes {
            let (code, v) = check_with(
                dir.path(),
                "PrunedBeforeStop",
                PRUNED_BEFORE_STOP,
                pruning,
                b,
                mode,
            );
            if forces_compiled(b) {
                assert_counter_declined(&format!("{b} {mode:?}"), code, &v);
                continue;
            }
            assert_eq!(code, Some(12), "{b} {mode:?}: {v}");
            assert_eq!(v["violation"]["property"], "I", "{b} {mode:?}: {v}");
            assert_eq!(xs(&v), [json!(0), json!(2)], "{b} {mode:?}: {v}");
            assert_eq!(stopped(&v), json!([3, 2, 0, 2]), "{b} {mode:?}: {v}");
        }
    }
}

#[test]
fn a_stop_only_tlc_can_place_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (zero, one) = ([json!({"x": "0"})], [json!({"x": "1"})]);
    for b in BACKENDS {
        let cfg = "INIT Init\nNEXT Next\nINVARIANTS A B\n_POSSIBLE Never\n";
        let (code, v) = check(dir.path(), "InitFirst", INIT_FIRST, cfg, b);
        if b == AUTO_COLD {
            // tier 0 enumerates initial states in TLC's order (`x = 0` first), matching TLC's
            // exit 12 on invariant B with `[Never |-> 0]`
            let want = Answer::violated_initially("B", &zero).printing(&["[Never |-> 0]"]);
            assert_answer(b, code, &v, &want);
            assert_eq!(
                v["postcondition"]["printed"],
                json!(["[Never |-> 0]"]),
                "{b}: {v}"
            );
        } else {
            assert_counter_declined(b, code, &v);
        }

        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n_POSSIBLE P\n";
        let (code, v) = check(dir.path(), "UnknownInitStop", UNKNOWN_INIT_STOP, cfg, b);
        if b == AUTO_COLD {
            // tier 0 evaluates P on `x = 0`, stops on Inv (exit 12) and never reaches `x = 2`
            let want = Answer::violated_initially("Inv", &zero).printing(&["[P |-> 0]"]);
            assert_answer(&format!("{b} UnknownInitStop"), code, &v, &want);
            assert_eq!(
                v["postcondition"]["printed"],
                json!(["[P |-> 0]"]),
                "{b} UnknownInitStop: {v}"
            );
        } else {
            assert_counter_declined(&format!("{b} UnknownInitStop"), code, &v);
        }

        let (code, v) = check(dir.path(), "OrderInitStop", ORDER_INIT_STOP, cfg, b);
        if forces_compiled(b) {
            assert_counter_declined(&format!("{b} OrderInitStop"), code, &v);
            continue;
        }
        let want = Answer::violated_initially("Inv", &one).printing(&["[P |-> 0]"]);
        assert_answer(&format!("{b} OrderInitStop"), code, &v, &want);
        assert_eq!(
            v["postcondition"]["printed"],
            json!(["[P |-> 0]"]),
            "{b} OrderInitStop: {v}"
        );
    }
}

#[test]
fn an_error_in_next_counts_where_tlc_meets_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    for b in BACKENDS {
        // TLC 2.19 exits 255 for this division by zero, which the Integers module raises
        let cfg = "INIT Init\nNEXT Next\n_POSSIBLE P\n";
        let (code, v) = check(d, "WitnessHeadFault", HEAD_FAULT, cfg, b);
        if forces_compiled(b) {
            assert_counter_declined(b, code, &v);
        } else {
            let trace = [json!({"x": "0"})];
            let want = Answer::error(255, "next_evaluation", (2, 2, 1), &trace);
            assert_answer(b, code, &v, &want);
            assert_eq!(stopped(&v), json!([2, 2, 1, 1]), "{b}: {v}");
        }

        let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT I\n_POSSIBLE Seen\nPOSTCONDITION Post\n";
        let (code, v) = check(d, "WitnessCursorGap", CURSOR_GAP, cfg, b);
        if forces_compiled(b) {
            assert_counter_declined(b, code, &v);
            continue;
        }
        let trace = [json!({"x": "2", "n": "3"}), json!({"x": "0", "n": "3"})];
        let want = Answer::violated("I", (3, 4, 2), &trace).printing(&["[Seen |-> 1]"]);
        assert_answer(b, code, &v, &want);
        assert_eq!(crate::harness::closing(&v)["queue"], 2, "{b}: {v}");
        assert_eq!(
            v["postcondition"]["printed"],
            json!(["[Seen |-> 1]"]),
            "{b}: {v}"
        );
    }
}

#[test]
fn same_action_fault_stops_before_printing_the_last_step() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    for (name, tla, cfg) in [
        (
            "WitnessFaultOrder",
            FAULT_ORDER,
            "INIT Init\nNEXT Next\nINVARIANT I\n_POSSIBLE P\nPOSTCONDITION Post\n",
        ),
        (
            "NextAfterInvariant",
            NEXT_AFTER_INVARIANT,
            "INIT Init\nNEXT Next\nINVARIANT I\n_POSSIBLE Seen Late\n",
        ),
    ] {
        for b in BACKENDS {
            let (code, v) = check(d, name, tla, cfg, b);
            if forces_compiled(b) {
                assert_counter_declined(&format!("{b} {name}"), code, &v);
            } else {
                assert_eq!(code, Some(12), "{b} {name}: {v}");
                assert_eq!(v["violation"]["property"], "I", "{b} {name}: {v}");
                assert_eq!(stopped(&v), json!([2, 2, 0, 2]), "{b} {name}: {v}");
                assert_eq!(v["trace_rebuild"], "assert", "{b} {name}: {v}");
                assert_eq!(v["postcondition"], Value::Null, "{b} {name}: {v}");
            }

            let dump = d.join(format!("{name}.{b}.trace.json"));
            let _ = std::fs::remove_file(&dump);
            let answer = transcript(d, b, &["-dumpTrace", "json", arg(&dump), name]);
            assert!(
                !dump.exists(),
                "{b} {name}: dump written after a failed rebuild"
            );
            let Some((code, text)) = answer else {
                continue;
            };
            assert_eq!(code, Some(12), "{b} {name}: {text}");
            assert!(
                text.contains("State 1:") && text.contains("x = 0"),
                "{text}"
            );
            assert!(
                !text.contains("State 2:")
                    && !text.contains("[P |->")
                    && !text.contains("[Seen |->"),
                "{b} {name}: {text}"
            );
        }
    }
}

#[test]
fn a_rebuild_error_does_not_hide_an_earlier_possible_failure() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT I\n_POSSIBLE P\nPOSTCONDITION Post\n";
    for b in BACKENDS {
        let (code, v) = check(d, "WitnessBeforeRebuild", WITNESS_BEFORE_REBUILD, cfg, b);
        if b == AUTO_COLD {
            assert_eq!(v["trace_rebuild"], "assert", "{b}: {v}");
            // tier 0 evaluates P on `x = 1` before checking I, matching TLC's exit 14 and 2/1/0
            assert_eq!(code, Some(14), "{b} WitnessBeforeRebuild: {v}");
            assert_eq!(v["result"], "error", "{b} WitnessBeforeRebuild: {v}");
            assert_eq!(
                v["error"]["kind"], "assert",
                "{b} WitnessBeforeRebuild: {v}"
            );
            assert_eq!(v["violation"], Value::Null, "{b} WitnessBeforeRebuild: {v}");
            assert!(
                v.to_string().contains("first witness fault"),
                "{b} WitnessBeforeRebuild: {v}"
            );
            assert_eq!(
                stopped(&v),
                json!([2, 1, 0, 1]),
                "{b} WitnessBeforeRebuild: {v}"
            );
        } else {
            assert_counter_declined(&format!("{b} WitnessBeforeRebuild"), code, &v);
        }

        let dump = d.join(format!("WitnessBeforeRebuild.{b}.trace.json"));
        let _ = std::fs::remove_file(&dump);
        let answer = transcript(
            d,
            b,
            &["-dumpTrace", "json", arg(&dump), "WitnessBeforeRebuild"],
        );
        assert!(!dump.exists(), "{b} WitnessBeforeRebuild: dump written");
        if let Some((code, text)) = answer {
            assert!(
                !text.contains("Invariant I is violated.") && !text.contains("[P |->"),
                "{b} WitnessBeforeRebuild tlc: {text}"
            );
            assert_eq!(code, Some(14), "{b} WitnessBeforeRebuild tlc: {text}");
            let (first, rebuilt) = text
                .split_once("Error: TLC threw an unexpected exception.")
                .unwrap_or_else(|| panic!("{b} WitnessBeforeRebuild tlc: {text}"));
            assert!(
                first.contains("first witness fault")
                    && first.contains("State 1:")
                    && !first.contains("State 2:")
                    && !first.contains("late Next fault")
                    && rebuilt.contains("tlc2.tool.EvalException")
                    && rebuilt.contains("late Next fault")
                    && rebuilt.contains(
                        "2 states generated, 1 distinct states found, 0 states left on queue."
                    ),
                "{b} WitnessBeforeRebuild tlc: {text}"
            );
        }

        let (code, v) = check(
            d,
            "WitnessInitBeforeRebuild",
            WITNESS_INIT_BEFORE_REBUILD,
            cfg,
            b,
        );
        if forces_compiled(b) {
            assert_eq!(code, Some(1), "{b} WitnessInitBeforeRebuild: {v}");
            assert_eq!(
                v["error"]["reason"], "unsupported",
                "{b} WitnessInitBeforeRebuild: {v}"
            );
        } else {
            assert_eq!(code, Some(75), "{b} WitnessInitBeforeRebuild: {v}");
            assert_eq!(
                v["error"]["kind"], "init_evaluation",
                "{b} WitnessInitBeforeRebuild: {v}"
            );
            assert_eq!(
                stopped(&v),
                json!([1, 0, 0, 1]),
                "{b} WitnessInitBeforeRebuild: {v}"
            );
            assert_eq!(
                v["violation"],
                Value::Null,
                "{b} WitnessInitBeforeRebuild: {v}"
            );
            assert_eq!(v["trace"], Value::Null, "{b} WitnessInitBeforeRebuild: {v}");
        }

        let Some((code, text)) = transcript(d, b, &["WitnessInitBeforeRebuild"]) else {
            continue;
        };
        assert_eq!(code, Some(75), "{b} WitnessInitBeforeRebuild tlc: {text}");
        assert!(
            !text.contains("Invariant I is violated.")
                && !text.contains("rebuilding the trace's last step")
                && !text.contains("2 states generated")
                && !text.contains("[P |->"),
            "{b} WitnessInitBeforeRebuild tlc: {text}"
        );
    }
}

/// A constraint raises on x = 1, then rebuilding that step meets the Assert on x = 2. TLC
/// (2026.12.07) reports the constraint's error, prints the states before the step and exits by
/// the class of the rebuild's error, here the same: exit 14, 2 generated, 1 distinct. Where the
/// classes differ, WarpSpec refuses rather than give the wrong exit
#[test]
fn a_constraint_error_whose_step_cannot_be_rebuilt_shows_the_states_before_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, cfg) in [
        ("RebuildAfterConstraint", "CONSTRAINT C"),
        ("RebuildAfterAction", "ACTION_CONSTRAINT A"),
    ] {
        for (first, answers) in [
            ("Assert(FALSE, \"first fault\")", true),
            ("1 \\div 0 = 1", false),
        ] {
            let tla = format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
                 Next == x' \\in {{1, 2}} /\\ (x' = 1 \\/ Assert(FALSE, \"late fault\"))\n\
                 C == x = 0 \\/ {first}\nA == x' # 1 \\/ {first}\n====\n"
            );
            let cfg = format!("INIT Init\nNEXT Next\n{cfg}\nCHECK_DEADLOCK FALSE\n");
            for b in BACKENDS.into_iter().chain(["interp"]) {
                let at = format!("{b} {name} {first}");
                let (code, v) = check(dir.path(), name, &tla, &cfg, b);
                if answers {
                    assert_eq!(code, Some(14), "{at}: {v}");
                    assert_eq!(v["result"], "error", "{at}: {v}");
                    let message = v["error"]["message"].as_str().unwrap_or_default();
                    assert!(message.contains("first fault"), "{at}: {v}");
                    assert_eq!(xs(&v), [json!(0)], "{at}: {v}");
                } else {
                    assert_eq!(code, Some(1), "{at}: {v}");
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                    assert!(v["trace"].is_null() && v["stats"].is_null(), "{at}: {v}");
                }
            }
        }
    }
}

/// No step ever takes P, so no search counts it. TLC (2026.12.07) prints `<<>>` for the counts
/// and exits 10 after a search that passes, and 255 for a Next that divides by zero first
#[test]
fn a_possible_predicate_the_search_never_evaluates_is_unwitnessed() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\n_POSSIBLE P\nCHECK_DEADLOCK FALSE\n";
    for (name, next, exit) in [
        ("NoStep", "FALSE /\\ x' = 1", 10),
        ("NextRaises", "x' = 1 \\div 0", 255),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == {next}\nP == x' = 0\n====\n"
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(dir.path(), name, &tla, cfg, b);
            assert_eq!(code, Some(exit), "{b} {name}: {v}");
            if exit == 10 {
                assert_eq!(v["postcondition"]["printed"], json!(["<<>>"]), "{b}: {v}");
                assert_eq!(
                    v["postcondition"]["checked"][0]["outcome"], "false",
                    "{b}: {v}"
                );
            } else {
                assert_eq!(xs(&v), [json!(0)], "{b} {name}: {v}");
                assert!(v["postcondition"].is_null(), "{b} {name}: {v}");
            }
        }
    }
}

/// A later CONSTRAINT or ACTION_CONSTRAINT fault does not run during TLC's trace rebuild, so
/// the counterexample trace stays whole and POSTCONDITION runs; a subsequent Next-stage fault
/// in the same action after a CONSTRAINT fault still triggers trace rebuild failure
#[test]
fn a_later_constraint_fault_does_not_truncate_the_trace_rebuild() {
    let declined = |code, v: &Value| {
        crate::startup_checks::assert_unsupported(
            code,
            v,
            "unsupported effect: an argument with effects, which TLC evaluates at each use",
            &[],
        );
    };
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let spec = |name: &str| {
        format!(
            "\
---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' \\in {{1, 2, 3}}
NextWithThird == x' \\in {{1, 2, 3}} /\\ (x' = 3 => Assert(FALSE, \"THIRD-NEXT\"))
Inv == x # 1
C == IF x \\in {{2, 3}} THEN Assert(FALSE, \"LATER-STATE-CONSTRAINT\") ELSE TRUE
A == IF x' \\in {{2, 3}} THEN Assert(FALSE, \"LATER-ACTION-CONSTRAINT\") ELSE TRUE
P == x' > 0
Post == PrintT(<<\"REBUILD-POST\", TLCGet(\"level\")>>)
====
"
        )
    };
    let clean_cfgs = [
        (
            "RebuildPruneState",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT C\n_POSSIBLE P\nPOSTCONDITION Post\n",
        ),
        (
            "RebuildPruneAction",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nACTION_CONSTRAINT A\n_POSSIBLE P\nPOSTCONDITION Post\n",
        ),
    ];
    for (name, cfg) in clean_cfgs {
        let src = spec(name);
        for b in BACKENDS {
            let (code, v) = check(d, name, &src, cfg, b);
            if forces_compiled(b) {
                declined(code, &v);
            } else {
                assert_eq!(code, Some(12), "{b} {name}: {v}");
                assert_eq!(v["result"], "violation", "{b} {name}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{b} {name}: {v}");
                assert_eq!(xs(&v), [json!(0), json!(1)], "{b} {name}: {v}");
                assert_eq!(
                    v["postcondition"]["printed"],
                    json!(["<<\"REBUILD-POST\", 0>>"]),
                    "{b} {name}: {v}"
                );
            }
            let Some((code, text)) = transcript(d, b, &[name]) else {
                continue;
            };
            assert_eq!(code, Some(12), "{b} {name} tlc: {text}");
            assert!(
                text.contains("State 2: <Next>\nx = 1")
                    && text.contains("<<\"REBUILD-POST\", 0>>")
                    && text.contains(
                        "2 states generated, 2 distinct states found, 0 states left on queue."
                    )
                    && !text.contains("unexpected exception"),
                "{b} {name} tlc: {text}"
            );
        }
    }
    // x = 2 fails CONSTRAINT, then x = 3 fails in Next of the same action: TLC hits x = 3's
    // Next Assert during trace rebuild, truncating to x = 0 and skipping POSTCONDITION. The
    // three slots share one TLC action
    let mixed_cfg = "INIT Init\nNEXT NextWithThird\nINVARIANT Inv\nCONSTRAINT C\n_POSSIBLE P\nPOSTCONDITION Post\n";
    let mixed_src = spec("RebuildPruneThenNext");
    for b in BACKENDS {
        let (code, v) = check(d, "RebuildPruneThenNext", &mixed_src, mixed_cfg, b);
        if forces_compiled(b) {
            declined(code, &v);
        } else {
            assert_eq!(code, Some(12), "{b} RebuildPruneThenNext: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
            assert_eq!(stopped(&v), json!([2, 2, 0, 2]), "{b}: {v}");
            assert_eq!(
                v["trace_rebuild"], "assert",
                "{b} RebuildPruneThenNext: {v}"
            );
            assert_eq!(
                v["postcondition"],
                Value::Null,
                "{b} RebuildPruneThenNext: {v}"
            );
        }
        let Some((code, text)) = transcript(d, b, &["RebuildPruneThenNext"]) else {
            continue;
        };
        assert_eq!(code, Some(12), "{b} RebuildPruneThenNext tlc: {text}");
        assert!(
            text.contains("State 1:") && text.contains("x = 0"),
            "{text}"
        );
        assert!(
            !text.contains("State 2") && !text.contains("REBUILD-POST"),
            "{b} RebuildPruneThenNext tlc: {text}"
        );
    }
}

/// `--tlc-ints` replays a CONSTRAINT overflow on the generated successor and an
/// ACTION_CONSTRAINT overflow on `(source, successor)` in exact, compact, spill, labeled and
/// simulate modes, never evaluating an unreached expression in Next from the successor
#[test]
fn constraint_int_overflow_explains_the_constraint_across_modes() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let spec = |name: &str| {
        format!(
            "\
---- MODULE {name} ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (IF x = 0 THEN 1 ELSE (2147483647 * (x + 1)))
SafeNext == x' = 1 - x
C == x = 0 \\/ 2147483647 + x > 0
A == x' = 0 \\/ 2147483647 + x' > 0
P == x' = 0
====
"
        )
    };
    let cases = [
        ("StateOnly", "INIT Init\nNEXT Next\nCONSTRAINT C\n", false),
        (
            "StatePossible",
            "INIT Init\nNEXT Next\nCONSTRAINT C\n_POSSIBLE P\n",
            true,
        ),
        (
            "ActionOnly",
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT A\n",
            false,
        ),
        (
            "ActionPossible",
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT A\n_POSSIBLE P\n",
            true,
        ),
        (
            "SafeStatePossible",
            "INIT Init\nNEXT SafeNext\nCONSTRAINT C\n_POSSIBLE P\n",
            true,
        ),
        (
            "SafeActionPossible",
            "INIT Init\nNEXT SafeNext\nACTION_CONSTRAINT A\n_POSSIBLE P\n",
            true,
        ),
    ];
    for (name, cfg, labeled) in cases {
        let tla = d.join(format!("{name}.tla"));
        let cfg_p = d.join(format!("{name}.cfg"));
        std::fs::write(&tla, spec(name)).expect("write spec");
        std::fs::write(&cfg_p, cfg).expect("write cfg");
        for b in BACKENDS {
            let modes: &[(&str, &[&str])] = if labeled {
                &[("exact", &[])]
            } else {
                &[
                    ("exact", &[]),
                    ("compact", &["--compact", "64"]),
                    ("spill", &["--compact", "64", "--spill-ram", "0"]),
                ]
            };
            for (mode, extra) in modes {
                let spill_dir = d.join(format!("spill-{name}-{b}-{mode}"));
                let mut args = vec![
                    "check",
                    "--json",
                    "--tlc-ints",
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    b,
                ];
                let tla_s = arg(&tla);
                let cfg_s = arg(&cfg_p);
                args.push(tla_s);
                args.push(cfg_s);
                args.extend_from_slice(extra);
                let spill_s = arg(&spill_dir);
                if *mode == "spill" {
                    args.push("--spill");
                    args.push(spill_s);
                }
                let out = run(&args);
                assert_eq!(
                    out.status.code(),
                    Some(255),
                    "{name} {b} {mode}: {}",
                    crate::harness::stdout(&out)
                );
                let v = json(&out);
                assert_eq!(v["error"]["kind"], "int_overflow", "{name} {b} {mode}: {v}");
                assert_eq!(
                    v["error"]["computing"], "2147483647+1",
                    "{name} {b} {mode}: {v}"
                );
                assert_eq!(
                    v["trace"].as_array().map(Vec::len),
                    Some(2),
                    "{name} {b} {mode}: {v}"
                );
                assert_eq!(v["trace"][1]["vars"]["x"], 1, "{name} {b} {mode}: {v}");
            }
        }
    }
    // simulate mode ends the trace at State 1 (matching TLC -simulate) while still explaining
    // the CONSTRAINT and ACTION_CONSTRAINT integer overflow
    for name in ["StateOnly", "ActionOnly"] {
        let tla = d.join(format!("{name}.tla"));
        let cfg_p = d.join(format!("{name}.cfg"));
        for b in BACKENDS {
            let out = run(&[
                "check",
                "--json",
                "--tlc-ints",
                "--simulate",
                "--seed",
                "1",
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                b,
                arg(&tla),
                arg(&cfg_p),
            ]);
            assert_eq!(
                out.status.code(),
                Some(255),
                "sim {name} {b}: {}",
                crate::harness::stdout(&out)
            );
            let v = json(&out);
            assert_eq!(v["error"]["kind"], "int_overflow", "sim {name} {b}: {v}");
            assert_eq!(
                v["error"]["computing"], "2147483647+1",
                "sim {name} {b}: {v}"
            );
            assert_eq!(
                v["trace"].as_array().map(Vec::len),
                Some(1),
                "sim {name} {b}: {v}"
            );
            assert_eq!(v["trace"][0]["vars"]["x"], 0, "sim {name} {b}: {v}");
        }
    }
}

/// TLC's simulator checks a successor's invariants before its CONSTRAINT, so where both fail
/// on x = 1, TLC (2026.12.07, `-simulate -seed 1`) reports I with both states, exit 12
#[test]
fn a_simulated_invariant_comes_before_a_constraint_error_on_the_same_successor() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE SimBoth ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
               Next == x' = 1\nI == x # 1\nC == x = 0 \\/ 1 \\div 0 = 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT I\n";
    let args = ["--simulate", "--seed", "1"];
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check_with(dir.path(), "SimBoth", tla, cfg, b, &args);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "I", "{b}: {v}");
        assert_eq!(xs(&v), [json!(0), json!(1)], "{b}: {v}");
    }
}

/// `warpspec check --simulate --seed 1` preserves explicit seed provenance and reproduces fixed-seed
/// `RandomElement` draws identically to `warpspec tlc -simulate -seed 1` (TLC 2026.11.28:
/// `SeedVerdict` with `-seed 1` draws 731 and exits 12)
#[test]
fn check_simulate_preserves_explicit_seed_provenance() {
    let spec = "tests/specs/tlc/SeedVerdict.tla";
    for b in ["interp", AUTO_COLD] {
        let out = run(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            b,
            "--simulate",
            "--seed",
            "1",
            "--threads",
            "1",
            spec,
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(v["trace"][0]["tla"]["x"], "731", "{b}: {v}");
        // without --seed, warpspec picks a random seed and is not refused
        let out = run(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            b,
            "--simulate",
            "--threads",
            "1",
            spec,
        ]);
        let v = json(&out);
        let drawn = v["prints"][0].as_str().unwrap_or_default();
        assert!(drawn.parse().is_ok_and(|n: u32| n <= 1000), "{b}: {v}");
        // the one draw in 1001 that Inv allows
        if drawn == "106" {
            assert_eq!(out.status.code(), Some(0), "{b}: {v}");
            continue;
        }
        assert_eq!(out.status.code(), Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(v["trace"][0]["tla"]["x"], drawn, "{b}: {v}");
    }
}

/// When both a kept initial state and a CONSTRAINT-pruned one fail an invariant, simulation
/// stops at the one Init generates first (`init_at`), as TLC 2026.11.28 checks `x = 0` first
/// and reports `IA` on it
#[test]
fn simulation_stops_at_the_first_failing_initial_state_kept_or_pruned() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let tla = d.join("ReviewSimInit.tla");
    let cfg = d.join("ReviewSimInit.cfg");
    std::fs::write(
        &tla,
        "\
---- MODULE ReviewSimInit ----
EXTENDS Naturals
VARIABLE x
Init == x \\in 0..1
Next == x' = x
C == x = 1
IA == x # 0
IB == x # 1
====
",
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANTS IA IB\n",
    )
    .unwrap();
    for b in ["interp", AUTO_COLD] {
        let out = run(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            b,
            "--simulate",
            "--seed",
            "1",
            "--threads",
            "1",
            arg(&tla),
            arg(&cfg),
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "check {b}: {v}");
        assert_eq!(v["violation"]["property"], "IA", "check {b}: {v}");
        assert_eq!(
            v["trace"].as_array().map(Vec::len),
            Some(1),
            "check {b}: {v}"
        );
        assert_eq!(v["trace"][0]["vars"]["x"], 0, "check {b}: {v}");
        assert_eq!(v["trace"][0]["pruned"], true, "check {b}: {v}");

        let (code, text) =
            crate::support::tlc(d, b, &["-simulate", "num=1", "-seed", "1", "ReviewSimInit"]);
        assert_eq!(code, Some(12), "tlc {b}: {text}");
        assert!(
            text.contains("Invariant IA is violated") && !text.contains("Invariant IB is violated"),
            "tlc {b}: {text}"
        );
    }
}

/// Simulation checks invariants and `[][A]_v` action properties per successor in generation order
/// (TLC 2026.11.28: `ReviewOrder` reports `Prop` on `x = 1`, exit 13, 2 generated; `SimAssert`
/// exits 255 with 2 generated and `State 1: x = 0`)
#[test]
fn simulation_checks_successors_in_generation_order_and_constraint_assert_exits_255() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let tla = d.join("ReviewOrder.tla");
    let order_cfg = d.join("ReviewOrder.cfg");
    let assert_cfg = d.join("SimAssert.cfg");
    std::fs::write(
        &tla,
        "\
---- MODULE ReviewOrder ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' \\in 1..2
Inv == x # 2
Prop == [][x' # 1]_x
C == IF x = 1 THEN Assert(FALSE, \"constraint fails\") ELSE TRUE
====
",
    )
    .unwrap();
    std::fs::write(
        &order_cfg,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n",
    )
    .unwrap();
    std::fs::write(&assert_cfg, "INIT Init\nNEXT Next\nCONSTRAINT C\n").unwrap();

    for b in ["interp", AUTO_COLD] {
        // ReviewOrder: Prop on x = 1 precedes Inv on x = 2 -> exit 13, 2 generated
        let out = run(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            b,
            "--simulate",
            "--seed",
            "1",
            "--threads",
            "1",
            arg(&tla),
            arg(&order_cfg),
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(13), "order check {b}: {v}");
        assert_eq!(v["result"], "violation", "order check {b}: {v}");
        assert_eq!(v["violation"]["kind"], "action", "order check {b}: {v}");
        assert_eq!(v["violation"]["property"], "Prop", "order check {b}: {v}");
        assert_eq!(v["trace"][1]["vars"]["x"], 1, "order check {b}: {v}");
        assert_eq!(
            v["simulation"]["states_generated"], 2,
            "order check {b}: {v}"
        );

        // both slots belong to one action, so TLC checks them before any successor draw
        for args in [
            vec!["-simulate", "num=1", "-seed", "1", "ReviewOrder"],
            vec!["-simulate", "num=1", "ReviewOrder"],
        ] {
            let (code, text) = crate::support::tlc(d, b, &args);
            assert_eq!(code, Some(13), "order tlc {b}: {text}");
            assert!(
                text.contains("Action property Prop is violated.")
                    && text.contains("x = 1")
                    && text.contains("The number of states generated: 2"),
                "order tlc {b}: {text}"
            );
        }

        // SimAssert: constraint Assert with no successor invariants/properties -> exit 255, 2 gen
        let out = run(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            b,
            "--simulate",
            "--seed",
            "1",
            "--threads",
            "1",
            arg(&tla),
            arg(&assert_cfg),
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(255), "assert check {b}: {v}");
        assert_eq!(
            v["simulation"]["states_generated"], 2,
            "assert check {b}: {v}"
        );
        assert_eq!(
            v["trace"].as_array().map(Vec::len),
            Some(1),
            "assert check {b}: {v}"
        );
        assert_eq!(v["trace"][0]["vars"]["x"], 0, "assert check {b}: {v}");

        let seeded = [
            "-simulate",
            "num=1",
            "-seed",
            "1",
            "-config",
            "SimAssert.cfg",
            "ReviewOrder",
        ];
        let unseeded = [&seeded[..2], &seeded[4..]].concat();
        for args in [seeded.as_slice(), unseeded.as_slice()] {
            let (code, text) = crate::support::tlc(d, b, args);
            assert_eq!(code, Some(255), "assert tlc {b}: {text}");
            assert!(
                text.contains("TLC threw an unexpected exception.")
                    && text.contains("The number of states generated: 2")
                    && !text.contains("State 2:"),
                "assert tlc {b}: {text}"
            );
        }
    }
}

/// An action generating > 1,000,000 copies of a successor hits TLC's `StateVec` trace-rebuild
/// cap (`Too many possible next states for the last state in the trace.`), printing only the
/// states before that step and skipping `POSTCONDITION` and `-dumpTrace`; 1,000,000 copies stays
/// clean (TLC 2026.11.28: `ReviewTraceCap` with `N = 1024` vs `N = 1000`)
#[test]
fn wide_action_hitting_tlc_trace_rebuild_cap_skips_finalizers() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let tla = d.join("ReviewTraceCap.tla");
    let cfg_over = d.join("ReviewTraceCap1024.cfg");
    let cfg_exact = d.join("ReviewTraceCap1000.cfg");
    std::fs::write(
        &tla,
        "\
---- MODULE ReviewTraceCap ----
EXTENDS Naturals, TLC
CONSTANT N
VARIABLE x
Init == x = 0
Next == /\\ x = 0
        /\\ \\E i \\in 1..N : TRUE
        /\\ \\E j \\in 1..N : TRUE
        /\\ x' = 1
Inv == x = 0
After == PrintT(<<\"POST-AFTER-FAILED-TRACE\", TLCGet(\"level\")>>)
====
",
    )
    .unwrap();
    std::fs::write(
        &cfg_over,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT N = 1024\nPOSTCONDITION After\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_exact,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT N = 1000\nPOSTCONDITION After\n",
    )
    .unwrap();

    for b in BACKENDS {
        let dump_over = d.join(format!("cap-over-{b}.json"));
        let (code, text) = crate::support::tlc(
            d,
            b,
            &[
                "-config",
                "ReviewTraceCap1024.cfg",
                "-dumpTrace",
                "json",
                arg(&dump_over),
                "ReviewTraceCap",
            ],
        );
        assert_eq!(code, Some(12), "over tlc {b}: {text}");
        assert!(
            text.contains("State 1: <Initial predicate>\nx = 0")
                && !text.contains("State 2:")
                && text.contains("The exception was a java.lang.RuntimeException\n: Too many possible next states for the last state in the trace.")
                && text.contains("2 states generated, 2 distinct states found, 0 states left on queue.")
                && !text.contains("POST-AFTER-FAILED-TRACE"),
            "over tlc {b}: {text}"
        );
        assert!(!dump_over.exists(), "over tlc {b} must not write dump");

        let dump_check = d.join(format!("cap-check-{b}.json"));
        let out = run(&[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "1",
            "--dump-trace-json",
            arg(&dump_check),
            arg(&tla),
            arg(&cfg_over),
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "over check {b}: {v}");
        assert_eq!(
            v["trace_rebuild"], "too_many_next_states",
            "over check {b}: {v}"
        );
        assert_eq!(v["postcondition"], Value::Null, "over check {b}: {v}");
        assert!(!dump_check.exists(), "over check {b} must not write dump");

        // right at the 1,000,000 cap (1000 * 1000), TLC rebuilds cleanly and runs finalizers
        let dump_exact = d.join(format!("cap-exact-{b}.json"));
        let (code, text) = crate::support::tlc(
            d,
            b,
            &[
                "-config",
                "ReviewTraceCap1000.cfg",
                "-dumpTrace",
                "json",
                arg(&dump_exact),
                "ReviewTraceCap",
            ],
        );
        assert_eq!(code, Some(12), "exact tlc {b}: {text}");
        assert!(
            text.contains("State 2: <Next>\nx = 1")
                && text.contains("POST-AFTER-FAILED-TRACE")
                && !text.contains("Too many possible next states"),
            "exact tlc {b}: {text}"
        );
        assert!(dump_exact.exists(), "exact tlc {b} must write dump");
    }

    // verify --compact and --spill storage-mode parity on the 1,048,576-copy cap case
    for (mode, extra) in [
        ("compact", vec!["--compact", "64"]),
        (
            "spill",
            vec!["--compact", "64", "--spill", arg(d), "--spill-ram", "16M"],
        ),
    ] {
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let mut args = vec![
                "check",
                "--json",
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
            ];
            args.extend(&extra);
            args.push(arg(&tla));
            args.push(arg(&cfg_over));
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{mode} {backend}: {v}");
            assert_eq!(
                v["trace_rebuild"], "too_many_next_states",
                "{mode} {backend}: {v}"
            );
            assert_eq!(v["postcondition"], Value::Null, "{mode} {backend}: {v}");
        }
    }
}

/// TLC 2026.11.28 reports EC 2178 at depth one. Only a constraint has a generated
/// successor to count and print when the arithmetic fails
#[test]
fn step_integer_overflow_keeps_the_module_exit_counts_and_trace() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, init, next, constraint, expected) in [
        (
            "OverflowNext",
            2147483647,
            "IF x = 2147483647 THEN x + 1 ELSE x",
            "",
            vec![2147483647],
        ),
        (
            "OverflowConstraint",
            0,
            "2147483647",
            "CONSTRAINT C",
            vec![0, 2147483647],
        ),
        (
            "OverflowAction",
            2147483647,
            "x",
            "ACTION_CONSTRAINT A",
            vec![2147483647, 2147483647],
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = {init}\nNext == x' = {next}\nC == x + 1 > 0\nA == x' + 1 > 0\n====\n"
        );
        let cfg = format!("INIT Init\nNEXT Next\n{constraint}\n");
        for backend in BACKENDS {
            let spill = dir.path().join(format!("spill-{name}-{backend}"));
            for extra in [
                &[][..],
                &["--compact", "64"],
                &[
                    "--compact",
                    "64",
                    "--spill",
                    arg(&spill),
                    "--spill-ram",
                    "0",
                ],
            ] {
                let flags = [extra, &["--tlc-ints"]].concat();
                let (exit, v) = check_with(dir.path(), name, &tla, &cfg, backend, &flags);
                let at = format!("{name} {backend} {flags:?}: {v}");
                assert_eq!(exit, Some(255), "{at}");
                assert_eq!(v["error"]["kind"], "int_overflow", "{at}");
                assert_eq!(stopped(&v), json!([expected.len(), 1, 0, 1]), "{at}");
                assert_eq!(xs(&v), expected, "{at}");
            }
        }
    }
}

/// TLC (2026.11.28) stops during Init with two states on the queue after an invariant raises,
/// and prints 2 / 2 / 2 at depth 1, without naming the state. It prints no totals where a
/// property fails on an initial state. Init never finished either way, so no report counts the
/// initial states
#[test]
fn interrupted_init_counts_only_the_states_reached() {
    let dir = tempfile::tempdir().unwrap();
    let spec = r#"---- MODULE PartialInit ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1, 2}
Next == x' = x
Inv1 == x /= 0
Inv2 == IF x = 1 THEN 1 \div 0 = 0 ELSE TRUE
Prop == x = 0
====
"#;
    for (cfg, exit) in [("INVARIANT Inv1 Inv2", 75), ("PROPERTY Prop", 13)] {
        let (tla, cfg) = write_spec(
            dir.path(),
            "PartialInit",
            spec,
            &format!("INIT Init NEXT Next {cfg}"),
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let mut args = vec![
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            if exit == 75 {
                args.push("--continue");
            }
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(exit), "{backend}: {v}");
            assert!(v["stats"].is_null(), "{backend}: {v}");
            if exit == 75 {
                assert_eq!(
                    crate::harness::closing(&v),
                    &json!({"generated": 2, "distinct": 2, "queue": 2, "depth": 1, "init": null}),
                    "{backend}: {v}"
                );
                assert_eq!(v["violations"].as_array().unwrap().len(), 2, "{v}");
                assert_eq!(v["violations"][0]["trace"][0]["vars"]["x"], 0);
                assert!(v["violations"][1]["trace"].is_null(), "{backend}: {v}");
            } else {
                for totals in ["stopped_bfs", "compiled_bfs"] {
                    assert!(v[totals].is_null(), "{backend} {totals}: {v}");
                }
                assert_eq!(v["violation"]["property"], "Prop");
                assert_eq!(v["trace"][0]["vars"]["x"], 1, "{v}");
            }
        }
    }
}
