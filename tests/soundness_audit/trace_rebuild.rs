//! TLC prints a counterexample's earlier states by recovering each from its fingerprint:
//! it expands the state before it, every successor of each action with no CONSTRAINT, and
//! fingerprints each until one matches, under VIEW the view of a successor the search
//! pruned too, and fails when an action there generates more than `-maxSetSize`. warpspec's
//! trace rebuilt the states from the search's own successors, so it printed a trace, ran the
//! POSTCONDITION and wrote `-dumpTrace` where TLC raises an error after the first state.
//! Every step TLC recovers by fingerprint is now checked, and a recovery whose outcome is
//! not known is refused

use crate::gen_error_class::{Answer, Decline, forced, transcript};
use crate::harness::AUTO_COLD;
use crate::support::{BACKENDS, check, tlc, write_spec};

// a stopped CLI report discards the runner, so check its reason at the protocol boundary
fn recovery_detail(p: &std::path::Path, c: &std::path::Path) -> serde_json::Value {
    let out = crate::support::run_bfs_files(p, c, &["--threads", "1"]);
    assert!(!out.status.success(), "{out:?}");
    let text = crate::harness::stdout(&out);
    let summary: serde_json::Value = serde_json::from_str(text.lines().last().unwrap_or_default())
        .unwrap_or_else(|_| panic!("{out:?}"));
    assert_eq!(
        summary["runner_stop"]["kind"], "trace_recovery",
        "{summary}"
    );
    summary["trace_recovery"].clone()
}

/// TLC (2026.11.28) exits 12 with 4 generated and 3 distinct, prints x = 0, then raises V's
/// division by zero on the pruned x = 1 and skips After and the trace dump
const VIEW: &str = "---- MODULE TraceViewPruned ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' \\in IF x = 0 THEN 1..2 ELSE {3}
Inv == x # 3
C == x # 1
V == IF x = 1 THEN 1 \\div 0 ELSE x
After == PrintT(<<\"AFTER-VIEW-TRACE\", TLCGet(\"level\")>>)
====
";

/// TLC with `-maxSetSize 4` exits 12 with 2 generated and 2 distinct, prints x = 0, raises
/// "Too many possible next states for the last state in the trace." and skips After and the
/// trace dump
const MAX_SET: &str = "---- MODULE TraceMaxSet ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == /\\ x = 0
        /\\ x' \\in 1..8
Inv == x = 0
After == PrintT(<<\"AFTER-MAXSET-TRACE\", TLCGet(\"level\")>>)
====
";

#[test]
fn an_earlier_step_tlc_cannot_recover_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(
        d,
        "TraceViewPruned",
        VIEW,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION After\nCONSTRAINT C\nVIEW V\n",
    );
    for b in BACKENDS {
        let json = format!("view-{b}.json");
        let (code, text) = tlc(d, b, &["-dumpTrace", "json", &json, "TraceViewPruned"]);
        // the JIT refuses the VIEW before it searches, rustc once the trace's earlier step
        // turns out to need a successor the CONSTRAINT pruned
        assert_eq!(code, Some(1), "{b}: {text}");
        assert!(
            !text.contains("AFTER-VIEW-TRACE") && !text.contains("State 2:"),
            "{b}: {text}"
        );
        assert!(!d.join(&json).exists(), "{b}: {text}");
    }
}

#[test]
fn max_set_size_bounds_the_trace_s_recovery() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(
        d,
        "TraceMaxSet",
        MAX_SET,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION After\n",
    );
    for b in BACKENDS {
        let json = format!("max-{b}.json");
        let (code, text) = tlc(
            d,
            b,
            &[
                "-maxSetSize",
                "4",
                "-dumpTrace",
                "json",
                &json,
                "TraceMaxSet",
            ],
        );
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("State 1: <Initial predicate>")
                && text.contains("Too many possible next states for the last state in the trace.")
                && text.contains("2 states generated, 2 distinct states found")
                && !text.contains("State 2:")
                && !text.contains("AFTER-MAXSET-TRACE")
                && !text.contains("-maxSetSize is ignored"),
            "{b}: {text}"
        );
        assert!(!d.join(&json).exists(), "{b}: {text}");
        // TLC's default of 1,000,000 recovers the trace: x = 0 then x = 1, and After runs
        let (code, text) = tlc(d, b, &["-dumpTrace", "json", &json, "TraceMaxSet"]);
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("State 2:") && text.contains("AFTER-MAXSET-TRACE"),
            "{b}: {text}"
        );
        assert!(d.join(&json).exists(), "{b}: {text}");
    }
}

/// TraceMaxSet with no POSTCONDITION, which tier 0 checks: TLC 2026.11.28 with
/// `-maxSetSize 4` exits 12 with 2 generated and 2 distinct, prints x = 0, then raises "Too
/// many possible next states for the last state in the trace."
const MAX_SET_PLAIN: &str = "---- MODULE TraceMaxSetPlain ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == /\\ x = 0
        /\\ x' \\in 1..8
Inv == x = 0
====
";

/// TLC rebuilds the last step from the whole of the violating successor's action, so the
/// later `x' = 2` raises its division by zero there: TLC exits 12 with 2 generated and 2
/// distinct, prints x = 0, then raises an `EvalException`
const SAME_ACTION: &str = "---- MODULE TraceSameAction ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == /\\ x = 0
        /\\ x' \\in {1, 2}
        /\\ (x' = 2 => 10 \\div 0 = 0)
Inv == x # 1
====
";

/// TLC splits the `\E` over a constant set into an action for each `i`, and rebuilding the
/// last step stops at the violating successor's action, before `i = 2` divides by zero: TLC
/// exits 12 and prints both states
const OTHER_ACTION: &str = "---- MODULE TraceOtherAction ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \\E i \\in {1, 2} : x = 0 /\\ x' = 10 \\div (2 - i)
Inv == x # 10
====
";

/// TLC builds the whole matching action but no later action
#[test]
fn the_matching_action_sets_the_limit_of_recovery() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    // the first copy violates Safe even though Cap prunes it. TLC builds the
    // whole action to print that copy and hits the next copy's division by zero
    write_spec(
        d,
        "FamilyCut",
        include_str!("../specs/FamilyCut.tla"),
        include_str!("../specs/FamilyCut.cfg"),
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let (code, text) = tlc(d, b, &["FamilyCut"]);
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("Invariant Safe is violated")
                && text.contains("State 1:")
                && !text.contains("State 2:")
                && text.contains(
                    "2 states generated, 1 distinct states found, 0 states left on queue."
                ),
            "{b}: {text}"
        );
    }
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    write_spec(d, "TraceMaxSetPlain", MAX_SET_PLAIN, cfg);
    write_spec(d, "TraceSameAction", SAME_ACTION, cfg);
    write_spec(d, "TraceOtherAction", OTHER_ACTION, cfg);
    for b in crate::harness::active_backends(&CONTINUE) {
        let (code, text) = tlc(d, b, &["-maxSetSize", "4", "TraceMaxSetPlain"]);
        assert_eq!(code, Some(12), "TraceMaxSetPlain {b}: {text}");
        assert!(
            text.contains("State 1: <Initial predicate>")
                && text.contains("Too many possible next states for the last state in the trace.")
                && text.contains("2 states generated, 2 distinct states found")
                && !text.contains("State 2:"),
            "TraceMaxSetPlain {b}: {text}"
        );
    }
    // both slots belong to one action, so its error ends the trace after Init
    for b in crate::harness::active_backends(&CONTINUE) {
        let (code, text) = tlc(d, b, &["TraceSameAction"]);
        assert_eq!(code, Some(12), "TraceSameAction {b}: {text}");
        assert!(
            text.contains("State 1: <Initial predicate>\nx = 0")
                && text.contains("The exception was a tlc2.tool.EvalException")
                && !text.contains("State 2:")
                && text.contains(
                    "2 states generated, 2 distinct states found, 0 states left on queue."
                ),
            "{b}: {text}"
        );
    }
    for b in [AUTO_COLD, "interp"] {
        let (code, text) = tlc(d, b, &["TraceOtherAction"]);
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("State 2: <Next>")
                && text.contains("x = 10")
                && text.contains("2 states generated, 2 distinct states found")
                && !text.contains("exception"),
            "{b}: {text}"
        );
    }
}

/// The backends `warpspec tlc -continue` and `check --continue` run a case on
const CONTINUE: [&str; 4] = ["interp", AUTO_COLD, "jit", "rustc"];
const CONTINUED_EFFECTS: &str =
    "continued checks with properties or runtime effects require the interpreter";

/// The replay reaches a false invariant but does not replace the original error's path
#[test]
fn dfid_replay_changes_the_exit_but_keeps_the_first_trace() {
    let dir = tempfile::tempdir().unwrap();
    let (p, c) = write_spec(
        dir.path(),
        "DfidReplay",
        r"---- MODULE DfidReplay ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' \in 1..2
Inv == IF x = 1 THEN <<1>>[2] = 1 ELSE x # 2
====",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in ["interp", "jit", AUTO_COLD] {
        for (depth, exit, totals) in [("2", 76, (2, 3, 2)), ("3", 12, (3, 5, 2))] {
            let (code, v) = check(&p, &c, b, &["--dfid".into(), depth.into()]);
            assert_eq!(code, Some(exit), "{b}: {v}");
            assert_eq!(crate::harness::counts(&v), totals, "{v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{v}");
            let trace = v["trace"].as_array().unwrap();
            assert_eq!(trace.len(), 2, "{v}");
            assert_eq!(trace[0]["vars"]["x"], 0, "{v}");
            assert_eq!(trace[1]["vars"]["x"], 1, "{v}");
        }
    }
}

/// TLC 2026.11.28 reads the old VIEW from its trace. After Inv changes the register,
/// recovering x = 1 fails with exit 1. A changed initial view gives a null initial
/// state and exit 12, or 255 with -continue. Neither run prints a complete trace
#[test]
fn recovery_uses_the_view_stored_before_the_register_changed() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, x) in [("StoredInitialView", 0), ("StoredSuccessorView", 1)] {
        let (p, c) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, {x})\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nV == IF x = {x} THEN TLCGet(1) ELSE x\nInv == IF x = 3 THEN ~TLCSet(1, x + 6) ELSE TRUE\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for flags in [vec![], vec!["--continue".into()]] {
                let (code, v) = check(&p, &c, b, &flags);
                assert_eq!(code, Some(1), "{flags:?} {b}: {v}");
                assert_eq!(v["result"], "stopped", "{b}: {v}");
                assert_eq!(
                    v["error"]["kind"],
                    crate::harness::refusal_kind(&v),
                    "{b}: {v}"
                );
                assert_eq!(v["error"]["reason"], "unsupported", "{b}: {v}");
                assert!(v["trace"].is_null() && v["violation"].is_null(), "{b}: {v}");
            }
        }
    }
}

/// TLC computes the view of the last expanded state again after Inv changes register 1
#[test]
fn recovery_recomputes_the_last_expanded_view() {
    let dir = tempfile::tempdir().expect("temp dir");
    let name = "ExpandedView";
    write_spec(
        dir.path(),
        name,
        "---- MODULE ExpandedView ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, 2)\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nV == IF x = 2 THEN TLCGet(1) ELSE x\nInv == IF x = 3 THEN ~TLCSet(1, 9) ELSE TRUE\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\nCHECK_DEADLOCK FALSE\n",
    );
    for b in ["interp", AUTO_COLD] {
        let (code, text) = tlc(dir.path(), b, &["-continue", name]);
        assert_eq!(code, Some(0), "{b}: {text}");
        let states: Vec<_> = text.lines().filter(|l| l.starts_with("x = ")).collect();
        assert_eq!(states, ["x = 0", "x = 1", "x = 2", "x = 3"], "{b}: {text}");
        assert!(
            text.contains("Error: Invariant Inv is violated.")
                && text.contains("State 4:")
                && text.contains(
                    "4 states generated, 4 distinct states found, 0 states left on queue."
                ),
            "{b}: {text}"
        );
    }
}

/// TLC 2026.11.28 stops before the second inline action and exits 12
#[test]
fn a_false_invariant_stops_before_the_next_inline_action() {
    let dir = tempfile::tempdir().expect("temp dir");
    let name = "InlineDisjunct";
    write_spec(
        dir.path(),
        name,
        &module(name, "Next == x' = 1 \\/ x' = x \\div 0", "x # 1"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, text) = tlc(dir.path(), b, &[name]);
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("Error: Invariant Inv is violated."),
            "{b}: {text}"
        );
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("x = "))
                .collect::<Vec<_>>(),
            ["x = 0", "x = 1"],
            "{b}: {text}"
        );
        assert!(
            text.contains("State 2: <Next>")
                && text.contains(
                    "2 states generated, 2 distinct states found, 0 states left on queue."
                ),
            "{b}: {text}"
        );
    }
}

/// A module whose `x` starts at 0 and steps by `next`, which `inv` checks
fn module(name: &str, next: &str, inv: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\n{next}\nInv == {inv}\n====\n"
    )
}

/// TLC's -continue prints each failure's trace as it meets it, rebuilding the trace's last
/// step from the whole of the failing successor's action, and an error doing so stops it
/// there. TLC 2026.11.28 (`-workers 1`) stops each of these with 2 generated and 2 distinct,
/// none left on the queue, and only `x = 0` of the trace: `-maxSetSize 4` against the eight
/// successors of one action (75), and a division by zero later in the action (255). The
/// search once reported the false invariant and went on (exit 0, 9 distinct), printed the
/// two-state trace, or kept the successor queued. A false invariant has no replay to give the
/// exit, so no engine answers
#[test]
fn continue_stops_where_tlc_fails_printing_a_trace() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let wide = "Next == x = 0 /\\ x' \\in 1..8";
    let same = "Next == x = 0 /\\ \\E i \\in 1..2 : x' = IF i = 2 THEN 1 \\div 0 ELSE i";
    let cases: [(&str, &str, &[&str]); 2] = [
        ("ContinueWide", wide, &["-maxSetSize", "4"]),
        ("ContinueSameAction", same, &[]),
    ];
    for (name, next, flags) in cases {
        write_spec(d, name, &module(name, next, "x # 1"), cfg);
        for b in crate::harness::active_backends(&CONTINUE) {
            let mut args = vec!["-continue"];
            args.extend_from_slice(flags);
            args.push(name);
            let (code, text) = tlc(d, b, &args);
            assert_eq!(code, Some(1), "{name} on {b}: {text}");
            assert!(!text.contains("State 2:"), "{name} on {b}: {text}");
        }
    }
}

/// The last step of an invariant's own error cannot be printed where its action raises on a
/// later successor or passes `-maxSetSize`. TLC 2026.11.28 reports the printer's exception
/// (`ModelChecker.printTraceAndStop` catches it) and still replays the step, which meets the
/// same error building the action and takes its exit: a division by zero (255), a false Assert
/// (14), and nine states past a limit of 4 (75), each with 2 generated and only `x = 0`
/// printed. A pruned successor is not counted among the distinct states. `-continue` prints the
/// trace again for each time it reports the error and ends the same way
#[test]
fn an_invariant_error_whose_trace_cannot_be_printed_exits_as_its_replay() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let raises = "IF x = 1 THEN <<1>>[2] = 1 ELSE TRUE";
    let asserts = "x # 1 \\/ Assert(FALSE, \"no\")";
    let same = "x = 0 /\\ \\E i \\in 1..2 : x' = IF i = 2 THEN 1 \\div 0 ELSE i";
    let late = "x < 2 /\\ \\E i \\in 1..2 : x' = IF i = 2 THEN Assert(FALSE, \"late\") ELSE x + i";
    let wide = "x = 0 /\\ x' \\in 1..8";
    let cases = [
        ("PrinterSame", same, raises, false, 255),
        ("PrinterSameAssert", same, asserts, false, 255),
        ("PrinterSamePruned", same, raises, true, 255),
        ("PrinterSamePrunedAssert", same, asserts, true, 255),
        ("PrinterLate", late, raises, false, 14),
        ("PrinterLateAssert", late, asserts, false, 14),
        ("PrinterWide", wide, raises, false, 75),
        ("PrinterWideAssert", wide, asserts, false, 75),
        ("PrinterWidePruned", wide, raises, true, 75),
    ];
    for (name, next, inv, pruned, want) in cases {
        write_spec(
            d,
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == {next}\nInv == {inv}\nKeep == x = 0\n====\n"
            ),
            &format!(
                "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{}",
                if pruned { "CONSTRAINT Keep\n" } else { "" }
            ),
        );
        let distinct = if pruned { 1 } else { 2 };
        for b in crate::harness::active_backends(&CONTINUE) {
            for continues in [false, true] {
                let mut args = vec!["-maxSetSize", "4"];
                args.extend(continues.then_some("-continue"));
                args.push(name);
                let (code, text) = tlc(d, b, &args);
                let at = format!("{name} {args:?} on {b}: {text}");
                assert_eq!(code, Some(want), "{at}");
                let totals = format!(
                    "2 states generated, {distinct} distinct states found, 0 states left on queue."
                );
                assert!(text.contains(&totals), "{at}");
                let traces = text.matches("State 1: <Initial predicate>").count();
                assert!(traces == 1 || continues && traces > 1, "{at}");
                assert!(!text.contains("State 2:"), "{at}");
            }
        }
    }
}

/// TLC splits `A \/ B` into two actions, so rebuilding the trace to the false invariant on
/// A's successor never builds B, and -continue goes on to B's division by zero: TLC
/// 2026.11.28 prints both states of the trace, then the error, and exits 255 with 2
/// generated, 2 distinct and 1 left on the queue
#[test]
fn continue_prints_a_trace_whose_rebuild_stops_before_a_later_action_s_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let name = "ContinueOtherAction";
    let next = "A == x = 0 /\\ x' = 1\nB == x = 0 /\\ x' = x \\div 0\nNext == A \\/ B";
    write_spec(
        d,
        name,
        &module(name, next, "x # 1"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let (code, text) = tlc(d, b, &["-continue", name]);
        assert_eq!(code, Some(255), "{b}: {text}");
        assert!(
            text.contains("Error: Invariant Inv is violated.")
                && text.contains("State 2: <A>")
                && text.contains(
                    "2 states generated, 2 distinct states found, 1 states left on queue."
                ),
            "{b}: {text}"
        );
    }
}

/// `--trace-limit` hides a continued stop's trace that has more states than it, never TLC's
/// verdict or totals: the first of Init's six states deadlocks, where TLC 2026.11.28's
/// -continue exits 11 with 6 generated, 6 distinct and 5 left on the queue, at depth 1. The
/// limit counts the trace's states, not the search's, so 2 shows the one-state trace. From
/// `x = 1` alone the deadlock is TLC's second state (exit 11; 2 generated, 2 distinct, none
/// left, at depth 2), whose trace a limit of 1 hides
#[test]
fn a_continued_stop_s_trace_past_the_trace_limit_stops_the_run() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        ("ContinueInitDeadlock", "0..5", "2", [6, 6, 5, 1], Some(1)),
        ("ContinueNextDeadlock", "{1}", "1", [2, 2, 0, 2], None),
    ];
    for (name, init, limit, totals, shown) in cases {
        let (p, c) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in {init}\nNext == x > 0 /\\ x' = x - 1\n====\n"
            ),
            "INIT Init\nNEXT Next\n",
        );
        for b in crate::harness::active_backends(&CONTINUE) {
            for (hide, shown) in [(None, shown), (Some("--no-trace"), None)] {
                let mut flags = ["--continue", "--trace-limit", limit].to_vec();
                flags.extend(hide);
                let flags: Vec<String> = flags.into_iter().map(String::from).collect();
                let (code, v) = check(&p, &c, b, &flags);
                let at = format!("{name} {flags:?} on {b}: {v}");
                assert_eq!(code, Some(11), "{at}");
                assert_eq!(v["result"], "deadlock", "{at}");
                assert_eq!(v["trace"].as_array().map(Vec::len), shown, "{at}");
                let s = crate::harness::continued_stop(&v);
                let got = ["generated", "distinct", "queue", "depth"].map(|k| s[k].as_u64());
                assert_eq!(got, totals.map(Some), "{at}");
            }
        }
    }
}

/// TLC splits the inline disjuncts of `x' = 1 \/ x' = x \div 0` into two actions as it does
/// `A \/ B`, so -continue prints both states of the trace to the false invariant and goes on
/// to the division by zero: TLC 2026.11.28 exits 255 with 2 generated, 2 distinct and 1 left
/// on the queue. Both slots have the same name but distinct TLC action indices
#[test]
fn inline_disjuncts_recover_as_separate_actions() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let name = "ContinueInlineDisjunct";
    write_spec(
        d,
        name,
        &module(name, "Next == x' = 1 \\/ x' = x \\div 0", "x # 1"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let (code, text) = tlc(d, b, &["-continue", name]);

        assert_eq!(code, Some(255), "{b}: {text}");
        assert!(
            text.contains("Error: Invariant Inv is violated.")
                && text.contains("State 2: <Next>\nx = 1")
                && text.contains(
                    "2 states generated, 2 distinct states found, 1 states left on queue."
                ),
            "{b}: {text}"
        );
    }
}

/// TLC's -continue prints a false invariant's trace as it meets it, recovering each state but
/// the last from its fingerprint, the first successor in Next's order that fingerprints
/// alike, pruned or not. Under the VIEW, the pruned `x = 1` raises V's division by zero as
/// TLC recovers `x = 2`, and TLC 2026.11.28 (`-workers 1`) exits 255 having printed only
/// `x = 0`. Under the SYMMETRY, it recovers the pruned `x = 1, y = a` for State 2 and exits 0.
/// A compiled search once printed its own trace there, `y = b` and exit 0, as it went on to
/// no later failure, so every backend now refuses both
#[test]
fn continue_refuses_a_trace_tlc_recovers_another_way() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cases = [
        (
            "ContinueViewRecovery",
            "---- MODULE ContinueViewRecovery ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' \\in IF x = 0 THEN 1..2 ELSE {3}\nInv == x # 3\nC == x # 1\nV == IF x = 1 THEN 1 \\div 0 ELSE x\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT C\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "ContinueSymmetryRecovery",
            "---- MODULE ContinueSymmetryRecovery ----\nEXTENDS Naturals, TLC\nCONSTANTS a, b\nVARIABLES x, y\nInit == x = 0 /\\ y = b\nNext == \\/ x = 0 /\\ x' = 1 /\\ y' \\in {a, b}\n        \\/ x = 1 /\\ x' = 2 /\\ y' = y\nC == ~(x = 1 /\\ y = a)\nInv == x # 2\nPerms == Permutations({a, b})\n====\n",
            "CONSTANTS a = a\n b = b\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT C\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n",
        ),
    ];
    for (name, tla, cfg) in cases {
        write_spec(d, name, tla, cfg);
        for b in crate::harness::active_backends(&CONTINUE) {
            let (code, text) = tlc(d, b, &["-continue", name]);
            assert_eq!(code, Some(1), "{name} on {b}: {text}");
            assert!(!text.contains("State 2:"), "{name} on {b}: {text}");
            assert!(
                !text.contains("No error has been found"),
                "{name} on {b}: {text}"
            );
        }
    }
}

/// TLC's -continue recovers a false invariant's trace by running Init and Next again, and
/// keeps the registers they write there as it searches on. TLC 2026.11.28 (`-workers 1`):
/// in `ContinueRecoveryWrites`, the recovery of `x = 1` takes register 1 to 2 and expanding it
/// to 3, so Inv raises on `x = 2` (exit 255); in `ContinueRecoveryLate` the same writes make
/// Late false on `x = 2` (exit 0, both invariants violated, 3 generated, 3 distinct, none
/// left); and in `ContinueRecoveryPrints` Next prints register 1 as 4 and 5 for `x = 2` and
/// `x = 3`, past the trace. The search once undid the recovery's writes, so it missed Inv's
/// error and Late and printed 2 and 3. Tier 0 replays the step from the register values
/// left by recovery and skips Inv on the successor already seen. The compiled
/// searches, which do not run the recovery, refuse even with `--no-trace`, as TLC recovers
/// every trace it meets
#[test]
fn continue_keeps_the_registers_tlc_s_trace_recovery_writes() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let head = "EXTENDS Naturals, TLC, Sequences\nVARIABLE x\nInit == x = 0\n";
    let step = "Next == x < 2 /\\ TLCSet(1, TLCGet(1) + 1) /\\ x' = x + 1\n";
    let writes = "ContinueRecoveryWrites";
    write_spec(
        d,
        writes,
        &format!(
            "---- MODULE {writes} ----\n{head}{step}Inv == IF x = 0 THEN TLCSet(1, 0)\n       ELSE IF x = 1 THEN FALSE\n       ELSE IF TLCGet(1) = 3 THEN <<1>>[2] = 0 ELSE TRUE\n====\n"
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let (code, text) = tlc(d, b, &["-continue", writes]);
        if matches!(b, "interp" | AUTO_COLD) {
            assert_eq!(code, Some(255), "{writes} on {b}: {text}");
            assert!(
                text.contains(
                    "3 states generated, 3 distinct states found, 0 states left on queue"
                ),
                "{text}"
            );
            assert!(
                text.contains("State 3:") && text.contains("x = 2"),
                "{text}"
            );
        } else {
            assert_eq!(code, Some(1), "{writes} on {b}: {text}");
        }
        assert!(
            !text.contains("No error has been found"),
            "{writes} on {b}: {text}"
        );
    }
    let late = "ContinueRecoveryLate";
    let (p, c) = write_spec(
        d,
        late,
        &format!(
            "---- MODULE {late} ----\n{head}ASSUME TLCSet(1, 0)\n{step}Inv == x # 1\nLate == x = 2 => TLCGet(1) # 3\n====\n"
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nINVARIANT Late\nCHECK_DEADLOCK FALSE\n",
    );
    let prints = "ContinueRecoveryPrints";
    write_spec(
        d,
        prints,
        &format!(
            "---- MODULE {prints} ----\n{head}ASSUME TLCSet(1, 0)\nNext == x < 4 /\\ PrintT(<<\"next\", x, TLCGet(1)>>) /\\ TLCSet(1, TLCGet(1) + 1) /\\ x' = x + 1\nInv == x # 2\n====\n"
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let (code, text) = tlc(d, b, &["-continue", late]);
        let (pcode, ptext) = tlc(d, b, &["-continue", prints]);
        let quiet = ["--continue", "--no-trace", "--threads", "1"].map(String::from);
        let (qcode, v) = check(&p, &c, b, &quiet);
        if matches!(b, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{late} on {b}: {text}");
            assert!(!text.contains("Late is violated"), "{late} on {b}: {text}");
            assert_eq!(pcode, Some(1), "{prints} on {b}: {ptext}");
            assert_eq!(qcode, Some(1), "{late} --no-trace on {b}: {v}");
            assert_eq!(v["result"], "stopped", "{late} --no-trace on {b}: {v}");
            continue;
        }
        assert_eq!(code, Some(0), "{late} on {b}: {text}");
        assert!(
            text.contains("Error: Invariant Inv is violated.")
                && text.contains("Error: Invariant Late is violated.")
                && text.contains("State 3: <Next>\nx = 2")
                && text.contains(
                    "3 states generated, 3 distinct states found, 0 states left on queue."
                ),
            "{late} on {b}: {text}"
        );
        assert_eq!(pcode, Some(0), "{prints} on {b}: {ptext}");
        // the search's own prints after the recovery read the registers it wrote
        let printed: Vec<&str> = ptext
            .lines()
            .filter(|l| l.starts_with("<<\"next\""))
            .collect();
        assert!(
            printed.ends_with(&["<<\"next\", 2, 4>>", "<<\"next\", 3, 5>>"])
                && !printed.contains(&"<<\"next\", 2, 2>>"),
            "{prints} on {b}: {ptext}"
        );
        assert_eq!(qcode, Some(12), "{late} --no-trace on {b}: {v}");
        let names: Vec<&str> = v["violations"]
            .as_array()
            .unwrap_or_else(|| panic!("{late} --no-trace on {b}: {v}"))
            .iter()
            .filter_map(|f| f["name"].as_str())
            .collect();
        assert_eq!(names, ["Inv", "Late"], "{late} --no-trace on {b}: {v}");
    }
}

/// TLC prints a trace to a successor as `TLCTrace.printTrace(s, t)`, holding `s` where it is
/// initial: it recovers `t` by running Next from `s` again, but runs Init no more. Init sets
/// register 1 to 0 and Next steps it, so TLC 2026.11.28 (`-workers 1 -continue -deadlock`)
/// recovers `x = 1` with the register at 1, leaves it at 2, and finds no successor of
/// `x = 1`: exit 0 with 2 generated and 2 distinct. A trace to `x = 2` holds no initial
/// state, so TLC runs Init again there: exit 0 with 4 generated and 4 distinct. Tier 0 once
/// ran Init for the first too, reaching a third state. Without -continue, an Init that
/// reads the register TLC's Init again would not give the same state: TLC prints the two-state
/// trace and exits 12, where tier 0 once refused. The compiled searches refuse a model that
/// writes registers past a false invariant under -continue
#[test]
fn tlc_holds_an_initial_state_it_prints_a_successor_s_trace_from() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let head = "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0 /\\ TLCSet(1, x)\n";
    for (name, bound, inv, totals) in [
        (
            "HeldInitial",
            2,
            "x # 1",
            "2 states generated, 2 distinct states found, 0 states left on queue.",
        ),
        (
            "RecoveredInitial",
            3,
            "x # 2",
            "4 states generated, 4 distinct states found, 0 states left on queue.",
        ),
    ] {
        write_spec(
            d,
            name,
            &format!(
                "---- MODULE {name} ----\n{head}Next == x < {bound} /\\ TLCGet(1) < {bound} /\\ TLCSet(1, TLCGet(1) + 1) /\\ x' = x + 1\nInv == {inv}\n====\n"
            ),
            cfg,
        );
        for b in crate::harness::active_backends(&CONTINUE) {
            let (code, text) = tlc(d, b, &["-continue", "-deadlock", name]);
            if matches!(b, "jit" | "rustc") {
                assert_eq!(code, Some(1), "{name} on {b}: {text}");
                continue;
            }
            assert_eq!(code, Some(0), "{name} on {b}: {text}");
            assert!(
                text.contains("Error: Invariant Inv is violated.") && text.contains(totals),
                "{name} on {b}: {text}"
            );
        }
    }
    let name = "HeldInitialRead";
    write_spec(
        d,
        name,
        &format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, 0)\nInit == x = TLCGet(1) /\\ TLCSet(1, TLCGet(1) + 1)\nNext == x < 1 /\\ x' = x + 1\nInv == x # 1\n====\n"
        ),
        cfg,
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let Some((code, text)) = transcript(d, b, &[name]) else {
            continue;
        };
        assert_eq!(code, Some(12), "{name} on {b}: {text}");
        assert!(
            text.contains("State 1: <Initial predicate>\nx = 0")
                && text.contains("State 2: <Next")
                && text.contains(
                    "2 states generated, 2 distinct states found, 0 states left on queue."
                ),
            "{name} on {b}: {text}"
        );
    }
}

/// The worker cannot recover x = 0. Only a pruned successor leaves the worker holding
/// both states to rebuild Next again before it notices the missing initial row
#[test]
fn a_missing_worker_initial_state_skips_the_postcondition_and_dump() {
    let dir = tempfile::tempdir().unwrap();
    for (constraint, distinct, calls) in [("", 2, 2), ("CONSTRAINT Keep", 1, 3)] {
        write_spec(
            dir.path(),
            "HeldPruned",
            r#"---- MODULE HeldPruned ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == PrintT(<<"init", TLCGet(1)>>) /\ x = TLCGet(1) /\ TLCSet(1, TLCGet(1) + 1)
Next == PrintT(<<"next", x>>) /\ x < 1 /\ x' = x + 1
Inv == x # 1
Post == PrintT(<<"POST", TLCGet(1)>>)
Keep == x # 1
===="#,
            &format!("INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n{constraint}\n"),
        );
        for b in crate::harness::active_backends(&CONTINUE) {
            let answer = transcript(
                dir.path(),
                b,
                &["-dumpTrace", "json", "out.json", "HeldPruned"],
            );
            assert!(!dir.path().join("out.json").exists(), "{b}");
            let Some((code, text)) = answer else {
                continue;
            };
            assert_eq!(code, Some(12), "{b}: {text}");
            assert!(
                text.contains(&format!(
                    "2 states generated, {distinct} distinct states found"
                )),
                "{text}"
            );
            assert!(
                text.contains("State 1: <Initial predicate>\nx = 0")
                    && text.contains("State 2: <Next>\nx = 1"),
                "{text}"
            );
            let mut expected = vec![
                r#"<<"init", 0>>"#,
                r#"<<"next", 0>>"#,
                r#"<<"next", 0>>"#,
                r#"<<"init", 1>>"#,
            ];
            if calls == 3 {
                expected.push(r#"<<"next", 0>>"#);
            }
            assert_eq!(
                text.lines()
                    .filter(|s| s.starts_with("<<"))
                    .collect::<Vec<_>>(),
                expected,
                "{text}"
            );
        }
    }
}

/// TLC recovers a trace's first state among Init's states, with no CONSTRAINT, taking the
/// first that fingerprints alike: under the SYMMETRY that is `y = a`, which the CONSTRAINT
/// pruned, so TLC 2026.11.28 prints `x = 0, y = a` and `x = 1, y = a` before the failing
/// `x = 2, y = b`, and exits 12 (0 with -continue). The compiled searches once checked only
/// the steps after the first state and printed `y = b` throughout; every backend now refuses
#[test]
fn a_first_state_tlc_recovers_as_a_pruned_twin_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let name = "InitPrunedTwin";
    write_spec(
        d,
        name,
        &format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nCONSTANTS a, b\nVARIABLES x, y\nInit == x = 0 /\\ y \\in {{a, b}}\nNext == x < 2 /\\ x' = x + 1 /\\ y' = y\nC == ~(x = 0 /\\ y = a)\nInv == x # 2\nPerms == Permutations({{a, b}})\n====\n"
        ),
        "CONSTANTS a = a\n b = b\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT C\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n",
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        for flags in [&[][..], &["-continue"]] {
            let mut args = flags.to_vec();
            args.push(name);
            let (code, text) = tlc(d, b, &args);
            assert_eq!(code, Some(1), "{name} {flags:?} on {b}: {text}");
            assert!(
                !text.contains("State 2:"),
                "{name} {flags:?} on {b}: {text}"
            );
        }
    }
}

/// TLC's -continue prints every failure's trace as it meets it, so a recovery that may fail
/// must be checked for each one, with or without a trace asked for. Under the SYMMETRY, TLC
/// 2026.11.28 recovers the pruned `x = 1, y = a` for State 2, from which the second action
/// gives nothing, and exits 1 (`Failed to recover the initial state from its fingerprint`).
/// The compiled searches once skipped the check under `--no-trace` and past
/// `--trace-limit`, and checked only the first state of a kind (`x = 0` where Inv fails at
/// `x = 0` and `x = 3`), exiting 0. Under the VIEW, TLC fails on the pruned `x = 1` and exits
/// 255; there too every backend now stops without a verdict
#[test]
fn continue_checks_every_trace_tlc_recovers_past_a_pruned_state() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let sym = |name: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nCONSTANTS a, b\nVARIABLES x, y\nInit == x = 0 /\\ y = b\nNext == \\/ x = 0 /\\ x' = 1 /\\ y' \\in {{a, b}}\n        \\/ x \\in 1..2 /\\ y = b /\\ x' = x + 1 /\\ y' = y\nC == ~(x = 1 /\\ y = a)\nInv == {inv}\nPerms == Permutations({{a, b}})\n====\n"
        )
    };
    let sym_cfg = "CONSTANTS a = a\n b = b\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT C\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
    let view = "ContinueViewQuiet";
    let cases = [
        (
            "ContinueSymmetryQuiet",
            sym("ContinueSymmetryQuiet", "x # 3"),
            sym_cfg,
        ),
        (
            "ContinueSymmetryTwice",
            sym("ContinueSymmetryTwice", "x # 0 /\\ x # 3"),
            sym_cfg,
        ),
        (
            view,
            format!(
                "---- MODULE {view} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' \\in IF x = 0 THEN 1..2 ELSE {{3}}\nInv == x # 3\nC == x # 1\nV == IF x = 1 THEN 1 \\div 0 ELSE x\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT C\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        ),
    ];
    for (name, tla, cfg) in &cases {
        let (p, c) = write_spec(d, name, tla, cfg);
        for b in crate::harness::active_backends(&CONTINUE) {
            // without -continue TLC also recovers the pruned twin and exits 1
            if *name == "ContinueSymmetryQuiet" {
                for flags in [&["--no-trace"][..], &["--trace-limit", "1"]] {
                    let extra: Vec<String> = flags.iter().map(|f| f.to_string()).collect();
                    let (code, v) = check(&p, &c, b, &extra);
                    assert_eq!(code, Some(1), "{name} {flags:?} on {b}: {v}");
                    assert_eq!(v["result"], "stopped", "{name} {flags:?} on {b}: {v}");
                    assert!(v["trace"].is_null(), "{name} {flags:?} on {b}: {v}");
                    assert!(v["runner"].is_null(), "{b}: {v}");
                }
                if b == "rustc" {
                    assert_eq!(
                        recovery_detail(&p, &c),
                        serde_json::json!({"phase":"PrefixRecovery","uncertainty":"PrunedTwin"}),
                        "{b}"
                    );
                }
            }
            for flags in [
                &["--continue"][..],
                &["--continue", "--no-trace"],
                &["--continue", "--trace-limit", "2"],
            ] {
                let extra: Vec<String> = flags.iter().map(|f| f.to_string()).collect();
                let (code, v) = check(&p, &c, b, &extra);
                assert_eq!(code, Some(1), "{name} {flags:?} on {b}: {v}");
                assert_eq!(v["result"], "stopped", "{name} {flags:?} on {b}: {v}");
            }
        }
    }
}

/// TLC's -continue prints the trace to a successor an invariant failed to evaluate on by
/// rebuilding the successor's action, here the first disjunct of `x' = 1 \/ x' = x \div 0`,
/// then raises the second's division by zero as it goes on: TLC 2026.11.28 exits 255 with 2
/// generated, 2 distinct and none left on the queue. Only the first action is rebuilt
#[test]
fn a_raised_invariant_rebuilds_only_its_own_action() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let name = "ContinueInlineRaise";
    let (p, c) = write_spec(
        d,
        name,
        &module(
            name,
            "Next == x' = 1 \\/ x' = x \\div 0",
            "IF x = 1 THEN <<1>>[2] = 1 ELSE TRUE",
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let compiled = matches!(b, "jit" | "rustc");
        for flags in [&["--continue"][..], &["--continue", "--no-trace"]] {
            let extra: Vec<String> = flags.iter().map(|f| f.to_string()).collect();
            let (code, v) = check(&p, &c, b, &extra);

            assert_eq!(code, Some(255), "{flags:?} on {b}: {v}");
        }
        let (code, v) = check(&p, &c, b, &[]);
        assert_eq!(code, Some(255), "{b}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{b}: {v}");
        if compiled {
            assert!(v["runner"].get("trace_rebuild").is_none(), "{b}: {v}");
        }
        let s = ["stats", "stopped_bfs", "compiled_bfs"]
            .into_iter()
            .map(|k| &v[k])
            .find(|s| !s.is_null())
            .unwrap_or_else(|| panic!("{b}: {v}"));
        assert_eq!(
            (&s["generated"], &s["distinct"]),
            (&2.into(), &2.into()),
            "{b}: {v}"
        );
        let (code, text) = tlc(d, b, &["-continue", name]);

        assert_eq!(code, Some(255), "{b}: {text}");
        assert!(
            text.contains("Error: Evaluating invariant Inv failed.")
                && text.contains("State 2: <Next>\nx = 1")
                && text.contains(
                    "2 states generated, 2 distinct states found, 0 states left on queue."
                ),
            "{b}: {text}"
        );
    }
}

/// TLC's -continue prints a deadlock's trace as it meets it, recovering its states from their
/// fingerprints, and an error doing so is printed after the trace's first state: under the
/// VIEW, the pruned `x = 1` raises V's division by zero, and with `-maxSetSize 4` the first
/// step's eight successors pass the cap. TLC 2026.11.28 exits 11 either way, with an
/// incomplete trace. Tier 0 once printed the whole trace under -continue, which it refuses
/// without; every backend now stops without a verdict
#[test]
fn continue_checks_a_deadlock_s_trace_recovery() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cases: [(&str, &str, &str, &[&str]); 2] = [
        (
            "ContinueDeadlockView",
            "---- MODULE ContinueDeadlockView ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' \\in IF x = 0 THEN 1..2 ELSE IF x = 2 THEN {3} ELSE {}\nC == x # 1\nV == IF x = 1 THEN 1 \\div 0 ELSE x\n====\n",
            "INIT Init\nNEXT Next\nCONSTRAINT C\nVIEW V\n",
            &[],
        ),
        (
            "ContinueDeadlockWide",
            "---- MODULE ContinueDeadlockWide ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' \\in IF x = 0 THEN 1..8 ELSE IF x = 8 THEN {9} ELSE {}\n====\n",
            "INIT Init\nNEXT Next\n",
            &["-maxSetSize", "4"],
        ),
    ];
    for (name, tla, cfg, flags) in cases {
        write_spec(d, name, tla, cfg);
        for b in crate::harness::active_backends(&CONTINUE) {
            let mut args = vec!["-continue"];
            args.extend_from_slice(flags);
            args.push(name);
            let (code, text) = tlc(d, b, &args);
            assert_eq!(code, Some(1), "{name} on {b}: {text}");
            assert!(!text.contains("State 3:"), "{name} on {b}: {text}");
        }
    }
}

/// TLC recovers the trace before expanding x = 2, at the original levels
#[test]
fn the_last_step_s_rebuild_reads_its_level_and_repeats_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nINVARIANT Late\nCHECK_DEADLOCK FALSE\n";
    let head = "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n";
    let level = "RebuildLevel";
    write_spec(
        d,
        level,
        &format!(
            "---- MODULE {level} ----\n{head}Next == x < 3 /\\ (IF x = 1 /\\ TLCGet(\"level\") > 2 THEN 1 \\div 0 = 0 ELSE TRUE) /\\ x' = x + 1\nInv == x # 2\nLate == x # 3\n====\n"
        ),
        cfg,
    );
    let prints = "RebuildPrints";
    write_spec(
        d,
        prints,
        &format!(
            "---- MODULE {prints} ----\n{head}Next == x < 3 /\\ PrintT(<<\"next\", x, TLCGet(\"level\")>>) /\\ x' = x + 1\nInv == x # 2\nLate == TRUE\n====\n"
        ),
        cfg,
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let (code, text) = tlc(d, b, &["-continue", level]);
        if forced(b) {
            for (code, text) in [(code, text), tlc(d, b, &["-continue", prints])] {
                assert_eq!(code, Some(1), "{b}: {text}");
                assert!(
                    text.contains(CONTINUED_EFFECTS) && !text.contains("states generated"),
                    "{b}: {text}"
                );
            }
            continue;
        }
        assert_eq!(code, Some(0), "{level} on {b}: {text}");
        assert!(
            text.contains("Error: Invariant Inv is violated.")
                && text.contains("Error: Invariant Late is violated.")
                && text.contains(
                    "4 states generated, 4 distinct states found, 0 states left on queue."
                ),
            "{level} on {b}: {text}"
        );
        let (code, text) = tlc(d, b, &["-continue", prints]);
        assert_eq!(code, Some(0), "{prints} on {b}: {text}");
        let printed: Vec<&str> = text
            .lines()
            .filter(|l| l.starts_with("<<\"next\""))
            .collect();
        assert_eq!(
            printed,
            [
                "<<\"next\", 0, 1>>",
                "<<\"next\", 1, 2>>",
                "<<\"next\", 0, 1>>",
                "<<\"next\", 1, 2>>",
                "<<\"next\", 2, 3>>"
            ],
            "{prints} on {b}: {text}"
        );
    }
}

/// TLC reads a trace state's fingerprint from its trace file, evaluating no VIEW for it, and
/// keys each state it generates recovering one only once it built the action's states, so a
/// VIEW that writes a register writes in another order in the interpreter's recovery, whose
/// writes -continue keeps. TLC 2026.11.28 (`-workers 1 -continue`) exits 0 with Inv and Late
/// both violated; tier 0 now refuses rather than search on from registers TLC's do not hold,
/// and the compiled models refuse a VIEW that reads registers
#[test]
fn continue_refuses_a_view_that_writes_registers_past_a_recovery() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let name = "ContinueViewWrites";
    write_spec(
        d,
        name,
        &format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, 0)\nInit == x = 0\nNext == x < 4 /\\ x' = x + 1\nInv == x # 2\nLate == x = 4 => TLCGet(1) < 6\nV == IF TLCSet(1, TLCGet(1) + 1) THEN x ELSE x\n====\n"
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nINVARIANT Late\nVIEW V\nCHECK_DEADLOCK FALSE\n",
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let (code, text) = tlc(d, b, &["-continue", name]);
        assert_eq!(code, Some(1), "{b}: {text}");
        assert!(!text.contains("states left on queue"), "{b}: {text}");
    }
}

/// TLC compares the last successor by value even when admission listed a lazy set
#[test]
fn held_successor_lists_lazy_sets_for_equality() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    for (name, set) in [
        ("HeldPower", "SUBSET {1, 2}"),
        ("HeldFunctions", "[{1, 2} -> {0, 1}]"),
        ("HeldProduct", r"{1, 2} \X {3}"),
    ] {
        write_spec(
            d,
            name,
            &format!(
                "---- MODULE {name} ----\nVARIABLE x\nInit == x = {{}}\nNext == x = {{}} /\\ x' = {set}\nInv == x = {{}}\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for b in ["interp", AUTO_COLD] {
            let (code, text) = tlc(d, b, &[name]);
            assert_eq!(code, Some(12), "{name} on {b}: {text}");
            assert!(
                text.contains("Error: Invariant Inv is violated."),
                "{name} on {b}: {text}"
            );
            assert_two_states(&text);
        }
    }
}

fn assert_two_states(text: &str) {
    assert!(
        text.contains("State 1:") && text.contains("State 2:") && !text.contains("State 3:"),
        "{text}"
    );
    assert!(
        text.contains("2 states generated, 2 distinct states found, 0 states left on queue."),
        "{text}"
    );
}

/// TLC prints both states because the division in Next belongs to a later action.
/// The action indices suffice even when startup draws prevent an independent walk
#[test]
fn exact_actions_need_no_second_startup_draw() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    for (name, startup) in [
        ("ConfirmTrace", ""),
        ("DrawTrace", "ASSUME RandomElement({0}) = 0"),
    ] {
        write_spec(
            d,
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{startup}\nInit == x = 0\nNext == x' = 1 \\/ x' = x \\div 0\nInv == x = 1 => (1 \\div 0 = 0)\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        let backends: &[&str] = if startup.is_empty() {
            &CONTINUE
        } else {
            &["jit", "rustc"]
        };
        for b in crate::harness::active_backends(backends) {
            let (code, text) = tlc(d, b, &[name]);
            assert_eq!(code, Some(255), "{b}: {text}");
            assert!(
                text.contains("Error: Evaluating invariant Inv failed."),
                "{b}: {text}"
            );
            assert_two_states(&text);
        }
    }
}

fn java_tlc(dir: &std::path::Path, name: &str, continued: bool, exit: i32) -> Option<String> {
    let jar = crate::harness::repo().join("tools/tla2tools.jar");
    if !jar.is_file() {
        return None;
    }
    let mut cmd = std::process::Command::new("java");
    cmd.current_dir(dir)
        .arg("-cp")
        .arg(jar)
        .args(["tlc2.TLC", "-workers", "1", "-fp", "0"]);
    if continued {
        cmd.arg("-continue");
    }
    let output = cmd.arg(name).output().expect("Java TLC");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(exit), "{text}");
    Some(text)
}

#[test]
fn recovery_reads_the_initial_register_again() {
    let dir = tempfile::tempdir().unwrap();
    write_spec(
        dir.path(),
        "InitRead",
        r#"---- MODULE InitRead ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == x = TLCGet(1)
Next == x < 2 /\ x' = x + 1
Inv == x # 2
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let check_trace = |text: &str| {
        let states: Vec<_> = text.lines().filter(|l| l.starts_with("x = ")).collect();
        assert_eq!(states, ["x = 0", "x = 1", "x = 2"], "{text}");
        assert!(
            text.contains("3 states generated, 3 distinct states found, 0 states left on queue."),
            "{text}"
        );
    };
    if let Some(text) = java_tlc(dir.path(), "InitRead", false, 12) {
        check_trace(&text);
    }
    let (code, text) = tlc(dir.path(), "interp", &["InitRead"]);
    assert_eq!(code, Some(12), "{text}");
    check_trace(&text);
}

#[test]
fn register_reads_use_the_worker_state_during_recovery() {
    let dir = tempfile::tempdir().unwrap();
    for (name, initial, next) in [("I2", "x", 0), ("I2b", "1", 1)] {
        let (p, c) = write_spec(
            dir.path(),
            name,
            &format!(
                r#"---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, {initial})
Next == x < 1 /\ TLCGet(1) = {next} /\ TLCSet(1, {next} + 1) /\ x' = x + 1
Inv == x # 1
====
"#
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        if let Some(text) = java_tlc(dir.path(), name, false, 12) {
            assert!(
                text.contains("NullPointerException")
                    && text.contains("2 states generated, 2 distinct states found")
                    && !text.contains("State 2:"),
                "{text}"
            );
        }
        for b in crate::harness::active_backends(&CONTINUE) {
            if let Some((code, text)) = transcript(dir.path(), b, &[name]) {
                assert_eq!(code, Some(12), "{name} {b}: {text}");
                assert_eq!(
                    text.lines()
                        .filter(|l| l.starts_with("x = "))
                        .collect::<Vec<_>>(),
                    ["x = 0"],
                    "{b}: {text}"
                );
            }
            for flags in [vec![], vec!["--no-trace".into()]] {
                let (code, v) = check(&p, &c, b, &flags);
                if forced(b) {
                    Decline::Effects.assert(b, code, &v);
                    continue;
                }
                assert_eq!(code, Some(12), "{name} {b}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{v}");
                assert_eq!(v["trace"].is_null(), !flags.is_empty(), "{v}");
            }
        }
    }
}

#[test]
fn a_pruned_symmetry_twin_stops_recovery_under_every_display() {
    let dir = tempfile::tempdir().unwrap();
    let (p, c) = write_spec(
        dir.path(),
        "SymRec",
        r#"---- MODULE SymRec ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES x, y
Init == x = 0 /\ y = b
Next == \/ x = 0 /\ x' = 1 /\ y' \in {a, b}
        \/ x \in 1..2 /\ y = b /\ x' = x + 1 /\ y' = y
C == ~(x = 1 /\ y = a)
Inv == x # 3
Perms == Permutations({a, b})
====
"#,
        "CONSTANTS a = a\n b = b\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT C\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n",
    );
    for continued in [false, true] {
        if let Some(text) = java_tlc(dir.path(), "SymRec", continued, 1) {
            assert!(
                text.contains("Failed to recover")
                    && text.contains("y = a")
                    && !text.contains("State 3:"),
                "{text}"
            );
        }
        for b in crate::harness::active_backends(&CONTINUE) {
            for storage in crate::support::modes(dir.path(), b) {
                for display in [&["--no-trace"][..], &["--trace-limit", "1"]] {
                    let mut flags = storage.clone();
                    flags.extend(display.iter().map(|v| v.to_string()));
                    if continued {
                        flags.push("--continue".into());
                    }
                    let (code, v) = check(&p, &c, b, &flags);
                    assert_eq!(code, Some(1), "{b} {flags:?}: {v}");
                    assert_eq!(v["result"], "stopped", "{b} {flags:?}: {v}");
                    assert!(v["trace"].is_null(), "{v}");
                }
            }
        }
    }
}
#[test]
fn hidden_continued_traces_keep_the_violation_and_totals() {
    let dir = tempfile::tempdir().unwrap();
    let name = "ContinueHidden";
    let (p, c) = write_spec(
        dir.path(),
        name,
        &module(name, "Next == x < 2 /\\ x' = x + 1", "x # 2"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    if let Some(text) = java_tlc(dir.path(), name, true, 0) {
        assert!(
            text.contains("Invariant Inv is violated")
                && text.contains("State 3:")
                && text.contains("3 states generated, 3 distinct states found"),
            "{text}"
        );
    }
    for backend in crate::harness::active_backends(&CONTINUE) {
        for display in [&["--no-trace"][..], &["--trace-limit", "1"]] {
            let mut flags = vec!["--continue".to_string()];
            flags.extend(display.iter().map(|s| s.to_string()));
            let (code, v) = check(&p, &c, backend, &flags);
            assert_eq!(code, Some(12), "{backend} {flags:?}: {v}");
            assert_eq!(v["stats"]["generated"], 3, "{v}");
            assert_eq!(v["stats"]["distinct"], 3, "{v}");
            let violations = v["violations"].as_array().unwrap();
            assert_eq!(violations.len(), 1, "{v}");
            assert_eq!(violations[0]["kind"], "invariant", "{v}");
            assert!(violations[0]["trace"].is_null(), "{v}");
        }
    }
}

#[test]
fn hidden_traces_use_exact_actions_in_every_store() {
    let dir = tempfile::tempdir().unwrap();
    let name = "VerifyReplay";
    let (p, c) = write_spec(
        dir.path(),
        name,
        &module(
            name,
            "Next == x' = 1 \\/ x' = x \\div 0",
            "IF x = 1 THEN <<1>>[2] = 1 ELSE TRUE",
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    if let Some(text) = java_tlc(dir.path(), name, false, 255) {
        assert_two_states(&text);
    }
    for storage in crate::support::modes(dir.path(), "verify") {
        for display in [&["--no-trace"][..], &["--trace-limit", "1"]] {
            let mut flags = storage.clone();
            flags.extend(display.iter().map(|s| s.to_string()));
            let (code, v) = check(&p, &c, "jit", &flags);
            assert!(
                v["trace"].is_null() && v["runner"].get("verification_trace").is_none(),
                "{v}"
            );
            assert_eq!(code, Some(255), "{flags:?}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{v}");
            let totals = ["stats", "stopped_bfs", "compiled_bfs"]
                .into_iter()
                .map(|key| &v[key])
                .find(|v| !v.is_null())
                .expect("stop totals");
            assert_eq!(
                (&totals["generated"], &totals["distinct"]),
                (&2.into(), &2.into()),
                "{v}"
            );
        }
    }
}

#[test]
fn recovery_prints_and_register_writes_survive_hidden_traces() {
    let dir = tempfile::tempdir().unwrap();
    let name = "RecoverPrint";
    let (p, c) = write_spec(
        dir.path(),
        name,
        r#"---- MODULE RecoverPrint ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == x = 0
Next == x < 4 /\ PrintT(<<"next", x, TLCGet(1)>>) /\ TLCSet(1, TLCGet(1) + 1) /\ x' = x + 1
Inv == x # 2
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let stopped = [0, 1, 0, 1, 0, 1]
        .into_iter()
        .enumerate()
        .map(|(register, x)| format!("<<\"next\", {x}, {register}>>"))
        .collect::<Vec<_>>();
    let expected = [0, 1, 0, 1, 2, 3]
        .into_iter()
        .enumerate()
        .map(|(register, x)| format!("<<\"next\", {x}, {register}>>"))
        .collect::<Vec<_>>();
    if let Some(text) = java_tlc(dir.path(), name, false, 12) {
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("<<\"next\""))
                .collect::<Vec<_>>(),
            stopped,
            "{text}"
        );
    }
    for backend in crate::harness::active_backends(&CONTINUE) {
        for display in [&[][..], &["--no-trace"], &["--trace-limit", "1"]] {
            let mut flags = vec!["--threads".into(), "1".into()];
            flags.extend(display.iter().map(|s| s.to_string()));
            let (code, v) = check(&p, &c, backend, &flags);
            if forced(backend) {
                Decline::Effects.assert(backend, code, &v);
                continue;
            }
            assert_eq!(code, Some(12), "{backend}: {v}");
            assert_eq!(v["prints"], serde_json::json!(stopped), "{v}");
            let totals = v["stopped_bfs"]
                .as_object()
                .or_else(|| v["compiled_bfs"].as_object())
                .expect("search totals");
            assert_eq!(totals["generated"], 3, "{v}");
            assert_eq!(totals["distinct"], 3, "{v}");
        }
    }
    if let Some(text) = java_tlc(dir.path(), name, true, 0) {
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("<<\"next\""))
                .collect::<Vec<_>>(),
            expected
        );
    }
    for display in [&[][..], &["--no-trace"], &["--trace-limit", "1"]] {
        let mut flags = ["--continue", "--threads", "1"].map(String::from).to_vec();
        flags.extend(display.iter().map(|s| s.to_string()));
        let (code, v) = check(&p, &c, "interp", &flags);
        assert_eq!(code, Some(12), "{v}");
        assert_eq!(v["prints"], serde_json::json!(expected), "{v}");
        assert_eq!(v["stats"]["generated"], 5, "{v}");
        assert_eq!(v["stats"]["distinct"], 5, "{v}");
    }
}

#[test]
fn liveness_atom_error_recovers_the_expanded_state() {
    let dir = tempfile::tempdir().unwrap();
    let name = "LiveDepth";
    write_spec(
        dir.path(),
        name,
        r#"---- MODULE LiveDepth ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
StepProp == []<><<x = 1 /\ x' = 2 /\ (1 \div (x - 1) = 0)>>_x
====
"#,
        "SPECIFICATION Spec\nPROPERTY StepProp\n",
    );
    let verify = |text: &str| {
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("x = "))
                .collect::<Vec<_>>(),
            ["x = 0", "x = 1"],
            "{text}"
        );
        assert!(
            text.contains("3 states generated, 3 distinct states found, 1 states left on queue."),
            "{text}"
        );
    };
    if let Some(text) = java_tlc(dir.path(), name, false, 255) {
        verify(&text);
    }
    let (exit, text) = tlc(dir.path(), "interp", &[name]);
    assert_eq!(exit, Some(255), "{text}");
    verify(&text);
}

#[test]
fn random_init_replays_the_same_draw() {
    let dir = tempfile::tempdir().unwrap();
    let name = "DrawInit";
    write_spec(
        dir.path(),
        name,
        r#"---- MODULE DrawInit ----
EXTENDS Naturals, Randomization
VARIABLES x, y
Init == x = 0 /\ y = RandomSubset(1, 1..10000)
Next == x < 2 /\ x' = x + 1 /\ UNCHANGED y
Inv == x # 2
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let verify = |text: &str| {
        let draws: Vec<_> = text
            .lines()
            .filter_map(|l| l.strip_prefix("/\\ y = "))
            .collect();
        assert_eq!(draws.len(), 3, "{text}");
        assert!(draws.iter().all(|d| *d == draws[0]), "{text}");
        assert!(
            text.contains("3 states generated, 3 distinct states found"),
            "{text}"
        );
    };
    if let Some(text) = java_tlc(dir.path(), name, false, 12) {
        verify(&text);
    }
    let (exit, text) = tlc(dir.path(), "interp", &[name]);
    assert_eq!(exit, Some(12), "{text}");
    verify(&text);
}

#[test]
fn recovery_repeats_init_and_next_through_a_pruned_tail() {
    let dir = tempfile::tempdir().unwrap();
    let (p, c) = write_spec(
        dir.path(),
        "PrunedPrint",
        r#"---- MODULE PrunedPrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == PrintT("init") /\ x = 0
Next == PrintT(<<"next", x>>) /\ x' = x + 1
Inv == x # 2
Keep == x < 2
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in crate::harness::active_backends(&CONTINUE) {
        let (code, v) = check(&p, &c, backend, &["--threads".into(), "1".into()]);
        if forced(backend) {
            Decline::Effects.assert(backend, code, &v);
            continue;
        }
        let pass = [r#""init""#, r#"<<"next", 0>>"#, r#"<<"next", 1>>"#].repeat(3);
        let answer = Answer::new(12, (2, 3, 2))
            .prints(&pass)
            .trace(&["x = 0", "x = 1", "x = 2"]);
        answer.assert(backend, code, &v);
    }
}

/// A check writes the register after each successor. TLC uses the last value when
/// it tries to recover x = 1, so the worker cannot reproduce the first transition
#[test]
fn a_check_write_changes_the_path_of_a_read_only_next() {
    let dir = tempfile::tempdir().unwrap();
    let (p, c) = write_spec(
        dir.path(),
        "CheckWrite",
        r"---- MODULE CheckWrite ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == x = 0
Next == x' = x + 1 + TLCGet(1)
Count == TLCSet(1, TLCGet(1) + 1)
Small == x < 3
====
",
        "INIT Init\nNEXT Next\nACTION_CONSTRAINT Count\nINVARIANT Small\n",
    );
    if let Some(text) = java_tlc(dir.path(), "CheckWrite", false, 1) {
        assert_eq!(
            text.lines().filter(|l| l.starts_with("State 1:")).count(),
            1,
            "{text}"
        );
        assert!(!text.contains("State 2:"), "{text}");
    }
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = check(&p, &c, backend, &["--threads".into(), "1".into()]);
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{v}");
        assert!(v["trace"].is_null() && v["violation"].is_null(), "{v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
    }
}

/// TLC stops both recovery walks at the Assert, before the fourth print. Each case lists what
/// TLC prints, then what the check prints: TLC prints again as it expands the stopped state to
/// rebuild the call stack, which is diagnostic, so the check prints each of those once
#[test]
fn recovery_never_prints_past_a_raised_slot() {
    // TLC builds the whole action before a diagnostic check, but rebuilds
    // even an incomplete last state without a diagnostic check
    for (body, cfg, exit, tlc, generated) in [
        (
            r#"VARIABLE x
Next == x = 0 /\ x' \in {1, 2, 3} /\ PrintT(<<"n", x'>>)
Con == PrintT(<<"con", x>>) /\ Assert(x # 2, "c")
Init == x = 0"#,
            "CONSTRAINT Con",
            14,
            "con0 n1 con1 n2 con2 n1 n2 n3 n1 n2 n3 con1 con2",
            3,
        ),
        (
            r#"VARIABLE x
Init == x = 0
Next == x = 0 /\ \E i \in {x + 1, x + 2} : x' = 10 \div (2 - i)
Con == PrintT(<<"con", x>>)"#,
            "CONSTRAINT Con",
            255,
            "con0 con10",
            2,
        ),
        (
            r#"VARIABLES x, y
Init == x = 0 /\ y = 0
A == x = 0 /\ PrintT("a") /\ x' = 1 /\ y' = 1
B == x = 0 /\ PrintT("b") /\ x' = 2
Next == A \/ B"#,
            "",
            75,
            "a b a b",
            3,
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let module =
            format!("---- MODULE DiagnosticOrder ----\nEXTENDS Naturals, TLC\n{body}\n====\n");
        let cfg = format!("INIT Init\nNEXT Next\n{cfg}\n");
        let (p, c) = write_spec(dir.path(), "DiagnosticOrder", &module, &cfg);
        let lines = |text: &str| {
            text.split_whitespace()
                .map(|s| match s.find(|c: char| c.is_ascii_digit()) {
                    Some(i) => format!(r#"<<"{}", {}>>"#, &s[..i], &s[i..]),
                    None => format!(r#""{s}""#),
                })
                .collect::<Vec<_>>()
        };
        let prints = lines(tlc);
        if let Some(text) = java_tlc(dir.path(), "DiagnosticOrder", false, exit) {
            assert_eq!(
                text.lines()
                    .filter(|l| l.starts_with("<<") || matches!(*l, "\"a\"" | "\"b\""))
                    .collect::<Vec<_>>(),
                prints,
                "{text}"
            );
        }
        for backend in crate::harness::active_backends(&["jit", "rustc", "interp", AUTO_COLD]) {
            let (code, v) = check(&p, &c, backend, &[]);
            if matches!(backend, "jit" | "rustc") {
                assert_eq!(code, Some(1), "{backend}: {v}");
                assert_eq!(v["result"], "stopped", "{v}");
                assert_eq!(v["prints"], serde_json::json!([]), "{v}");
                assert!(v["trace"].is_null() && v["stats"].is_null(), "{v}");
            } else {
                assert_eq!(code, Some(exit), "{backend}: {v}");
                assert_eq!(v["prints"], serde_json::json!(prints), "{v}");
                assert_eq!(v["stopped_bfs"]["generated"], generated, "{v}");
                assert_eq!(v["stopped_bfs"]["distinct"], 2, "{v}");
                assert_eq!(v["stopped_bfs"]["queue"], 1, "{v}");
                assert_eq!(v["trace"][0]["vars"]["x"], 0, "{v}");
                if exit != 255 {
                    assert_eq!(v["trace"][1]["vars"]["x"], 2, "{v}");
                }
                if exit == 75 {
                    assert_eq!(v["trace"][1]["tla"]["y"], "null", "{v}");
                }
            }
        }
    }
    // the trace walks increment the register, so the same failing slot follows a
    // different successor. TLC adds it to the queue during the diagnostic pass
    let write = r"TLCSet(1, TLCGet(1) + 1) /\ ";
    for (init, next, inv) in [
        (write, "", ""),
        ("", write, ""),
        ("", write, "INVARIANT Inv\n"),
    ] {
        let changed = format!(
            r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == {init}x = 0
A == x = 0 /\ {next}x' = 1
G1 == x = 1 /\ TLCGet(1) = 1 /\ x' = 2
G2 == x = 1 /\ TLCGet(1) > 1 /\ x' = 3
D == x = 1 /\ Assert(FALSE, "stop") /\ x' = x
Next == A \/ G1 \/ G2 \/ D
Inv == PrintT(<<"inv", x>>)
====
"#
        );
        let dir = tempfile::tempdir().unwrap();
        let cfg = format!("INIT Init\nNEXT Next\n{inv}");
        write_spec(dir.path(), "M", &changed, &cfg);
        if let Some(text) = java_tlc(dir.path(), "M", false, 14) {
            assert!(
                text.contains(
                    "3 states generated, 4 distinct states found, 2 states left on queue"
                ),
                "{text}"
            );
            assert_eq!(text.contains(r#"<<"inv", 3>>"#), !inv.is_empty(), "{text}");
        }
        for backend in crate::harness::active_backends(&["jit", "rustc", "interp", AUTO_COLD]) {
            for (mode, (code, v)) in crate::support::check_modes(&changed, &cfg, &[], backend) {
                if matches!(backend, "interp" | AUTO_COLD) {
                    assert_eq!(code, Some(14), "{mode}: {v}");
                    assert_eq!(crate::support::stopped_counts(&v), (4, 3, 3), "{v}");
                    assert_eq!(v["stopped_bfs"]["queue"], 2, "{v}");
                    assert_eq!(v["trace"][1]["vars"]["x"], 1, "{v}");
                    assert_eq!(
                        v["prints"].as_array().unwrap().len(),
                        if inv.is_empty() { 0 } else { 4 },
                        "{v}"
                    );
                    continue;
                }
                assert_eq!(code, Some(1), "{mode}: {v}");
                assert_eq!(v["result"], "stopped", "{mode}: {v}");
                assert!(v["stats"].is_null() && v["trace"].is_null(), "{mode}: {v}");
            }
        }
    }
    // the failing successor is seen, but a later one can change the queue and print
    for (domain, extra) in [("{1}", false), ("{1, 2}", true)] {
        let dir = tempfile::tempdir().unwrap();
        let (p, c) = write_spec(
            dir.path(),
            "ReplaySeen",
            &format!(
                r#"---- MODULE ReplaySeen ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' \in {domain}
Inv == PrintT(x) /\ Assert(x # 1, "boom")
====
"#
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        if let Some(text) = java_tlc(dir.path(), "ReplaySeen", false, 76) {
            assert_eq!(text.lines().any(|line| line == "2"), extra, "{text}");
        }
        for backend in crate::harness::active_backends(&["jit", "rustc", "interp", AUTO_COLD]) {
            let (code, v) = check(&p, &c, backend, &[]);
            if forced(backend) {
                Decline::Effects.assert(backend, code, &v);
            } else if extra {
                assert_eq!(code, Some(76), "{backend}: {v}");
                assert_eq!(v["prints"], serde_json::json!(["0", "1", "2"]), "{v}");
                assert_eq!(crate::support::stopped_counts(&v), (3, 2, 2), "{v}");
                assert_eq!(v["stopped_bfs"]["queue"], 1, "{v}");
                assert_eq!(v["trace"][1]["vars"]["x"], 1, "{v}");
            } else {
                assert_eq!(code, Some(76), "{backend}: {v}");
                assert_eq!(v["prints"], serde_json::json!(["0", "1"]), "{v}");
                assert_eq!(v["trace"][1]["vars"]["x"], 1, "{v}");
                assert_eq!(crate::support::stop_totals(&v)["distinct"], 2, "{v}");
            }
        }
    }
    let dir = tempfile::tempdir().unwrap();
    let (p, c) = write_spec(
        dir.path(),
        "DiagnosticCon",
        r#"---- MODULE DiagnosticCon ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Con == PrintT(x) /\ Assert(x = 0, "stop")
====
"#,
        "INIT Init\nNEXT Next\nCONSTRAINT Con\n",
    );
    for backend in crate::harness::active_backends(&CONTINUE) {
        let (code, v) = check(&p, &c, backend, &[]);
        if forced(backend) {
            Decline::Effects.assert(backend, code, &v);
            continue;
        }
        assert_eq!(code, Some(14), "{backend}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["0", "1", "1"]), "{v}");
        assert_eq!(crate::support::stopped_counts(&v), (1, 2, 1), "{v}");
        assert_eq!(v["trace"][1]["vars"]["x"], 1, "{v}");
    }
    // TLC's diagnostic expansion evaluates constraints even on already seen successors
    for (first, expected) in [
        ("TRUE", &["con0", "con1", "con1"][..]),
        (
            r#"PrintT(<<"a", x>>)"#,
            &["con0", "a0", "con1", "a0", "con1"][..],
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let module = format!(
            r#"---- MODULE ReplayCon ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
A == {first} /\ x' = x + 1
B == Assert(x # 0, "stop") /\ x' = x + 10
Next == A \/ B
Con == PrintT(<<"con", x>>)
====
"#
        );
        let (p, c) = write_spec(
            dir.path(),
            "ReplayCon",
            &module,
            "INIT Init\nNEXT Next\nCONSTRAINT Con\n",
        );
        let prints = expected
            .iter()
            .map(|s| format!(r#"<<"{}", {}>>"#, &s[..s.len() - 1], &s[s.len() - 1..]))
            .collect::<Vec<_>>();
        if let Some(text) = java_tlc(dir.path(), "ReplayCon", false, 14) {
            assert_eq!(
                text.lines()
                    .filter(|l| l.starts_with("<<"))
                    .collect::<Vec<_>>(),
                prints
            );
        }
        for backend in crate::harness::active_backends(&["jit", "rustc", "interp", AUTO_COLD]) {
            let (code, v) = check(&p, &c, backend, &[]);
            if forced(backend) {
                Decline::Effects.assert(backend, code, &v);
            } else {
                assert_eq!(code, Some(14), "{backend}: {v}");
                assert_eq!(v["prints"], serde_json::json!(prints), "{backend}: {v}");
            }
            let Some((code, text)) = transcript(dir.path(), backend, &["ReplayCon"]) else {
                continue;
            };
            assert_eq!(code, Some(14), "{backend}: {text}");
            let (worker, replay) = text
                .split_once("State 1:")
                .unwrap_or_else(|| panic!("{text}"));
            let lines = |s: &str| {
                s.lines()
                    .filter(|line| line.starts_with("<<"))
                    .map(str::to_owned)
                    .collect::<Vec<_>>()
            };
            let suffix = if first == "TRUE" { 1 } else { 2 };
            assert_eq!(
                lines(worker),
                prints[..prints.len() - suffix],
                "{backend}: {text}"
            );
            assert_eq!(
                lines(replay),
                prints[prints.len() - suffix..],
                "{backend}: {text}"
            );
        }
    }
    for (check_kind, exit) in [("INVARIANT", 76), ("CONSTRAINT", 14)] {
        let dir = tempfile::tempdir().unwrap();
        let (p, c) = write_spec(
            dir.path(),
            "ReplayCheck",
            r#"---- MODULE ReplayCheck ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \/ (PrintT(<<"a", x>>) /\ x' = x + 1)
        \/ (PrintT(<<"b", x>>) /\ x' = x + 10)
Valid == IF x = 1 THEN Assert(FALSE, "boom") ELSE TRUE
====
"#,
            &format!("INIT Init\nNEXT Next\n{check_kind} Valid\n"),
        );
        if let Some(text) = java_tlc(dir.path(), "ReplayCheck", false, exit) {
            assert_eq!(text.matches(r#"<<"a", 0>>"#).count(), 3);
            assert_eq!(
                text.matches(r#"<<"b", 0>>"#).count(),
                usize::from(check_kind == "INVARIANT")
            );
        }
        for backend in crate::harness::active_backends(&["jit", "rustc", "interp", AUTO_COLD]) {
            let (code, v) = check(&p, &c, backend, &[]);
            if !forced(backend) {
                assert_eq!(code, Some(exit), "{backend}: {v}");
                let mut prints = vec![r#"<<"a", 0>>"#; 3];
                let (distinct, depth, queue) = if check_kind == "INVARIANT" {
                    prints.push(r#"<<"b", 0>>"#);
                    (3, 2, 1)
                } else {
                    (1, 1, 0)
                };
                assert_eq!(v["prints"], serde_json::json!(prints), "{v}");
                assert_eq!(
                    crate::support::stopped_counts(&v),
                    (distinct, 2, depth),
                    "{v}"
                );
                assert_eq!(crate::support::stop_totals(&v)["queue"], queue, "{v}");
                assert_eq!(v["trace"][1]["vars"]["x"], 1, "{v}");
                continue;
            }
            Decline::Effects.assert(backend, code, &v);
        }
    }
    // under -continue the call-stack pass can skip a seen invariant but not a constraint
    for (kind, steps) in [
        ("INVARIANT", [0, 1, 0, 1, 0, 1, 1]),
        ("CONSTRAINT", [0, 1, 0, 1, 1, 0, 1]),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let (p, c) = write_spec(
            dir.path(),
            "ReplayLater",
            r#"---- MODULE ReplayLater ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == PrintT(<<"n", x>>) /\ x' = x + 1
Valid == IF x = 2 THEN Assert(FALSE, "boom") ELSE TRUE
====
"#,
            &format!("INIT Init\nNEXT Next\n{kind} Valid\n"),
        );
        if let Some(text) = java_tlc(dir.path(), "ReplayLater", true, 14) {
            assert_eq!(
                text.lines()
                    .filter(|l| l.starts_with("<<"))
                    .collect::<Vec<_>>(),
                steps.map(|x| format!(r#"<<"n", {x}>>"#))
            );
        }
        for backend in crate::harness::active_backends(&["jit", "rustc", "interp", AUTO_COLD]) {
            let (code, v) = check(&p, &c, backend, &["--continue".into()]);
            if forced(backend) {
                crate::startup_checks::assert_unsupported(code, &v, CONTINUED_EFFECTS, &[]);
                continue;
            }
            assert_eq!(code, Some(14), "{kind} {backend}: {v}");
            let prints = steps.map(|x| format!(r#"<<"n", {x}>>"#));
            assert_eq!(v["prints"], serde_json::json!(prints), "{v}");
            let totals = if v["stopped_bfs"].is_null() {
                &v["compiled_bfs"]
            } else {
                &v["stopped_bfs"]
            };
            assert_eq!(totals["generated"], 3, "{v}");
            assert_eq!(
                totals["distinct"],
                if kind == "CONSTRAINT" { 2 } else { 3 },
                "{v}"
            );
            assert_eq!(totals["queue"], 0, "{v}");
            assert_eq!(v["trace"][2]["vars"]["x"], 2, "{v}");
        }
    }
    // a failed expansion with no successors also takes the worker's deadlock walk
    let dir = tempfile::tempdir().unwrap();
    for (deadlock, steps) in [(true, &[0, 1, 0, 0, 1][..]), (false, &[0, 1, 0, 1][..])] {
        let name = "RuntimeErrorPrint";
        let (p, c) = write_spec(
            dir.path(),
            name,
            include_str!("../../specs/regress/RuntimeErrorPrint.tla"),
            if deadlock {
                "INIT Init\nNEXT Next\n"
            } else {
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"
            },
        );
        let prints = steps
            .iter()
            .map(|x| format!("<<\"n\", {x}>>"))
            .collect::<Vec<_>>();
        if let Some(text) = java_tlc(dir.path(), name, false, 14) {
            assert_eq!(
                text.lines()
                    .filter(|l| l.starts_with("<<"))
                    .collect::<Vec<_>>(),
                prints
            );
        }
        // a deadlock supersedes the error only under -continue. Otherwise the
        // diagnostic expansion raises again and prints its own trace
        let (exit, repeated) = if deadlock {
            (11, [0, 1, 0, 0, 0])
        } else {
            (14, [0, 1, 0, 1, 0])
        };
        let repeated = repeated.map(|x| format!(r#"<<"n", {x}>>"#));
        if let Some(text) = java_tlc(dir.path(), name, true, exit) {
            assert_eq!(
                text.lines()
                    .filter(|l| l.starts_with("<<"))
                    .collect::<Vec<_>>(),
                repeated
            );
        }
        for backend in crate::harness::active_backends(&["jit", "rustc", "interp", AUTO_COLD]) {
            let (code, v) = check(&p, &c, backend, &["--continue".into()]);
            if forced(backend) {
                crate::startup_checks::assert_unsupported(code, &v, CONTINUED_EFFECTS, &[]);
                continue;
            }
            assert_eq!(code, Some(exit), "{backend}: {v}");
            assert_eq!(v["prints"], serde_json::json!(repeated), "{backend}: {v}");
        }
        for backend in BACKENDS {
            for flags in [vec![], vec!["--compact".into(), "16".into()]] {
                if backend == AUTO_COLD && !flags.is_empty() {
                    continue;
                }
                let (code, v) = check(&p, &c, backend, &flags);
                if forced(backend) {
                    Decline::Effects.assert(backend, code, &v);
                    continue;
                }
                assert_eq!(code, Some(14), "{backend}: {v}");
                assert_eq!(v["prints"], serde_json::json!(prints), "{backend}: {v}");
                assert_eq!(v["trace"][1]["tla"]["x"], "1", "{backend}: {v}");
                let totals = v["stopped_bfs"]
                    .as_object()
                    .or_else(|| v["compiled_bfs"].as_object())
                    .unwrap();
                assert_eq!(totals["generated"], 2);
                assert_eq!(totals["distinct"], 2);
            }
        }
    }

    let dir = tempfile::tempdir().unwrap();
    let (p, c) = write_spec(
        dir.path(),
        "PrintFault",
        r#"---- MODULE PrintFault ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' \in {1,2,3,4} /\ PrintT(<<"slot", x'>>) /\ Assert(x' # 3, "b")
Inv == x # 1
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let expected = [1, 1, 2, 3, 1, 2, 3].map(|i| format!(r#"<<"slot", {i}>>"#));
    if let Some(text) = java_tlc(dir.path(), "PrintFault", false, 12) {
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("<<"))
                .collect::<Vec<_>>(),
            expected,
            "{text}"
        );
    }
    for backend in crate::harness::active_backends(&CONTINUE) {
        let (code, v) = check(&p, &c, backend, &["--threads".into(), "1".into()]);
        if forced(backend) {
            Decline::Effects.assert(backend, code, &v);
            continue;
        }
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["prints"], serde_json::json!(expected), "{v}");
        assert_eq!(v["trace_rebuild"], "assert", "{v}");
        assert_eq!(crate::harness::counts(&v), (2, 2, 2), "{v}");
        assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{v}");
        assert_eq!(v["trace"][0]["vars"]["x"], 0, "{v}");
    }
}

/// The search finds x = 1, then writes a register on the way to x = 3.
/// During recovery the second copy of the first action now throws after the match
#[test]
fn recovery_checks_later_slots_again_with_the_current_registers() {
    let dir = tempfile::tempdir().unwrap();
    let (p, c) = write_spec(
        dir.path(),
        "ReplayChangedFault",
        r#"---- MODULE ReplayChangedFault ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == x = 0
Next == IF x = 0 THEN x' \in 1..2 /\ (x' = 1 \/ Assert(TLCGet(1) = 0, "late"))
        ELSE x = 1 /\ TLCSet(1, 1) /\ x' = 3
Inv == x # 3
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    if let Some(text) = java_tlc(dir.path(), "ReplayChangedFault", false, 12) {
        assert!(
            text.contains("4 states generated, 4 distinct states found, 1 states left on queue."),
            "{text}"
        );
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("x = "))
                .collect::<Vec<_>>(),
            ["x = 0"]
        );
    }
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = check(&p, &c, backend, &["--threads".into(), "1".into()]);
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        assert!(v["trace"].is_null() && v["violation"].is_null(), "{v}");
    }
}

/// The printer sees no successor, but Worker.doPostCondition runs Init again,
/// resets the register and reconstructs both states for the dump
#[test]
fn a_null_printed_successor_does_not_cancel_the_worker_counterexample() {
    let dir = tempfile::tempdir().unwrap();
    let name = "WorkerCounterexample";
    write_spec(
        dir.path(),
        name,
        r#"---- MODULE WorkerCounterexample ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
Next == LET v == TLCGet(0) IN v = 0 /\ TLCSet(0, 1) /\ x' = v
Inv == x # 1
After == PrintT(<<"AFTER", TLCGet(0), TLCGet("level")>>)
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION After\nCHECK_DEADLOCK FALSE\n",
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let dump = format!("{b}.json");
        let Some((code, text)) = transcript(dir.path(), b, &["-dumpTrace", "json", &dump, name])
        else {
            assert!(!dir.path().join(dump).exists(), "{b}");
            continue;
        };
        assert_eq!(code, Some(12), "{b}: {text}");
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("x = ") || l.starts_with("<<"))
                .collect::<Vec<_>>(),
            ["x = 0", "<<\"AFTER\", 1, 0>>"],
            "{b}: {text}"
        );
        let json: serde_json::Value =
            serde_json::from_slice(&std::fs::read(dir.path().join(dump)).unwrap()).unwrap();
        assert_eq!(
            json["counterexample"]["state"],
            serde_json::json!([[1,{"x":0}],[2,{"x":1}]]),
            "{b}: {json}"
        );
    }
}

#[test]
fn a_second_missing_successor_prevents_worker_finalizers() {
    let dir = tempfile::tempdir().unwrap();
    let name = "MissTwice";
    write_spec(
        dir.path(),
        name,
        r#"---- MODULE MissTwice ----
EXTENDS Integers, TLC
VARIABLE x
ASSUME TLCSet(0, 0)
Init == x = 0
Next == LET v == TLCGet(0) IN v = 0 /\ TLCSet(0, 1) /\ x' = v
Inv == x # 1
After == PrintT(<<"AFTER", TLCGet(0), TLCGet("level")>>)
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nPOSTCONDITION After\n",
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let dump = format!("{b}.json");
        let answer = transcript(dir.path(), b, &["-dumpTrace", "json", &dump, name]);
        assert!(!dir.path().join(dump).exists(), "{b}");
        let Some((code, text)) = answer else {
            continue;
        };
        assert_eq!(code, Some(12), "{b}: {text}");
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("x = ") || l.starts_with("<<"))
                .collect::<Vec<_>>(),
            ["x = 0"],
            "{b}: {text}"
        );
    }
}

/// Both walks reach the same module error after the violating successor
#[test]
fn a_repeated_worker_fault_keeps_the_violation_and_both_prints() {
    let dir = tempfile::tempdir().unwrap();
    let name = "WorkerFault";
    write_spec(
        dir.path(),
        name,
        r#"---- MODULE WorkerFault ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == PrintT(<<"n", x>>) /\ \E i \in {1, 2} : x' = IF i = 2 THEN 1 \div (x - x) ELSE x + 1
Inv == x # 1
After == PrintT(<<"AFTER", TLCGet("level")>>)
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION After\n",
    );
    for b in crate::harness::active_backends(&CONTINUE) {
        let dump = format!("{b}.json");
        let answer = transcript(dir.path(), b, &["-dumpTrace", "json", &dump, name]);
        assert!(!dir.path().join(dump).exists(), "{b}");
        let Some((code, text)) = answer else {
            continue;
        };
        assert_eq!(code, Some(12), "{b}: {text}");
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("<<"))
                .collect::<Vec<_>>(),
            [r#"<<"n", 0>>"#; 3],
            "{b}: {text}"
        );
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("x = "))
                .collect::<Vec<_>>(),
            ["x = 0"],
            "{b}: {text}"
        );
        assert!(
            text.contains("2 states generated, 2 distinct states found, 0 states left on queue."),
            "{b}: {text}"
        );
    }
}

/// TLC (2026.11.28) finds x = 1 breaks Inv, then rebuilding that step builds the whole
/// action, whose other successor x = 2 divides by zero: exit 12 with 2 generated and 2
/// distinct, x = 0 alone, and the division's own error. Tier 0, whose report is final on a
/// cold check, prints that error as TLC does; a compiled backend that cannot build the
/// model refuses with no trace
#[test]
fn a_rebuild_fault_prints_the_error_tlc_raises() {
    let dir = tempfile::tempdir().expect("temp dir");
    write_spec(
        dir.path(),
        "Poison",
        "---- MODULE Poison ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == x' \\in {1, 2} /\\ 1 \\div (2 - x') = 1\nInv == x < 1\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in BACKENDS {
        let (code, text) = tlc(dir.path(), b, &["Poison"]);
        if b != AUTO_COLD && code == Some(1) {
            assert!(!text.contains("State 1:"), "{b}: {text}");
            continue;
        }
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("State 1: <Initial predicate>\nx = 0")
                && !text.contains("State 2:")
                && text.contains("The exception was a tlc2.tool.EvalException")
                && text.contains(
                    "2 states generated, 2 distinct states found, 0 states left on queue."
                ),
            "{b}: {text}"
        );
        if b == AUTO_COLD {
            assert!(
                text.contains("The exception was a tlc2.tool.EvalException\n: The second argument of \\div is 0."),
                "{b}: {text}"
            );
        }
    }
}
