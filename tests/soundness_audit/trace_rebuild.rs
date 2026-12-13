//! TLC prints a counterexample's earlier states by recovering each from its fingerprint:
//! it expands the state before it, every successor of each action with no CONSTRAINT, and
//! fingerprints each until one matches, under VIEW the view of a successor the search
//! pruned too, and fails when an action there generates more than `-maxSetSize`. warpspec's
//! trace rebuilt the states from the search's own successors, so it printed a trace, ran the
//! POSTCONDITION and wrote `-dumpTrace` where TLC raises an error after the first state.
//! Every step TLC recovers by fingerprint is now checked, and a recovery whose outcome is
//! not known is refused

use crate::harness::AUTO_COLD;
use crate::support::{BACKENDS, check, tlc, write_spec};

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

/// Tier 0 found its traces without the steps TLC takes recovering them, so it printed a
/// whole trace where TLC fails rebuilding its last step. It now refuses those, the default
/// check handing them to the compiled tiers, and still answers a trace whose recovery stops
/// before the error, as TLC's does
#[test]
fn tier_0_refuses_a_trace_tlc_fails_to_rebuild() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    write_spec(d, "TraceMaxSetPlain", MAX_SET_PLAIN, cfg);
    write_spec(d, "TraceSameAction", SAME_ACTION, cfg);
    write_spec(d, "TraceOtherAction", OTHER_ACTION, cfg);
    for b in BACKENDS {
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
    // Compiled search splits `x' \in {1, 2}` into two same-named slots, which cannot be told
    // apart from separate same-named disjuncts using slot names alone, so it refuses instead
    // of guessing whether TLC fails rebuilding the last step
    for b in BACKENDS {
        let (code, text) = tlc(d, b, &["TraceSameAction"]);
        assert_eq!(code, Some(1), "TraceSameAction {b}: {text}");
        assert!(
            text.contains(
                "whether TLC fails rebuilding the counterexample's last step is not known"
            ) && !text.contains("State 1:")
                && !text.contains("State 2:"),
            "TraceSameAction {b}: {text}"
        );
    }
    let interp_cases: [(&str, &[&str]); 2] = [
        ("TraceMaxSetPlain", &["-maxSetSize", "4"]),
        ("TraceSameAction", &[]),
    ];
    for (spec, flags) in interp_cases {
        let mut args = flags.to_vec();
        args.push(spec);
        let (code, text) = tlc(d, "interp", &args);
        assert_eq!(code, Some(1), "{spec} interp: {text}");
        assert!(
            text.contains("where TLC recovers the counterexample's states from their fingerprints")
                && !text.contains("State 1:"),
            "{spec} interp: {text}"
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

/// TLC 2026.11.28 reads the old VIEW from its trace. After Inv changes the register,
/// recovering x = 1 fails with exit 1. A changed initial view gives a null initial
/// state and exit 12, or 255 with -continue. Neither run prints a complete trace
#[test]
fn recovery_uses_the_view_stored_before_the_register_changed() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, x) in [("StoredInitialView", 0), ("StoredSuccessorView", 1)] {
        write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, {x})\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nV == IF x = {x} THEN TLCGet(1) ELSE x\nInv == IF x = 3 THEN ~TLCSet(1, x + 6) ELSE TRUE\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            for args in [&[name][..], &["-continue", name]] {
                let (code, text) = tlc(dir.path(), b, args);
                assert_eq!(code, Some(1), "{args:?} {b}: {text}");
                assert!(!text.contains("State 2:"), "{args:?} {b}: {text}");
                if b == "interp" {
                    assert!(text.contains("does not give again"), "{args:?}: {text}");
                }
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

/// TLC 2026.11.28 stops before the second inline action and exits 12. A compiled
/// search cannot tell whether the two slots belong to one action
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
        if matches!(b, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{b}: {text}");
            assert!(!text.contains("State 1:"), "{b}: {text}");
        } else {
            assert_eq!(code, Some(12), "{b}: {text}");
            assert!(
                text.contains("State 1: <Initial predicate>\nx = 0")
                    && text.contains("State 2: <Next>\nx = 1")
                    && text.contains(
                        "2 states generated, 2 distinct states found, 0 states left on queue."
                    )
                    && !text.contains("EvalException"),
                "{b}: {text}"
            );
        }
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
/// successors of one action, for a false invariant (75) or one that fails to evaluate (75),
/// and a division by zero later in the action, for a false invariant (255) or one that fails
/// to evaluate (255). The search once reported the false invariant and went on (exit 0, 9
/// distinct), printed the two-state trace, or kept the successor queued. The compiled tiers
/// cannot tell how TLC splits Next into actions, nor tier 0 where an action passes
/// `-maxSetSize`, so each refuses
#[test]
fn continue_stops_where_tlc_fails_printing_a_trace() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let raising = "IF x = 1 THEN <<1>>[2] = 1 ELSE TRUE";
    let wide = "Next == x = 0 /\\ x' \\in 1..8";
    let same = "Next == x = 0 /\\ \\E i \\in 1..2 : x' = IF i = 2 THEN 1 \\div 0 ELSE i";
    let cases: [(&str, &str, &str, &[&str]); 4] = [
        ("ContinueWide", wide, "x # 1", &["-maxSetSize", "4"]),
        ("ContinueWideRaise", wide, raising, &["-maxSetSize", "4"]),
        ("ContinueSameAction", same, "x # 1", &[]),
        ("ContinueSameActionRaise", same, raising, &[]),
    ];
    for (name, next, inv, flags) in cases {
        write_spec(d, name, &module(name, next, inv), cfg);
        for b in CONTINUE {
            let mut args = vec!["-continue"];
            args.extend_from_slice(flags);
            args.push(name);
            let (code, text) = tlc(d, b, &args);
            assert_eq!(code, Some(1), "{name} on {b}: {text}");
            assert!(!text.contains("State 2:"), "{name} on {b}: {text}");
        }
    }
    // without -continue, TLC's error printing the trace to an invariant's own error ends the
    // run before the replay that gives its exit (76 with 9 distinct): it exits 75 with 2
    // generated and 2 distinct
    for b in CONTINUE {
        let (code, text) = tlc(d, b, &["-maxSetSize", "4", "ContinueWideRaise"]);
        assert_eq!(code, Some(1), "ContinueWideRaise on {b}: {text}");
        assert!(
            !text.contains("State 2:"),
            "ContinueWideRaise on {b}: {text}"
        );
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
    for b in CONTINUE {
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

/// A continued search's stop with a requested trace it cannot give within `--trace-limit`
/// exits 1 without a verdict or totals, and with `--no-trace` gives TLC's: the first of
/// Init's six states deadlocks, where TLC 2026.11.28's -continue exits 11 with 6 generated, 6
/// distinct and 5 left on the queue, at depth 1. The verdict once stood without its trace
#[test]
fn a_continued_stop_s_trace_past_the_trace_limit_stops_the_run() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (p, c) = write_spec(
        dir.path(),
        "ContinueInitDeadlock",
        "---- MODULE ContinueInitDeadlock ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in 0..5\nNext == x > 0 /\\ x' = x - 1\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    let limit = ["--continue", "--trace-limit", "2"].map(String::from);
    for b in CONTINUE {
        let (code, v) = check(&p, &c, b, &limit);
        assert_eq!(code, Some(1), "{b}: {v}");
        assert_eq!(v["result"], "stopped", "{b}: {v}");
        assert!(v["trace"].is_null(), "{b}: {v}");
        let mut quiet = limit.to_vec();
        quiet.push("--no-trace".into());
        let (code, v) = check(&p, &c, b, &quiet);
        assert_eq!(code, Some(11), "{b} --no-trace: {v}");
        let s = ["stopped_bfs", "compiled_bfs"]
            .into_iter()
            .map(|k| &v[k])
            .find(|s| !s.is_null())
            .unwrap_or_else(|| panic!("{b} --no-trace: {v}"));
        assert_eq!(
            (&s["generated"], &s["distinct"], &s["queue"], &s["depth"]),
            (&6.into(), &6.into(), &5.into(), &1.into()),
            "{b} --no-trace: {v}"
        );
    }
}

/// TLC splits the inline disjuncts of `x' = 1 \/ x' = x \div 0` into two actions as it does
/// `A \/ B`, so -continue prints both states of the trace to the false invariant and goes on
/// to the division by zero: TLC 2026.11.28 exits 255 with 2 generated, 2 distinct and 1 left
/// on the queue. A compiled model names both successors `Next`, as it would those of one
/// `\E`, whose rebuild TLC's print fails on, so `jit` and `rustc` refuse, and the default
/// check hands the refusal to tier 0, which knows TLC's actions
#[test]
fn the_default_check_hands_an_action_split_it_cannot_tell_to_tier_0() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let name = "ContinueInlineDisjunct";
    write_spec(
        d,
        name,
        &module(name, "Next == x' = 1 \\/ x' = x \\div 0", "x # 1"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for b in CONTINUE {
        let (code, text) = tlc(d, b, &["-continue", name]);
        if matches!(b, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{b}: {text}");
            assert!(!text.contains("State 2:"), "{b}: {text}");
            continue;
        }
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
        for b in CONTINUE {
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
/// error and Late and printed 2 and 3. Tier 0 now gives TLC's answer where it can, and
/// refuses the replay of the step Inv raised on, which writes registers again. The compiled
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
    for b in CONTINUE {
        let (code, text) = tlc(d, b, &["-continue", writes]);
        assert_eq!(code, Some(1), "{writes} on {b}: {text}");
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
    for b in CONTINUE {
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
        for b in CONTINUE {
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
    for b in CONTINUE {
        let (code, text) = tlc(d, b, &[name]);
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
    for b in CONTINUE {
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
        for b in CONTINUE {
            // without -continue TLC also recovers the pruned twin and exits 1
            if *name == "ContinueSymmetryQuiet" {
                for flags in [&["--no-trace"][..], &["--trace-limit", "1"]] {
                    let extra: Vec<String> = flags.iter().map(|f| f.to_string()).collect();
                    let (code, v) = check(&p, &c, b, &extra);
                    assert_eq!(code, Some(1), "{name} {flags:?} on {b}: {v}");
                    assert_eq!(v["result"], "stopped", "{name} {flags:?} on {b}: {v}");
                    assert!(v["trace"].is_null(), "{name} {flags:?} on {b}: {v}");
                    if matches!(b, "jit" | "rustc") {
                        assert_eq!(v["runner"]["trace_rebuild"], "recover_unknown", "{b}: {v}");
                    }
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
/// generated, 2 distinct and none left on the queue. A compiled model names both disjuncts
/// `Next`, so its search cannot tell that the rebuild stops before the error, and once gave
/// the invariant's error under `--no-trace`; it now refuses, and the default check hands the
/// refusal to tier 0. Without -continue, TLC raises the same division by zero whether it
/// meets it rebuilding the trace or replaying the state, and every backend exits 255 with
/// 2 generated and 2 distinct, as TLC does
#[test]
fn a_raised_invariant_s_rebuild_the_model_cannot_place_is_refused() {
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
    for b in CONTINUE {
        let compiled = matches!(b, "jit" | "rustc");
        for flags in [&["--continue"][..], &["--continue", "--no-trace"]] {
            let extra: Vec<String> = flags.iter().map(|f| f.to_string()).collect();
            let (code, v) = check(&p, &c, b, &extra);
            if compiled {
                assert_eq!(code, Some(1), "{flags:?} on {b}: {v}");
                assert_eq!(v["result"], "stopped", "{flags:?} on {b}: {v}");
                continue;
            }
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
        if compiled {
            assert_eq!(code, Some(1), "{b}: {text}");
            continue;
        }
        assert_eq!(code, Some(255), "{b}: {text}");
        assert!(
            text.contains("Error: Evaluating invariant Inv failed.")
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
        for b in CONTINUE {
            let mut args = vec!["-continue"];
            args.extend_from_slice(flags);
            args.push(name);
            let (code, text) = tlc(d, b, &args);
            assert_eq!(code, Some(1), "{name} on {b}: {text}");
            assert!(!text.contains("State 3:"), "{name} on {b}: {text}");
        }
    }
}

/// Checking that TLC rebuilds a trace's last step runs Next again, which must print nothing
/// and read the level of the state it expands. TLC 2026.11.28 (`-workers 1 -continue`) finds
/// Inv false on `x = 2` and Late on `x = 3`, and exits 0 with 4 generated and 4 distinct; Next
/// divides by zero only at `x = 1` past level 2, which the rebuild once read as the level the
/// last trace search left, refusing. Next's prints come once each, at their own level, as the
/// search made them; the prints TLC makes recovering the trace are not repeated
/// (`docs/cli.md`)
#[test]
fn the_last_step_s_rebuild_reads_its_level_and_prints_nothing() {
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
    for b in CONTINUE {
        let (code, text) = tlc(d, b, &["-continue", level]);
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
    for b in CONTINUE {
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
/// A startup draw prevents an independent interpreter walk from confirming the trace
#[test]
fn confirming_an_invariant_error_requires_a_repeatable_walk() {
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
        for &b in backends {
            let (code, text) = tlc(d, b, &[name]);
            if startup.is_empty() {
                assert_eq!(code, Some(255), "{b}: {text}");
                assert!(
                    text.contains("Error: Evaluating invariant Inv failed."),
                    "{b}: {text}"
                );
                assert_two_states(&text);
            } else {
                assert_eq!(code, Some(1), "{b}: {text}");
                assert!(
                    text.contains(
                        "whether TLC fails rebuilding the counterexample's last step is not known"
                    ) && !text.contains("State 1:")
                        && !text.contains("states left on queue"),
                    "{b}: {text}"
                );
            }
        }
    }
}
