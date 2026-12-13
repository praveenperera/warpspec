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
        // TLC does not check a missing successor of an initial state. The contract
        // refuses that case instead of inventing the state after the exception
        for flags in [vec![], vec!["--no-trace".into()]] {
            let (code, v) = check(&p, &c, "interp", &flags);
            assert_eq!(code, Some(1), "{name}: {v}");
            assert_eq!(v["result"], "stopped", "{v}");
            assert!(v["trace"].is_null(), "{v}");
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
        for b in CONTINUE {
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
/// A module whose `x` starts at 0 and steps by `next`, which `inv` checks
fn module(name: &str, next: &str, inv: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences\nVARIABLE x\nInit == x = 0\n{next}\nInv == {inv}\n====\n"
    )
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
    for backend in CONTINUE {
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
fn verification_needs_an_eligible_interpreter_even_when_hidden() {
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
            if storage.is_empty() {
                assert_eq!(code, Some(255), "{flags:?}: {v}");
                assert_eq!(v["error"]["invariant"], "Inv", "{v}");
            } else {
                assert_eq!(code, Some(1), "{flags:?}: {v}");
                assert_eq!(v["runner"]["trace_rebuild"], "unknown", "{v}");
            }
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
    for backend in CONTINUE {
        for display in [&[][..], &["--no-trace"], &["--trace-limit", "1"]] {
            let mut flags = vec!["--threads".into(), "1".into()];
            flags.extend(display.iter().map(|s| s.to_string()));
            let (code, v) = check(&p, &c, backend, &flags);
            if matches!(backend, "jit" | "rustc") {
                assert_eq!(code, Some(1), "{backend}: {v}");
                assert_eq!(v["result"], "stopped", "{backend}: {v}");
                assert!(
                    v.to_string().contains("trace recovery effects"),
                    "{backend}: {v}"
                );
            } else {
                assert_eq!(code, Some(12), "{backend}: {v}");
                assert_eq!(v["prints"], serde_json::json!(stopped), "{v}");
                assert_eq!(v["stopped_bfs"]["generated"], 3, "{v}");
                assert_eq!(v["stopped_bfs"]["distinct"], 3, "{v}");
            }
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
