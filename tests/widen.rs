//! Adaptive re-layout end to end: a check that overflows its encoding runs again with a
//! wider one and reports what TLC reports, a violation TLC reports first still wins, and
//! sequences past two words, Append at a full carrier (issue #26) included, keep TLC's
//! counts and traces on every CPU backend; widening runs depth first and on Metal too, and
//! `--no-trace` widens the flag a traced run would

#[path = "support/harness.rs"]
mod harness;

use std::process::Output;

use serde_json::Value;

use harness::{AUTO_COLD, counts, json, run, stdout};

fn check(spec: &str, extra: &[&str]) -> (Output, Value) {
    let mut args = vec!["check", spec, "--cpu", "--json"];
    args.extend_from_slice(extra);
    let out = run(&args);
    let v = json(&out);
    (out, v)
}

fn trace_of(v: &Value, var: &str) -> Vec<Value> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"][var].clone())
        .collect()
}

#[test]
fn a_narrow_integer_widens_to_tlcs_counts() {
    let spec = "tests/specs/WidenCount.tla";
    let (out, v) = check(spec, &[]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    // TLC: 101 states generated, 101 distinct, depth 101
    assert_eq!(counts(&v), (101, 101, 101), "{v}");
    let steps = v["auto_widen"]["steps"].as_array().expect("widening steps");
    assert_eq!(steps.len(), 1, "{v}");
    assert_eq!(steps[0]["cause"]["kind"], "int", "{v}");
    assert_eq!(steps[0]["cause"]["at"], "x", "{v}");
    assert_eq!(steps[0]["from"]["int_bits"], 5, "{v}");
    assert_eq!(steps[0]["to"]["int_bits"], 10, "{v}");
    assert_eq!(v["auto_widen"]["room"]["int_bits"], 10, "{v}");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("widening --int-bits 5 to 10"), "{err}");

    // the same check without widening stops at the overflow, naming what overflowed
    let (out, v) = check(spec, &["--no-auto-widen"]);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
    assert_eq!(v["error"]["cause"]["kind"], "int", "{v}");
    assert_eq!(v["error"]["cause"]["at"], "x", "{v}");
    assert_eq!(v["auto_widen"], Value::Null, "{v}");

    // a checkpoint holds one layout's states, so a checkpointed check never widens
    let dir = harness::target().join("widen-checkpoint");
    let _ = std::fs::remove_dir_all(&dir);
    let (out, v) = check(spec, &["--checkpoint", dir.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert!(
        v["auto_widen"]["refused"]
            .as_str()
            .is_some_and(|r| r.contains("--checkpoint")),
        "{v}"
    );
}

#[test]
fn a_cut_in_an_earlier_action_outranks_a_later_error() {
    for backend in ["jit", "rustc"] {
        // TLC: Safe is violated on Grow's pruned successor, s with 13 elements, before Bad
        // raises its error; the check widens for the cut and reports Safe
        let (out, v) = check("tests/specs/CutFirst.tla", &["--cpu-backend", backend]);
        safe_after_the_cut(&out, &v, "Grow", backend);

        let (out, v) = check(
            "tests/specs/CutFirst.tla",
            &["--cpu-backend", backend, "--no-auto-widen"],
        );
        assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
        assert_eq!(v["error"]["action"], "Grow", "{backend}: {v}");
        assert_eq!(v["error"]["cause"]["kind"], "cut", "{backend}: {v}");
    }
}

#[test]
fn a_record_with_a_sequence_joins_a_set_of_records() {
    // `sent \cup {[kind |-> "Log", from |-> n, h |-> hist']}`, sent a bitset over listed
    // records: the check of TLC's comparison errors before a union ranged over the right
    // operand's members, and a record with a sequence field has no listing to range over
    for backend in ["jit", "rustc", AUTO_COLD] {
        let (out, v) = check(
            "tests/specs/UnionRecordsBesideBitset.tla",
            &["--cpu-backend", backend],
        );
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        // TLC: 81 states generated, 28 distinct, depth 5
        assert_eq!(counts(&v), (28, 81, 5), "{backend}: {v}");
        assert_eq!(v["auto_widen"], Value::Null, "{backend}: {v}");
    }
}

#[test]
fn a_literal_too_varied_to_list_unions_with_a_conditional_set() {
    // `{hello} \cup (IF flag THEN {bye} ELSE {})`, hello a record with a sequence field: the
    // conditional set's universe holds only bye, and the union used to stop every state
    // that sent hello with an overflow no wider layout could fix
    for backend in ["jit", "rustc", AUTO_COLD] {
        let (out, v) = check(
            "tests/specs/UnionLiteralBesideBitset.tla",
            &["--cpu-backend", backend],
        );
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        // TLC: 8 states generated, 8 distinct, depth 3
        assert_eq!(counts(&v), (8, 8, 3), "{backend}: {v}");
        assert_eq!(v["auto_widen"], Value::Null, "{backend}: {v}");
    }
}

#[test]
fn conditional_members_too_varied_to_list_union_with_a_built_set() {
    // `{Note(b, n) : ...} \cup (IF on THEN {Whole(b) : b \in Nodes} ELSE {})`, Whole a record
    // with a sequence field: the built set's universe holds only notes, and the union
    // used to stop every state that sent a Whole
    for backend in ["jit", "rustc", AUTO_COLD] {
        let (out, v) = check(
            "tests/specs/UnionGuardedBesideBitset.tla",
            &["--cpu-backend", backend],
        );
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        // TLC: 65 states generated, 28 distinct, depth 7
        assert_eq!(counts(&v), (28, 65, 7), "{backend}: {v}");
    }
}

#[test]
fn record_set_union_still_catches_incomparable_shared_field() {
    // `[b |-> 2, a |-> 1]` union `[b |-> "bad", a |-> 3]`: even though field `a` differs
    // earlier in sorted order, TLC compares `b` first and stops with a comparison error (exit 75)
    for backend in ["jit", "rustc", AUTO_COLD] {
        let (out, v) = check(
            "tests/specs/UnionRecordsBadField.tla",
            &["--cpu-backend", backend],
        );
        assert_eq!(out.status.code(), Some(75), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{backend}: {v}");
        assert_eq!(trace_of(&v, "step"), [0], "{backend}: {v}");
    }
}

#[test]
fn a_sequence_from_a_listed_set_is_cut_and_grown() {
    // `log \in Logs`, with Logs a listed set of tuples that is not every sequence over its
    // elements, is held as an index into that set; SubSeq and Append on it were refused
    // ("unsupported operator SubSeq") or failed ("Append to a non-sequence")
    for backend in ["jit", "rustc", AUTO_COLD] {
        let (out, v) = check("tests/specs/ListedSeqOps.tla", &["--cpu-backend", backend]);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        // TLC: 3213 states generated, 1802 distinct, depth 13
        assert_eq!(counts(&v), (1802, 3213, 13), "{backend}: {v}");
    }
}

#[test]
fn a_listed_sequence_cut_past_its_end_exits_as_tlc_does() {
    // SubSeq(log, 1, cut) with cut above Len(log) is the Sequences module's error, which TLC
    // exits 255 on, after the Init and Cut states
    for backend in ["jit", "rustc", AUTO_COLD] {
        let (out, v) = check(
            "tests/specs/ListedSubSeqError.tla",
            &["--cpu-backend", backend],
        );
        assert_eq!(out.status.code(), Some(255), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{backend}: {v}");
        assert_eq!(trace_of(&v, "cut"), [0, 1], "{backend}: {v}");
    }
}

#[test]
fn listed_subseq_edge_cases_match_tlc() {
    // m > k out of bounds yields << >>, unreached all-out-of-range SubSeq does not stop or
    // panic, and wide integer ranges do not overflow
    for backend in ["jit", "rustc", AUTO_COLD] {
        let (out, v) = check(
            "tests/specs/ListedSubSeqEdgeCases.tla",
            &["--cpu-backend", backend],
        );
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        // TLC: 44 states generated, 10 distinct, depth 4
        assert_eq!(counts(&v), (10, 44, 4), "{backend}: {v}");
    }

    // Reached all-out-of-range SubSeq (every (i, lo, hi) combination invalid) exits 255 as TLC does
    for backend in ["jit", "rustc", AUTO_COLD] {
        let (out, v) = check(
            "tests/specs/ListedSubSeqAlwaysError.tla",
            &["--cpu-backend", backend],
        );
        assert_eq!(out.status.code(), Some(255), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{backend}: {v}");
        assert_eq!(lens_of(&v, "log"), [Some(0)], "{backend}: {v}");
    }
}

/// The length of each value `var` takes along `v`'s trace
fn lens_of(v: &Value, var: &str) -> Vec<Option<usize>> {
    trace_of(v, var)
        .iter()
        .map(|x| x.as_array().map(Vec::len))
        .collect()
}

#[test]
fn a_family_copy_cut_before_a_later_error_widens_for_the_cut() {
    for backend in ["jit", "rustc"] {
        // TLC: i = 0 appends, and Safe fails on that pruned successor before i = 1 divides
        // by zero in the same action; the check widens for the cut and reports Safe
        let (out, v) = check("tests/specs/FamilyCut.tla", &["--cpu-backend", backend]);
        safe_after_the_cut(&out, &v, "Next", backend);
    }
}

/// Asserts that a check widened first for the cut `action` made and then reported Safe, as
/// TLC 2.19 does (exit 12), with the trace to the 13-element successor it prunes: the error
/// beside Safe in its level fails in every layout, and the level's one state meets Safe first
fn safe_after_the_cut(out: &Output, v: &Value, action: &str, backend: &str) {
    assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
    assert_eq!(v["violation"]["property"], "Safe", "{backend}: {v}");
    let lens: Vec<Option<usize>> = lens_of(v, "s");
    assert_eq!(lens, [Some(12), Some(13)], "{backend}: {v}");
    assert_eq!(v["trace"][1]["action"], action, "{backend}: {v}");
    assert_eq!(v["trace"][1]["pruned"], true, "{backend}: {v}");
    let steps = v["auto_widen"]["steps"].as_array().expect("widening steps");
    assert_eq!(steps.len(), 1, "{backend}: {v}");
    assert_eq!(steps[0]["cause"]["kind"], "cut", "{backend}: {v}");
    assert_eq!(steps[0]["action"], action, "{backend}: {v}");
    assert_eq!(v["auto_widen"]["refused"], Value::Null, "{backend}: {v}");
}

#[test]
fn an_append_read_past_its_cap_but_never_stored_widens_rather_than_prunes() {
    for backend in ["jit", "rustc"] {
        // TLC: x' = Len(Append(s, 1)) = 29 with s unchanged, so no CONSTRAINT prunes the step,
        // and that state deadlocks
        let (out, v) = check(
            "tests/specs/DropAppendFull.tla",
            &["--cpu-backend", backend],
        );
        assert_eq!(out.status.code(), Some(11), "{backend}: {v}");
        assert_eq!(trace_of(&v, "x"), [0, 29], "{backend}: {v}");
        assert_eq!(lens_of(&v, "s"), [Some(28), Some(28)], "{backend}: {v}");
        let steps = v["auto_widen"]["steps"].as_array().expect("steps");
        assert_eq!(steps.len(), 1, "{backend}: {v}");
        assert_eq!(steps[0]["cause"]["kind"], "cut", "{backend}: {v}");
    }
}

#[test]
fn an_append_an_assignment_only_reads_widens_rather_than_prunes() {
    for backend in ["jit", "rustc"] {
        // TLC: Step reads Len(Append(s, 1023)) = 13 at s's cap and stores Tail(s), which no
        // CONSTRAINT prunes, and that state deadlocks: 3 distinct states
        let (out, v) = check("tests/specs/AutoDropsStep.tla", &["--cpu-backend", backend]);
        assert_eq!(out.status.code(), Some(11), "{backend}: {v}");
        assert_eq!(trace_of(&v, "x"), [0, 40, 40], "{backend}: {v}");
        assert_eq!(
            lens_of(&v, "s"),
            [Some(12), Some(12), Some(11)],
            "{backend}: {v}"
        );
        // x overflows first, then the Append the IF reads widens the CONSTRAINT's room
        let steps = v["auto_widen"]["steps"].as_array().expect("steps");
        assert_eq!(steps.len(), 2, "{backend}: {v}");
        assert_eq!(steps[0]["cause"]["kind"], "int", "{backend}: {v}");
        assert_eq!(steps[1]["cause"]["kind"], "cut", "{backend}: {v}");
        assert_eq!(steps[1]["action"], "Step", "{backend}: {v}");
        assert_eq!(
            v["auto_widen"]["room"]["seq_cap_room"], true,
            "{backend}: {v}"
        );
    }
}

#[test]
fn an_error_that_reads_a_cut_value_widens_for_the_cut() {
    for backend in ["jit", "rustc"] {
        // TLC: Next reads element 13 of Append(s, 1) at s's cap, which holds, so Inv fails
        // at x = 1; the index check that reads the cut value must leave the cut's site
        for spec in ["CutIndex", "CutDynamicIndex"] {
            let (out, v) = check(
                &format!("tests/specs/{spec}.tla"),
                &["--cpu-backend", backend],
            );
            assert_eq!(out.status.code(), Some(12), "{spec} {backend}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{spec} {backend}: {v}");
            assert_eq!(trace_of(&v, "x"), [0, 1], "{spec} {backend}: {v}");
            let steps = v["auto_widen"]["steps"].as_array().expect("steps");
            assert_eq!(steps.len(), 1, "{spec} {backend}: {v}");
            assert_eq!(steps[0]["cause"]["kind"], "cut", "{spec} {backend}: {v}");
        }
        // TLC: 1 \div (Append(s, 0))[13] divides by zero, an error only the full value
        // shows, so the run widens for the cut and then stops on the error, the Integers
        // module's, which TLC exits 255 on, with the trace to x = 0
        let (out, v) = check("tests/specs/CutDivIndex.tla", &["--cpu-backend", backend]);
        assert_eq!(out.status.code(), Some(255), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{backend}: {v}");
        assert_eq!(trace_of(&v, "x"), [0], "{backend}: {v}");
        let steps = v["auto_widen"]["steps"].as_array().expect("steps");
        assert_eq!(steps.len(), 1, "{backend}: {v}");
        assert_eq!(steps[0]["cause"]["kind"], "cut", "{backend}: {v}");
        // TLC: 1 \div (Len(Append(s, 1)) - 13) divides by zero too, but the model holds an
        // Append's length apart from its cut-short value, so the error needs no widening
        let (out, v) = check("tests/specs/CutDiv.tla", &["--cpu-backend", backend]);
        assert_eq!(out.status.code(), Some(255), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{backend}: {v}");
        assert_eq!(trace_of(&v, "x"), [0], "{backend}: {v}");
        assert_eq!(v["auto_widen"], Value::Null, "{backend}: {v}");
    }
}

#[test]
fn no_trace_widens_as_a_traced_run_does() {
    for backend in ["jit", "rustc"] {
        for trace in [&[][..], &["--no-trace"]] {
            let what = format!("{backend} {trace:?}");
            let mut args = vec!["--cpu-backend", backend];
            args.extend_from_slice(trace);
            let (out, v) = check("tests/specs/TraceOption.tla", &args);
            assert_eq!(out.status.code(), Some(0), "{what}: {v}");
            // TLC: 41 states generated, 41 distinct, depth 41
            assert_eq!(counts(&v), (41, 41, 41), "{what}: {v}");
            // the overflow's site names the sequence's length, so only --seq-words moves
            let steps = v["auto_widen"]["steps"].as_array().expect("steps");
            assert_eq!(steps.len(), 1, "{what}: {v}");
            assert_eq!(steps[0]["cause"]["kind"], "seq_len", "{what}: {v}");
            assert_eq!(steps[0]["to"]["int_bits"], 5, "{what}: {v}");
        }
    }
}

#[test]
fn cap_room_keeps_the_bounds_after_the_cap_it_widens() {
    for backend in ["jit", "rustc"] {
        // TLC: Safe fails on Grow's pruned successor, s with 26 elements, while t's Len <= 30
        // still sizes t for Init's 27 elements
        let (out, v) = check(
            "tests/specs/CapRoomDropsBound.tla",
            &["--cpu-backend", backend],
        );
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Safe", "{backend}: {v}");
        assert_eq!(lens_of(&v, "s"), [Some(25), Some(26)], "{backend}: {v}");
    }
}

#[test]
fn a_concatenation_fills_the_variable_it_is_stored_in() {
    for backend in ["jit", "rustc"] {
        // TLC: t' = s \o <<6>> holds 26 elements, within t's Len <= 30, and then deadlocks
        let (out, v) = check("tests/specs/ConcatToOther.tla", &["--cpu-backend", backend]);
        assert_eq!(out.status.code(), Some(11), "{backend}: {v}");
        assert_eq!(lens_of(&v, "t"), [Some(0), Some(26)], "{backend}: {v}");
        // the first layout holds it, so nothing widens
        assert_eq!(v["auto_widen"], Value::Null, "{backend}: {v}");
    }
}

#[test]
fn both_flags_widen_from_their_narrowest_within_the_budget() {
    // TLC: 12341 distinct states, 24341 generated, depth 341; from one bit and one word
    // the integer and the sequence take turns overflowing, past the budget's old 6 steps
    let (out, v) = check(
        "tests/specs/WidenBudget.tla",
        &["--int-bits", "1", "--seq-words", "1"],
    );
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (12341, 24341, 341), "{v}");
    assert_eq!(
        v["auto_widen"]["steps"].as_array().map(Vec::len),
        Some(7),
        "{v}"
    );
    assert_eq!(v["auto_widen"]["refused"], Value::Null, "{v}");
}

#[test]
fn wider_integers_keep_room_for_the_sequences_they_widen() {
    for backend in ["jit", "rustc"] {
        // TLC: 3 states generated, 2 distinct, depth 2. x = 40 overflows 5 bits, and at 10
        // bits 4 words hold only 25 of s's 38 initial elements, so 8 words follow
        let (out, v) = check(
            "tests/specs/IntShrinksSeq.tla",
            &["--cpu-backend", backend, "--seq-words", "4"],
        );
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "{backend}: {v}");
        let steps = v["auto_widen"]["steps"].as_array().expect("steps");
        assert_eq!(steps.len(), 1, "{backend}: {v}");
        assert_eq!(steps[0]["cause"]["kind"], "int", "{backend}: {v}");
        assert_eq!(steps[0]["to"]["int_bits"], 10, "{backend}: {v}");
        assert_eq!(steps[0]["to"]["seq_words"], 8, "{backend}: {v}");
        assert_eq!(v["auto_widen"]["refused"], Value::Null, "{backend}: {v}");
    }
}

#[test]
fn a_wider_run_finds_the_violation_past_an_overflow() {
    // x = 40 overflows in the first level; TLC breaks Inv at x = 2 in the second
    let (out, v) = check("tests/specs/WidenPast.tla", &[]);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    assert_eq!(trace_of(&v, "x"), [0, 1, 2], "{v}");
    assert_eq!(
        v["auto_widen"]["steps"].as_array().map(Vec::len),
        Some(1),
        "{v}"
    );
}

#[test]
fn a_violation_in_the_overflows_level_outranks_it() {
    // x = 100 overflows and x = 1 breaks Inv in the same level: TLC reports the violation,
    // on one thread or many
    for threads in ["1", "8"] {
        let spec = "tests/specs/WidenSameLevel.tla";
        let (out, v) = check(spec, &["--threads", threads]);
        assert_eq!(out.status.code(), Some(12), "{threads} threads: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        assert_eq!(trace_of(&v, "x"), [0, 1], "{v}");
        // the overflowing successor might have failed an invariant TLC checks first, which
        // one wider run settles
        let steps = v["auto_widen"]["steps"].as_array().expect("widening steps");
        assert_eq!(steps.len(), 1, "{v}");
        assert_eq!(steps[0]["cause"]["kind"], "same_level", "{v}");

        // unwidened, nothing settles it, so the check stops on the overflow rather than
        // report an invariant TLC might not
        let (out, v) = check(spec, &["--threads", threads, "--no-auto-widen"]);
        assert_eq!(out.status.code(), Some(1), "{threads} threads: {v}");
        assert_eq!(v["error"]["cause"]["kind"], "same_level", "{v}");
        assert_eq!(v["trace"], Value::Null, "{v}");
        assert_eq!(v["auto_widen"], Value::Null, "{v}");
    }
}

#[test]
fn an_overflow_beside_a_violation_does_not_hide_one_tlc_reports_first() {
    // x = 100 overflows beside x = 1, which breaks B; wider, x = 100 breaks A, which TLC
    // reports as it comes first in the cfg
    let spec = "tests/specs/WidenFirstInCfg.tla";
    let (out, v) = check(spec, &[]);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "A", "{v}");
    assert_eq!(trace_of(&v, "x"), [0, 100], "{v}");

    // TLC -continue: A on x = 100, then B on x = 1, from 5 distinct states. The narrow
    // --continue search stops where it overflows, in TLC's order, whether or not it broke an
    // invariant first, so it widens once and reports what TLC does, in TLC's order
    let names = |v: &Value| -> Vec<String> {
        v["violations"]
            .as_array()
            .unwrap_or_else(|| panic!("violations: {v}"))
            .iter()
            .map(|f| {
                f["name"]
                    .as_str()
                    .unwrap_or_else(|| panic!("a name: {v}"))
                    .to_string()
            })
            .collect()
    };
    for (spec, order) in [
        ("tests/specs/WidenFirstInCfg.tla", ["A", "B"]),
        // B breaks before the overflow here, which a wider run reports with A after it
        ("tests/specs/WidenAfterViolation.tla", ["B", "A"]),
    ] {
        let (out, v) = check(spec, &["--continue"]);
        assert_eq!(out.status.code(), Some(12), "{spec}: {v}");
        assert_eq!(names(&v), order, "{spec}: {v}");
        assert_eq!(v["stats"]["distinct"], 5, "{spec}: {v}");
        let steps = v["auto_widen"]["steps"].as_array().expect("widening steps");
        assert_eq!(steps.len(), 1, "{spec}: {v}");
        assert_eq!(steps[0]["cause"]["kind"], "int", "{spec}: {v}");
        assert_eq!(steps[0]["to"]["int_bits"], 10, "{spec}: {v}");
        assert_eq!(v["auto_widen"]["refused"], Value::Null, "{spec}: {v}");

        // unwidened, the compiled search stops on the overflow rather than report a part of
        // what TLC does
        for backend in ["jit", "rustc"] {
            let at = format!("{spec} {backend}");
            let (out, v) = check(
                spec,
                &["--continue", "--no-auto-widen", "--cpu-backend", backend],
            );
            assert_eq!(out.status.code(), Some(1), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}: {v}");
            assert_eq!(v["error"]["cause"]["kind"], "int", "{at}: {v}");
            assert_eq!(v["violations"], Value::Null, "{at}: {v}");
            assert_eq!(v["trace"], Value::Null, "{at}: {v}");
        }

        // with the room given, it finds both, as TLC -continue does
        let (out, v) = check(spec, &["--continue", "--int-bits", "10"]);
        assert_eq!(out.status.code(), Some(12), "{spec}: {v}");
        assert_eq!(names(&v), order, "{spec}: {v}");
        assert_eq!(v["stats"]["distinct"], 5, "{spec}: {v}");
        assert_eq!(v["auto_widen"], Value::Null, "{spec}: {v}");
    }
}

#[test]
fn a_layout_too_wide_to_generate_falls_back_to_one_flag() {
    // --no-trace names no site, so the first widening moves both flags, which makes s too
    // wide to pack; the sequences alone then widen, and the check passes with TLC's 14 states
    let (out, v) = check("tests/specs/WidenTooWide.tla", &["--no-trace"]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["stats"]["distinct"], 14, "{v}");
    let steps = v["auto_widen"]["steps"].as_array().expect("widening steps");
    assert_eq!(steps.len(), 1, "{v}");
    assert_eq!(steps[0]["to"]["int_bits"], 5, "{v}");
    assert_eq!(steps[0]["to"]["seq_words"], 4, "{v}");
}

#[test]
fn append_at_a_full_carrier_keeps_the_tail_successor() {
    // issue #26: twelve 10-bit elements fill 124 of a u128's bits, and Tail(Append(s, x))
    // passes through thirteen; TLC breaks Safe in the 13th state
    let spec = "tests/specs/SeqAppendTail.tla";
    for backend in ["jit", "rustc"] {
        let (out, v) = check(spec, &["--cpu-backend", backend]);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Safe", "{backend}: {v}");
        let trace = trace_of(&v, "s");
        assert_eq!(trace.len(), 13, "{backend}: {v}");
        assert_eq!(trace[12], Value::from(vec![1023; 12]), "{backend}: {v}");
    }
}

#[test]
fn a_trimmed_concatenation_grows_past_its_operands_carriers() {
    // TLC breaks Safe in the second state, after Tail(s \o <<1023>>) passes through 19
    // elements
    for backend in ["jit", "rustc"] {
        let (out, v) = check("tests/specs/SeqConcatTail.tla", &["--cpu-backend", backend]);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Safe", "{backend}: {v}");
        assert_eq!(trace_of(&v, "s").len(), 2, "{backend}: {v}");
    }
}

#[test]
fn a_trim_past_the_widest_carrier_stops_rather_than_prunes() {
    // pruning the 102-element Append under the CONSTRAINT would lose the state TLC breaks
    // Safe in, a false pass; the run stops, naming the limit, without a futile widening
    let (out, v) = check("tests/specs/SeqLimit.tla", &[]);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["error"]["cause"]["kind"], "limit", "{v}");
    assert!(
        v["auto_widen"]["refused"]
            .as_str()
            .is_some_and(|r| r.contains("16 words")),
        "{v}"
    );
    assert!(
        v["auto_widen"]["steps"]
            .as_array()
            .is_some_and(Vec::is_empty),
        "{v}"
    );
}

#[test]
fn sequences_past_two_words_keep_tlcs_counts() {
    // twenty 10-bit elements take four words; TLC: 2999 generated, 2402 distinct, depth 6
    for backend in ["jit", "rustc"] {
        let out = run(&[
            "check",
            "specs/regress/TraceWideSeq.tla",
            "specs/regress/TraceWideSeqAll.cfg",
            "--cpu",
            "--json",
            "--cpu-backend",
            backend,
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (2402, 2999, 6), "{backend}: {v}");
    }
    // and its counterexample prints as TLC's does
    let text = stdout(&run(&["check", "specs/regress/TraceWideSeq.tla", "--cpu"]));
    assert!(text.contains("Invariant Bad is violated"), "{text}");
    assert!(
        text.contains("/\\ s = <<200, 250, 300, 350, 400, 450, 500, 550, 600, 650, 700, 750, 800, 850, 900, 950>>"),
        "{text}"
    );
}

#[test]
fn a_dfid_overflow_before_a_violation_widens_and_one_after_does_not() {
    // depth first, Next reaches x = 100 before x = 1: an overflow there may fail an
    // invariant TLC checks first, so the check widens and reports A, as TLC -dfid does
    for backend in ["jit", "rustc"] {
        let extra = ["--dfid", "10", "--cpu-backend", backend];
        let (out, v) = check("tests/specs/WidenFirstInCfg.tla", &extra);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "A", "{backend}: {v}");
        assert_eq!(trace_of(&v, "x"), [0, 100], "{backend}: {v}");
        let steps = v["auto_widen"]["steps"].as_array().expect("widening steps");
        assert_eq!(steps[0]["cause"]["kind"], "same_level", "{backend}: {v}");

        let (out, v) = check("tests/specs/WidenSameLevel.tla", &extra);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        assert_eq!(trace_of(&v, "x"), [0, 1], "{backend}: {v}");
        assert_eq!(
            v["auto_widen"]["steps"].as_array().map(Vec::len),
            Some(1),
            "{backend}: {v}"
        );

        // x = 1 fails before Next reaches the overflow, so it is reported from the narrow run
        let (out, v) = check("tests/specs/WidenDfidAfter.tla", &extra);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        assert_eq!(trace_of(&v, "x"), [0, 1], "{backend}: {v}");
        assert_eq!(v["auto_widen"]["steps"], Value::Null, "{backend}: {v}");
    }

    // a lone overflow widens past it to TLC's counts, depth first as breadth first
    let (out, v) = check("tests/specs/WidenCount.tla", &["--dfid", "200"]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["stats"]["distinct"], 101, "{v}");
    assert_eq!(v["auto_widen"]["steps"][0]["cause"]["kind"], "int", "{v}");
}

/// Widening on Metal, whose stop names each failure of the level it stopped in as the CPU
/// runner's does; its GPU trace names an overflow's site as the CPU runner's does, so a lone
/// overflow widens the flag that site depends on
#[cfg(all(target_os = "macos", feature = "metal"))]
mod metal {
    use super::*;

    fn gpu(spec: &str) -> (Output, Value) {
        let out = run(&["check", spec, "--gpu", "--json"]);
        let v = json(&out);
        assert_eq!(v["backend"], "metal", "{v}");
        (out, v)
    }

    #[test]
    fn a_narrow_integer_widens_on_metal() {
        let (out, v) = gpu("tests/specs/WidenCount.tla");
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(counts(&v), (101, 101, 101), "{v}");
        let steps = v["auto_widen"]["steps"].as_array().expect("widening steps");
        assert_eq!(steps.len(), 1, "{v}");
        assert_eq!(steps[0]["cause"]["kind"], "int", "{v}");
        assert_eq!(steps[0]["cause"]["at"], "x", "{v}");
        assert_eq!(steps[0]["to"]["int_bits"], 10, "{v}");
        assert_eq!(steps[0]["to"]["seq_words"], Value::Null, "{v}");

        let (out, v) = gpu("tests/specs/WidenPast.tla");
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        assert_eq!(trace_of(&v, "x"), [0, 1, 2], "{v}");
    }

    #[test]
    fn a_same_level_overflow_settles_on_metal() {
        let (out, v) = gpu("tests/specs/WidenSameLevel.tla");
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        assert_eq!(trace_of(&v, "x"), [0, 1], "{v}");
        let steps = v["auto_widen"]["steps"].as_array().expect("widening steps");
        assert_eq!(steps.len(), 1, "{v}");
        assert_eq!(steps[0]["cause"]["kind"], "same_level", "{v}");

        // wider, x = 100 fails A, which comes first in the cfg, as TLC reports
        let (out, v) = gpu("tests/specs/WidenFirstInCfg.tla");
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "A", "{v}");
        assert_eq!(trace_of(&v, "x"), [0, 100], "{v}");
    }

    #[test]
    fn a_family_copy_cut_before_a_later_error_widens_for_the_cut_on_metal() {
        let (out, v) = gpu("tests/specs/FamilyCut.tla");
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "Safe", "{v}");
        assert_eq!(v["auto_widen"]["steps"][0]["cause"]["kind"], "cut", "{v}");
    }

    #[test]
    fn no_trace_widens_as_a_traced_run_does_on_metal() {
        for trace in [&[][..], &["--no-trace"]] {
            let mut args = vec!["check", "tests/specs/TraceOption.tla", "--gpu", "--json"];
            args.extend_from_slice(trace);
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{trace:?}: {v}");
            assert_eq!(v["stats"]["distinct"], 41, "{trace:?}: {v}");
            let steps = v["auto_widen"]["steps"].as_array().expect("steps");
            assert_eq!(steps.len(), 1, "{trace:?}: {v}");
            assert_eq!(steps[0]["cause"]["kind"], "seq_len", "{trace:?}: {v}");
        }
    }
}
