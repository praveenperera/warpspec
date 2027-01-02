//! Sequence operators on constant values and membership in a set of functions, end to end
//! against TLC's verdicts: TLC fails evaluating `Tail(<<>>)`, `Head(<<>>)`, a nonempty
//! `SubSeq` range outside `1..Len(s)`, `Len`, `Head` or `Append` of a function that is no
//! sequence, and a test of whether a value that is no function is in `[D -> C]`, where it is
//! reached, so a reached one stops the run (in an action exit 255 for the Sequences module's
//! errors and 75 for the function set's, which TLC's core evaluator raises; 76 in an
//! invariant, 10 in an ASSUME) while one in a branch never taken leaves the spec passing

#[path = "support/harness.rs"]
mod harness;

use harness::{json, run};

/// Writes a one-variable spec counting x from 0 to 2 with `next` conjoined to its step and
/// `inv` as its invariant, after `head` (such as an ASSUME), then checks it on the CPU
fn check(name: &str, head: &str, next: &str, inv: &str) -> (Option<i32>, serde_json::Value) {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let spec = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences\nVARIABLE x\n{head}\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1 /\\ {next}\nInv == {inv}\n====\n"
    );
    std::fs::write(dir.path().join(format!("{name}.tla")), spec).expect("write spec");
    std::fs::write(
        dir.path().join(format!("{name}.cfg")),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write cfg");
    let path = dir.path().join(format!("{name}.tla"));
    let out = run(&[
        "check",
        path.to_str().expect("utf-8 path"),
        "--cpu",
        "--json",
    ]);
    (out.status.code(), json(&out))
}

#[test]
fn reached_tail_of_empty_and_out_of_range_subseq_fail_as_in_tlc() {
    // each fails in TLC with "Attempted to apply Tail to the empty sequence" or SubSeq's
    // domain error on the first step, the Sequences module's errors, which TLC 2026.11.28
    // exits 255 on
    for (name, next) in [
        ("TailNext", "Tail(<<>>) = <<>>"),
        ("SubSeqLow", "SubSeq(<<1, 2>>, 0, 1) = <<1>>"),
        ("SubSeqHigh", "SubSeq(<<1, 2>>, 1, 3) = <<1, 2>>"),
        ("SubSeqOfEmpty", "SubSeq(<<>>, 1, 1) = <<>>"),
    ] {
        let (code, v) = check(name, "", next, "TRUE");
        assert_eq!(code, Some(255), "{name}: {v}");
        assert_eq!(v["result"], "error", "{name}: {v}");
        assert_eq!(v["error"]["action"], "Next", "{name}: {v}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{name}: {v}");
    }

    // TLC: "Error evaluating invariant Inv" once x = 1, exit 76
    let (code, v) = check("TailInv", "", "TRUE", "x = 1 => Len(Tail(<<>>)) = 0");
    assert_eq!(code, Some(76), "{v}");
    assert_eq!(v["error"]["kind"], "evaluation", "{v}");
    assert_eq!(v["error"]["invariant"], "Inv", "{v}");

    // TLC evaluates an ASSUME before any state and stops on its error, exit 10 here as there
    for (name, assume) in [
        ("TailAssume", "ASSUME Tail(<<>>) = <<>>"),
        ("SubSeqAssume", "ASSUME SubSeq(<<1>>, 1, 2) = <<1>>"),
        ("SubSeqLowAssume", "ASSUME SubSeq(<<1, 2>>, 0, 1) = <<1>>"),
        ("SubSeqOfEmptyAssume", "ASSUME SubSeq(<<>>, 1, 1) = <<>>"),
        ("TailFnAssume", "ASSUME Tail([i \\in 2..3 |-> i]) = <<3>>"),
        (
            "SubSeqFnAssume",
            "ASSUME SubSeq([i \\in 2..3 |-> i], 2, 1) = <<>>",
        ),
    ] {
        let (code, v) = check(name, assume, "TRUE", "TRUE");
        assert_eq!(code, Some(10), "{name}: {v}");
        assert_eq!(v["error"]["kind"], "assumption", "{name}: {v}");
    }
}

#[test]
fn valid_and_unreached_tail_and_subseq_pass_as_in_tlc() {
    // TLC passes both with 3 distinct states: an empty SubSeq range is <<>> whatever its
    // bounds, and an IF branch never taken is never evaluated
    let (code, v) = check(
        "SeqValid",
        "ASSUME SubSeq(<<1, 2, 3>>, 1, 3) = <<1, 2, 3>> /\\ Tail(<<1>>) = <<>>",
        "Tail(<<x, 1>>) = <<1>>",
        "SubSeq(<<>>, 1, 0) = <<>> /\\ SubSeq(<<1, 2>>, 2, 1) = <<>> /\\ SubSeq(<<1>>, 0, -1) = <<>> /\\ SubSeq(<<1, 2, 3>>, 2, 3) = <<2, 3>> /\\ Tail(<<1, 2>>) = <<2>>",
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["stats"]["distinct"], 3, "{v}");

    let (code, v) = check(
        "SeqUnreached",
        "",
        "(IF x = 99 THEN Tail(<<>>) ELSE <<>>) = <<>> /\\ (IF x = 99 THEN SubSeq(<<1>>, 1, 5) ELSE <<>>) = <<>>",
        "IF x = 99 THEN Len(Tail(<<>>)) = 0 /\\ Tail([i \\in 2..3 |-> i]) = <<3>> ELSE TRUE",
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 3, "{v}");
}

#[test]
fn reached_head_len_and_append_of_non_sequences_fail_as_in_tlc() {
    // TLC: "The argument of Len should be a sequence" and its kin for Head and Append, and
    // "Attempted to apply Head to the empty sequence", each before any state
    for (name, assume) in [
        ("LenRecAssume", "ASSUME Len([a |-> 1, b |-> 2]) = 2"),
        ("HeadFnAssume", "ASSUME Head([i \\in 2..3 |-> i]) = 2"),
        (
            "AppendFnAssume",
            "ASSUME Append([i \\in 2..3 |-> i], 4) = <<2, 3, 4>>",
        ),
        ("HeadEmptyAssume", "ASSUME Head(<<>>) = 1"),
    ] {
        let (code, v) = check(name, assume, "TRUE", "TRUE");
        assert_eq!(code, Some(10), "{name}: {v}");
        assert_eq!(v["error"]["kind"], "assumption", "{name}: {v}");
    }

    // the Sequences module's errors, which TLC 2026.11.28 exits 255 on in an action
    for (name, next) in [
        ("HeadEmptyNext", "Head(<<>>) = 1"),
        ("HeadFnNext", "Head([i \\in 2..3 |-> i]) = 2"),
        ("AppendFnNext", "Append([i \\in 2..3 |-> i], x) # <<>>"),
    ] {
        let (code, v) = check(name, "", next, "TRUE");
        assert_eq!(code, Some(255), "{name}: {v}");
        assert_eq!(v["error"]["action"], "Next", "{name}: {v}");
    }

    for (name, inv) in [
        ("LenRecInv", "x = 1 => Len([a |-> 1, b |-> 2]) = 2"),
        ("HeadEmptyInv", "x = 1 => Head(<<>>) = 1"),
    ] {
        let (code, v) = check(name, "", "TRUE", inv);
        assert_eq!(code, Some(76), "{name}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{name}: {v}");
    }
}

#[test]
fn valid_and_unreached_head_len_and_append_pass_as_in_tlc() {
    let (code, v) = check(
        "SeqOpsValid",
        "ASSUME Len(<<1, 2>>) = 2 /\\ Head([i \\in 1..2 |-> i + 5]) = 6 /\\ Append([i \\in 1..2 |-> i], 3) = <<1, 2, 3>>",
        "(IF x = 99 THEN Len([a |-> 1]) + Head([i \\in 2..3 |-> i]) + Len(Append([a |-> 1], 2)) + Head(<<>>) ELSE 0) = 0",
        "IF x = 99 THEN Len([a |-> x]) = 1 /\\ Head(<<>>) = 1 ELSE Head(<<x>>) = x",
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 3, "{v}");

    let (code, v) = check(
        "HeadUnreachedAssume",
        "ASSUME (IF FALSE THEN Head(<<>>) ELSE 0) = 0",
        "TRUE",
        "TRUE",
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
}

#[test]
fn non_function_in_a_function_set_fails_as_in_tlc() {
    // TLC: "Attempted to check if the value 0, which is not a TLC function value, is in the
    // set of functions", before any state
    for (name, assume) in [
        ("FnSetFinite", "ASSUME ~(0 \\in [{1} -> {7}])"),
        ("FnSetNat", "ASSUME ~(0 \\in [{1} -> Nat])"),
    ] {
        let (code, v) = check(name, assume, "TRUE", "TRUE");
        assert_eq!(code, Some(10), "{name}: {v}");
        assert_eq!(v["error"]["kind"], "assumption", "{name}: {v}");
    }

    // and on a runtime integer, in an invariant and in an action, against a domain known
    // only at run time too, and on a later tuple element the earlier ones leave reached
    for (name, inv) in [
        ("FnSetInvNat", "x = 1 => ~(x \\in [{1} -> Nat])"),
        ("FnSetInvFinite", "x = 1 => ~(x \\in [{1} -> {7}])"),
        ("FnSetInvRtDom", "x = 1 => ~(0 \\in [{x} -> {7}])"),
        (
            "FnSetInvRtDomEnum",
            "x = 1 => (LET y == IF x = 1 THEN 3 ELSE [i \\in {1} |-> 7] IN ~(y \\in [{x} -> {7}]))",
        ),
        (
            "FnSetInvLater",
            "x = 1 => ~(<<[i \\in {1} |-> 7], x>> \\in [1..2 -> [{1} -> {7}]])",
        ),
        (
            "FnSetInvProduct",
            "x = 1 => ~(<<x, 0>> \\in [{x} -> {7}] \\X [{x} -> {7}])",
        ),
    ] {
        let (code, v) = check(name, "", "TRUE", inv);
        assert_eq!(code, Some(76), "{name}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{name}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{name}: {v}");
    }
    let (code, v) = check("FnSetNext", "", "~(x \\in [{1} -> Nat])", "TRUE");
    assert_eq!(code, Some(75), "{v}");
    assert_eq!(v["error"]["action"], "Next", "{v}");

    // a runtime value that is no function in one state is TLC's error there
    let (code, v) = check(
        "FnSetEnum",
        "",
        "LET y == IF x = 0 THEN [i \\in {1} |-> 7] ELSE 3 IN y \\in [{1} -> {7}]",
        "TRUE",
    );
    assert_eq!(code, Some(75), "{v}");
    assert_eq!(v["error"]["action"], "Next", "{v}");
}

#[test]
fn functions_and_unreached_function_set_tests_pass_as_in_tlc() {
    let (code, v) = check(
        "FnSetValid",
        "ASSUME [i \\in {1} |-> 7] \\in [{1} -> {7}] /\\ (IF FALSE THEN ~(0 \\in [{1} -> Nat]) ELSE TRUE)",
        "(IF x = 99 THEN ~(x \\in [{1} -> Nat]) ELSE TRUE) /\\ LET y == IF x = 0 THEN [i \\in {1} |-> 7] ELSE [i \\in {1} |-> 8] IN ~(y \\in [{1} -> {7}]) \\/ x = 0",
        "IF x = 99 THEN ~(x \\in [{1} -> {7}]) ELSE TRUE",
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 3, "{v}");

    // TLC tests a function's values, and a tuple's parts, in order and stops at the first
    // outside, so a later one it cannot test is never reached
    let (code, v) = check(
        "FnSetShortCircuit",
        "",
        "TRUE",
        "~(<<<<x>>, x>> \\in [1..2 -> [{1} -> {7}]]) /\\ ~(<<[i \\in {x} |-> 8], 0>> \\in [{x} -> {7}] \\X [{x} -> {7}])",
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
}

/// Konnov's edges on each CPU backend: TLC fails computing the initial states on
/// `x = Tail(<<>>)` (exit 75, no state), and never evaluates `Head(Tail(<<>>))` in an `IF`
/// branch Init and Next do not take (3 generated, 3 distinct, depth 3)
#[test]
fn tail_of_empty_in_init_and_an_unreached_branch_match_tlc_on_each_backend() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let cases = [
        ("TailInit", "Init == x = Tail(<<>>)\nNext == UNCHANGED x"),
        (
            "HeadTailUnreached",
            "Init == x = IF FALSE THEN Head(Tail(<<>>)) ELSE 0\nNext == x < 2 /\\ x' = IF x > 10 THEN Head(Tail(<<>>)) ELSE x + 1",
        ),
    ];
    for (name, body) in cases {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Sequences\nVARIABLE x\n{body}\n====\n"
        );
        let tla = dir.path().join(format!("{name}.tla"));
        std::fs::write(&tla, spec).expect("write spec");
        std::fs::write(
            dir.path().join(format!("{name}.cfg")),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("write cfg");
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let out = run(&[
                "check",
                tla.to_str().expect("utf-8 path"),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            if name == "TailInit" {
                assert_eq!(out.status.code(), Some(75), "{backend}: {v}");
                assert_eq!(v["error"]["kind"], "init_evaluation", "{backend}: {v}");
                assert_eq!(v["trace"], serde_json::Value::Null, "{backend}: {v}");
            } else {
                assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
                assert_eq!(
                    harness::counts(&v),
                    (3, 3, 3),
                    "{backend}: generated, distinct, depth: {v}"
                );
            }
        }
    }
}
