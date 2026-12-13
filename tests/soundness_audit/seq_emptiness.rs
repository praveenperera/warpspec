//! TLC's `Seq(S)` is never empty: its Sequences user object answers `isEmpty()` by its bound,
//! which `Seq` sets to 2^31 - 1, rather than failing. So `[Seq(S) -> R]` has one member for
//! a singleton `R` and none for an empty one, where warpspec once stopped with an evaluation
//! error TLC does not raise

use crate::support::{
    BACKENDS, Verdict, assert_verdict, assert_verdict_past, check_modes, stopped_counts,
};

/// TLC 2026.11.28 passes every ASSUME (exit 0, 1 distinct and 2 generated states)
#[test]
fn a_function_set_over_seq_is_sized_as_in_tlc() {
    let tla = "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLE x\nASSUME Cardinality([Seq({}) -> {0}]) = 1\nASSUME Cardinality([Seq({1}) -> {}]) = 0\nASSUME IsFiniteSet([Seq({}) -> {1, 2}])\nInit == x = 0\nNext == UNCHANGED x\n====\n";
    assert_verdict(
        "constant",
        tla,
        "INIT Init\nNEXT Next\n",
        &[],
        Verdict::Ok(1, 2),
    );
}

/// The same sizes on a state, which TLC 2026.11.28 passes (exit 0, 2 distinct and 3
/// generated states): tier 0 checks it, and the compiled tiers refuse the infinite domain
#[test]
fn a_states_function_set_over_seq_is_sized_as_in_tlc() {
    let tla = "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == Cardinality([Seq({}) -> {x}]) = 1 /\\ Cardinality([Seq({x}) -> {}]) = 0\n====\n";
    assert_verdict_past(
        "state",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[],
        Verdict::Refused,
        Verdict::Ok(2, 3),
    );
}

/// TLC 2026.11.28 accepts the empty slice (exit 0, 3 generated, 2 distinct) and
/// rejects the nonempty slice at x = 1 (exit 76, 2 generated, 2 distinct)
#[test]
fn empty_logs_keep_subsequence_bounds() {
    let tla = r"---- MODULE M ----
EXTENDS Integers, Sequences
VARIABLES logs, x
Init == logs = [i \in 1..2 |-> <<>>] /\ x = 0
Next == UNCHANGED logs /\ x' = 1 - x
TypeOK == logs \in [1..2 -> {<<>>}] /\ x \in 0..1
Indices == [i \in 1..Len(logs[1]) |-> i]
Empty == SubSeq(Indices, 1, 0) = <<>>
PastEnd == SubSeq(Indices, 1, x) = <<>>
====
";
    for (inv, exit, generated) in [("Empty", 0, 3), ("PastEnd", 76, 2)] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANTS TypeOK {inv}\n");
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            for (mode, (code, v)) in check_modes(tla, &cfg, &[], backend) {
                let at = format!("{inv} {mode}: {v}");
                assert_eq!(code, Some(exit), "{at}");
                assert_eq!(stopped_counts(&v), (2, generated, 2), "{at}");
                if exit == 0 {
                    assert!(v["trace"].is_null(), "{at}");
                } else {
                    let trace: Vec<_> = v["trace"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|s| &s["vars"])
                        .collect();
                    assert_eq!(
                        trace,
                        [
                            &serde_json::json!({"logs":[[],[]], "x":0}),
                            &serde_json::json!({"logs":[[],[]], "x":1}),
                        ],
                        "{at}"
                    );
                }
            }
        }
    }
}
