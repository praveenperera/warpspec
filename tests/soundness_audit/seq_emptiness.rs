//! TLC's `Seq(S)` is never empty: its Sequences user object answers `isEmpty()` by its bound,
//! which `Seq` sets to 2^31 - 1, rather than failing. So `[Seq(S) -> R]` has one member for
//! a singleton `R` and none for an empty one, where warpspec once stopped with an evaluation
//! error TLC does not raise

use crate::support::{Verdict, assert_verdict, assert_verdict_past};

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
