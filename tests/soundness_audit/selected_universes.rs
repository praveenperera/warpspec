//! An operator applied to each value a runtime set may hold gives one result for each, and
//! the generator selects among them by the set's code. Gathering a long run of those results
//! into one universe, rather than rebuilding the union at each member, must keep every
//! member and the code each one maps to. Every verdict and count here was confirmed with
//! TLC 2026.11.28

use crate::support::{Verdict, assert_verdict};

/// Two sets over 1..3 that grow one element a step, with `inv` over orderings of each (small
/// enough for the compact and spilled runs' fixed table)
fn spec(inv: &str) -> String {
    format!(
        "---- MODULE M ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLES a, b
RECURSIVE OrderSet(_)
OrderSet(S) == IF S = {{}} THEN <<>> ELSE LET e == CHOOSE e \\in S : TRUE IN Append(OrderSet(S \\ {{e}}), e)
Init == a = {{}} /\\ b = {{}}
Next == \\/ \\E x \\in 1..3 : x \\notin a /\\ a' = a \\cup {{x}} /\\ UNCHANGED b
        \\/ \\E x \\in 1..3 : x \\notin b /\\ b' = b \\cup {{x}} /\\ UNCHANGED a
Inv == {inv}
====
"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// The concatenation selects among an ordering for each of the 8 values `a` may hold and
/// one for each of `b`: TLC finds 64 distinct states, 193 generated, and every length
/// matches, so a member lost or mapped to another's code shows as a violation
#[test]
fn a_selection_over_each_member_keeps_every_member() {
    assert_verdict(
        "concatenated_orderings",
        &spec("Len(OrderSet(a) \\o OrderSet(b)) = Cardinality(a) + Cardinality(b)"),
        CFG,
        &[],
        Verdict::Ok(64, 193),
    );
}

/// A length of 5 is reached only once one set is full and the other holds two: TLC stops there,
/// so the selection still tells the longest results from the rest
#[test]
fn a_selection_over_each_member_finds_the_one_violating_member() {
    assert_verdict(
        "concatenated_orderings_violated",
        &spec("Len(OrderSet(a) \\o OrderSet(b)) < 5"),
        CFG,
        &[],
        Verdict::Violated(12, "Inv"),
    );
}

/// A conditional that sometimes takes a fixed sequence breaks the run of selected results:
/// TLC finds 64 distinct states, 193 generated
#[test]
fn a_selection_broken_by_a_fixed_arm_keeps_every_member() {
    assert_verdict(
        "orderings_beside_a_fixed_arm",
        &spec(
            "Len(IF 3 \\in a THEN <<0>> \\o OrderSet(b) ELSE OrderSet(a) \\o OrderSet(b)) <= Cardinality(a) + Cardinality(b) + 1",
        ),
        CFG,
        &[],
        Verdict::Ok(64, 193),
    );
}
