//! A quantifier or filter over a runtime set of more members than the generator unrolls walks
//! them in a loop at run time, which must stop where TLC's walk stops: at the first witness or
//! counterexample, raising only the errors of the members TLC reaches, in TLC's order

use crate::support::{Verdict, assert_verdict, assert_verdicts};

/// `s` ranges over 1..300, a 300-member bitset, and every body reads `k`, so no member's body
/// folds to a constant and each quantifier and filter loops over the members at run time
const LOOPS: &str = r#"
---- MODULE M ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLES s, k
TypeOK == s \subseteq 1..300 /\ k \in 0..1
Init == s = {2} /\ k = 0
Start == s = {2, 150} /\ k = 0
Next == /\ k' = 1 - k
        /\ \/ 150 \notin s /\ s' = s \cup {150}
           \/ 2 \in s /\ s' = s \ {2}
Witness == s = {} \/ \E x \in s : x = 2 + k \/ x = 2 \/ 10 \div (x - 150) = k
Counter == \A x \in s : x # 2 + k /\ 10 \div (x - 150) # 7
Asserted == \A x \in s : x = 2 + k \/ x = 2 \/ Assert(x # 150, "boom")
Kept == Cardinality({y \in s : y + k > 100}) <= 1
Grow == /\ k' = 1 - k
        /\ \E i \in {150, 299} : i \notin s /\ s' = s \cup {i}
Spec == Init /\ [][Grow]_<<s, k>> /\ WF_<<s, k>>(Grow)
Reaches == <>(\E x \in s : x = 299 - k \/ x = 299)
Sevens == <>(\E x \in s : x > 150 + k /\ x % 7 = 0)
====
"#;

fn invariant(init: &str, inv: &str) -> String {
    format!("INIT {init}\nNEXT Next\nINVARIANT TypeOK {inv}\nCHECK_DEADLOCK FALSE\n")
}

fn property(prop: &str) -> String {
    format!("SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY {prop}\nCHECK_DEADLOCK FALSE\n")
}

/// TLC 2.19: in {2, 150} the witness 2 stops `\E` before 150 divides by zero, so the error is
/// raised only once 2 is gone, at {150} (exit 76)
#[test]
fn an_exists_loop_stops_at_its_first_witness() {
    assert_verdict(
        "runtime \\E",
        LOOPS,
        &invariant("Init", "Witness"),
        &[],
        Verdict::ErrorTrace(76, "s", &["{2}", "{2, 150}", "{150}"]),
    );
}

/// TLC 2.19: 2 fails `\A` in the initial state, and in {2, 150} it fails before 150 divides by
/// zero, so both stop on the violation (exit 12), not the error
#[test]
fn a_forall_loop_stops_at_its_first_counterexample() {
    assert_verdict(
        "runtime \\A",
        LOOPS,
        &invariant("Init", "Counter"),
        &[],
        Verdict::Violated(12, "Counter"),
    );
    assert_verdict(
        "runtime \\A past an error",
        LOOPS,
        &invariant("Start", "Counter"),
        &[],
        Verdict::Violated(12, "Counter"),
    );
}

/// TLC 2.19: the Assert on 150 fails once 150 joins 2, which no earlier member decides (exit 76)
#[test]
fn a_forall_loop_raises_a_failed_assert_where_tlc_does() {
    assert_verdict(
        "runtime \\A with Assert",
        LOOPS,
        &invariant("Init", "Asserted"),
        &[],
        Verdict::ErrorTrace(76, "s", &["{2}", "{2, 150}"]),
    );
}

/// TLC 2.19: 4 distinct states, 5 generated
#[test]
fn a_filter_loop_keeps_tlcs_members() {
    assert_verdict(
        "runtime filter",
        LOOPS,
        &invariant("Init", "Kept"),
        &[],
        Verdict::Ok(4, 5),
    );
}

/// TLC 2.19: `Reaches` holds over 4 distinct states and 5 generated, and `Sevens` fails, its
/// atom's loop finding no multiple of 7 past 150; `--compact` and `--spill` skip liveness
#[test]
fn liveness_atoms_loop_over_wide_sets() {
    assert_verdict(
        "runtime loop in a liveness atom",
        LOOPS,
        &property("Reaches"),
        &[],
        Verdict::Ok(4, 5),
    );
    assert_verdicts(
        "runtime loop in a violated liveness atom",
        LOOPS,
        &property("Sevens"),
        &[],
        Verdict::Violated(13, "Sevens"),
        Verdict::Ok(4, 5),
    );
}

/// TLC 2.19 raises the function-domain error at key 2 (exit 75), before the later Assert (76)
#[test]
fn a_runtime_loop_preserves_check_order_across_intervening_errors() {
    let spec = r#"
---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLES s, k
TypeOK == s \subseteq 1..300 /\ k \in 0..1
Init == s = {2} /\ k = 0
Next == UNCHANGED <<s, k>> /\
  \A x \in s :
    (x = 1 => Assert(k = 1, "first")) /\
    ([i \in {1} |-> TRUE][x]) /\
    Assert(k = 1, "last")
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    assert_verdict(
        "runtime loop check order",
        spec,
        cfg,
        &[],
        Verdict::ErrorTrace(75, "s", &["{2}"]),
    );
}

/// TLC 2.19 raises the function-domain error (exit 75) even when helper `P` was first staged
/// earlier under a guard before the wide-set runtime loop
#[test]
fn a_runtime_loop_restages_memoized_helpers_with_ordered_checks() {
    let spec = r#"
---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLES s, k, j
TypeOK == s \subseteq 1..300 /\ k \in 0..1 /\ j \in 1..2
Init == s = {2} /\ k = 0 /\ j = 2
P == (j = 1 => Assert(k = 1, "first")) /\
     ([i \in {1} |-> TRUE][j]) /\
     Assert(k = 1, "last")
Next == UNCHANGED <<s, k, j>> /\
        (k = 1 => P) /\
        \A x \in s : x + k < 500 /\ P
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    assert_verdict(
        "runtime loop memoized helper check order",
        spec,
        cfg,
        &[],
        Verdict::ErrorTrace(75, "s", &["{2}"]),
    );
}

/// TLC 2.19: 1 distinct state, 2 generated; a rejected loop attempt restores function
/// normalization tracking before member-by-member fallback
#[test]
fn a_rejected_runtime_loop_restores_function_normalization_state() {
    let spec = r#"
---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLES s, k
TypeOK == s \subseteq 1..300 /\ k \in 0..1
Init == s = {2} /\ k = 0
Next == UNCHANGED <<s, k>>
F == [i \in SUBSET {1}, j \in {1} |-> 0]
Inv ==
  (\A x \in s :
    IF x + x # 2 * x THEN F = F ELSE x + k < 500)
  /\ F[<<{}, 1, 2>>] = 0
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\n";
    assert_verdict(
        "rejected runtime loop restores fn_norms",
        spec,
        cfg,
        &[],
        Verdict::Ok(1, 2),
    );
}
