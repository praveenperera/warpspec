#[path = "support/parity.rs"]
mod parity;

use parity::{Case, End};

const CFG: &str = "INIT Init NEXT Next CHECK_DEADLOCK FALSE";

#[test]
fn each_map_grows_its_own_vector() {
    Case::new(
        "ChainedMaps",
        r"EXTENDS Naturals, FiniteSets
VARIABLE n
Init == n = 0
Next == /\ n < 3
        /\ LET a == {x+n : x \in 1..8}
               b == {x+n : x \in a}
               c == {x+n : x \in b}
               d == {x+n : x \in c}
           IN Cardinality(d) = 8
        /\ n' = n + 1",
        CFG,
    )
    .max_set_size(10)
    .compiles(End::Pass, (4, 4, 4));
}

#[test]
fn powerset_conversion_reserves_capacity_but_mapping_grows() {
    for (name, set, end, counts) in [
        ("Reserve", r"TLCEval(SUBSET s)", End::Pass, (1, 2, 1)),
        (
            "Grow",
            r"{x : x \in SUBSET s}",
            parity::invariant_error("Inv"),
            (1, 1, 1),
        ),
    ] {
        Case::new(
            name,
            &format!(
                r"EXTENDS Naturals, FiniteSets, TLC
VARIABLE s
Init == s = 1..4
Next == s' = s
Inv == Cardinality({set}) = 16"
            ),
            "INIT Init NEXT Next INVARIANT Inv",
        )
        .max_set_size(10)
        .compiles(end, counts);
    }
}

#[test]
fn an_action_let_steps_each_alternative_of_its_fresh_function() {
    Case::new(
        "Branches",
        r"EXTENDS Naturals
VARIABLE x
Can(b) == LET R[i \in 0..2] == (i = 0) \/ (i > 0 /\ R[i-1]) \/ (i = 1)
          IN R[b]
Init == x = 0
Next == x < 2 /\ Can(x) /\ x' = x+1",
        CFG,
    )
    .compiles(End::Pass, (3, 4, 3));
}

#[test]
fn a_record_projection_preserves_the_set_entry_bound() {
    Case::new(
        "RecordProjection",
        r"EXTENDS Naturals, FiniteSets
VARIABLE n
Swap(r) == [right |-> r.left, left |-> r.right]
Init == n = 0
Next == /\ n < 2
        /\ LET a == {i % 2 : i \in 1..4} \ {n}
               b == {i+n : i \in a} \cup {3}
               r == Swap([left |-> b, right |-> a])
           IN Cardinality(r.right \ {3}) <= 2
        /\ n' = n+1",
        CFG,
    )
    .compiles(End::Pass, (3, 3, 3));
}

#[test]
fn a_primed_parameter_writes_each_callers_set() {
    Case::new(
        "WaitList",
        r"EXTENDS Naturals
VARIABLE s
Init == s = {}
Wait(ws, t) == ws' = ws \cup {t}
Next == \E t \in {1,2} : t \notin s /\ Wait(s,t)",
        CFG,
    )
    .compiles(End::Pass, (4, 5, 3));
}

#[test]
fn a_recursive_set_key_keeps_its_entry_bound() {
    Case::new(
        "BoundDifference",
        r"EXTENDS Naturals, FiniteSets
VARIABLE n
Count == LET C[S \in SUBSET (1..4)] == IF S = {} THEN 0 ELSE LET t == CHOOSE x \in S : TRUE IN n + C[S \ {t}]
         IN C[1..4]
Init == n = 0
Next == n < 2 /\ Count = n*4 /\ n' = n+1",
        CFG,
    )
    .compiles(End::Pass, (3, 3, 3));
}

#[test]
fn fairness_reads_the_fingerprinted_source_set() {
    let model = Case::new(
        "TemporalSets",
        r"EXTENDS Naturals
VARIABLE s
Add == s' = s \cup {1}
Spec == s = {} /\ [][Add]_s /\ WF_s(Add)
Live == <>(1 \in s)",
        "SPECIFICATION Spec PROPERTY Live",
    )
    .compiles(End::Pass, (2, 3, 2));
    assert!(
        model
            .package
            .traps()
            .iter()
            .all(|site| { site.reason != warpspec_gen::pipeline::TrapReason::SetCharge })
    );
}

#[test]
fn enabled_uses_an_independent_successor_after_an_assignment() {
    Case::new(
        "IndependentWitness",
        r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Other(i) == x >= 3 /\ x' = i
Next == /\ x' = x+1
        /\ x < 4
        /\ ~ENABLED Other(x+2)",
        CFG,
    )
    .compiles(End::Pass, (4, 4, 4));
}

#[test]
fn choosing_a_member_with_a_lambda_preserves_the_set_form() {
    Case::new(
        "ChoiceOfSet",
        r"EXTENDS Naturals
VARIABLE s
Pick(S, P(_)) == CHOOSE x \in S : P(x)
Init == s = {{1},{2}}
Next == /\ {2} \in s
        /\ s' = {Pick(s,LAMBDA x : 1 \in x)}",
        CFG,
    )
    .compiles(End::Pass, (2, 2, 2));
}

#[test]
fn flattening_charges_repeated_outer_and_inner_members() {
    for (name, sets) in [
        ("OuterCopies", r"((SUBSET s) \cup {{1,2},{1,2,3,4,5}})"),
        (
            "InnerCopies",
            r"{((SUBSET s) \cup (SUBSET s)), {{5},{6},{7}}}",
        ),
    ] {
        let case = Case::new(
            name,
            &format!(
                r"EXTENDS Naturals, FiniteSets
VARIABLE s
Init == s = 1..2
Next == s' = s
Inv == Cardinality(UNION {sets}) > 0"
            ),
            "INIT Init NEXT Next INVARIANT Inv",
        )
        .max_set_size(10);
        assert_eq!(
            case.compile_only().err(),
            Some(parity::Decline::Set),
            "{name}"
        );
    }
}

#[test]
fn a_mapped_tuple_carries_the_bound_on_its_set_field() {
    Case::new(
        "TupleMap",
        r"EXTENDS Naturals, FiniteSets
VARIABLE s
Init == s = 1..3
Next == s' = s
Inv == Cardinality({<<i,t>> \in {<<k,{x % 2 : x \in s}>> : k \in s} : t \cap {0} # {}}) = 3",
        "INIT Init NEXT Next INVARIANT Inv",
    )
    .max_set_size(10)
    .compiles(End::Pass, (1, 2, 1));
}

#[test]
fn a_filtered_initial_product_streams_its_rows() {
    Case::new(
        "Stream",
        r"EXTENDS Naturals
VARIABLE s
Can == [black : 0..4, white : 0..4]
Init == s \in {x \in Can : x.black + x.white \in 1..4}
Next == s' = s",
        CFG,
    )
    .max_set_size(10)
    .compiles(End::Pass, (14, 28, 1));
}
