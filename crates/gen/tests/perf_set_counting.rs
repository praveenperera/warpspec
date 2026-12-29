//! Set enumeration, normalization and fault order under TLC's minimum vector capacity.
#[path = "support/parity.rs"]
mod parity;
use parity::{Case, Decline, End, rustc_agrees};
use warpspec_abi::FaultCause;

const CFG: &str = "INIT Init NEXT Next CHECK_DEADLOCK FALSE";

#[test]
fn normalization_fails_before_a_disabled_transition() {
    let mut models = Vec::new();
    for (name, rhs) in [
        ("Interval", r"(1..(Cardinality(seen)+1)) \cup {}"),
        ("Overlap", r"(1..Cardinality(seen)) \cup {1,11}"),
        ("Filtered", r"{i \in seen : TRUE} \cup {11}"),
        (
            "Product",
            r"CHOOSE elem \in {p \in ((1..4) \X (1..3)) : p[1]+p[2] > 2} : TRUE",
        ),
        ("Functions", r"CHOOSE elem \in [1..1 -> 1..11] : TRUE"),
        ("Map", r"{1 : i \in 1..11}"),
        ("RuntimeMap", r"{1 : i \in 1..(Cardinality(seen)+1)}"),
        ("Copies", r"{1,1,1,1,1,1,1,1,1,1,1} \cup {}"),
        ("Kept", r"{i \in 1..12 : i > 1}"),
    ] {
        models.push(
            Case::new(
                name,
                &format!(
                    r"EXTENDS Naturals, FiniteSets
VARIABLES seen, t
Init == seen = 1..10 /\ t = {{}}
Next == t' = ({rhs}) /\ FALSE /\ seen' = seen"
                ),
                CFG,
            )
            .tlc_ints()
            .max_set_size(10)
            .compiles(End::NextError, (1, 1, 1)),
        );
    }
    for model in &models {
        assert!(
            model
                .lir()
                .meta
                .sites
                .iter()
                .any(|site| site.fault.cause() == FaultCause::EvalError)
        );
    }
    rustc_agrees(&models.iter().collect::<Vec<_>>());
}

#[test]
fn a_streamed_filter_never_builds_its_input_product() {
    for (name, domain, n) in [
        ("Small", r"{p \in ((1..4) \X (1..3)) : p[1]+p[2] <= 4}", 6),
        ("Large", r"{p \in ((1..4) \X (1..3)) : p[1]+p[2] > 2}", 11),
        ("Records", r"{p \in [a:0..3,b:0..3] : p.a+p.b <= 3}", 10),
    ] {
        Case::new(
            name,
            &format!(
                r"EXTENDS Naturals
VARIABLE x
Init == x \in {domain}
Next == x' = x"
            ),
            CFG,
        )
        .max_set_size(10)
        .compiles(End::Pass, (n, 2 * n, 1));
    }
}

#[test]
fn separated_conditional_products_preserve_assignment_order() {
    Case::new(
        "Lengths",
        r"EXTENDS Naturals
VARIABLE x
Words(n) == IF n = 0 THEN {<<>>} ELSE [1..n -> 0..1]
Init == x \in UNION {Words(n) : n \in 0..2}
Next == UNCHANGED x
Inv == x \in UNION {Words(n) : n \in 0..2}",
        "INIT Init NEXT Next INVARIANT Inv",
    )
    .compiles(End::Pass, (7, 14, 1));
}

#[test]
fn a_universal_test_on_votes_is_independent_of_walk_order() {
    Case::new(
        "Votes",
        r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ (\A q \in SUBSET (1..2) : q \subseteq (1..3)) /\ x' = x + 1",
        CFG,
    )
    .compiles(End::Pass, (3, 3, 3));
}

#[test]
fn a_failing_body_precedes_the_vector_growth_check() {
    let model = Case::new(
        "FirstError",
        r"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = {1 \div (11-i) : i \in 1..11} /\ FALSE",
        CFG,
    )
    .max_set_size(10)
    .compiles(End::NextError, (1, 1, 1));
    assert!(
        model
            .lir()
            .meta
            .sites
            .iter()
            .any(|site| site.fault.cause() == FaultCause::ModuleError)
    );
}

#[test]
fn overlapping_products_cannot_be_flattened_for_assignment() {
    Case::new(
        "OverlapOrder",
        r"EXTENDS Naturals
VARIABLE x
Init == x \in UNION {[1..1 -> 1..2], [1..1 -> 2..3]}
Next == UNCHANGED x",
        CFG,
    )
    .declines(End::Pass, (3, 7, 1), Decline::Identity);
}

#[test]
fn a_filter_charges_only_members_that_pass() {
    Case::new(
        "KeptLimit",
        r"EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == Cardinality({i \in 1..12 : i > x+2}) <= 10 /\ x' = 1",
        CFG,
    )
    .max_set_size(10)
    .compiles(End::Pass, (2, 3, 2));
}

#[test]
fn a_pointwise_choice_uses_the_least_satisfying_range_member() {
    Case::new(
        "Pointwise",
        r"EXTENDS Naturals, FiniteSets
CONSTANT Nodes
VARIABLE x
Choice == CHOOSE f \in [Nodes -> SUBSET Nodes] : \A k \in Nodes : Cardinality(f[k]) = 2
Init == x = 0
Next == Choice[1] = {1,2} /\ x' = 1",
        "CONSTANT Nodes = {1,2,3,4} INIT Init NEXT Next",
    )
    .compiles(End::Pass, (2, 3, 2));
}

#[test]
fn a_raw_receiver_counts_only_entries_that_survive() {
    for (name, rhs, end) in [
        ("Outside", r"{x,x,x,x,x,x} \cup {3,4,5,6,7}", End::NextError),
        ("Overlap", r"{x,x,x,x,x,x} \cup {1,2,3,4,5}", End::Pass),
        (
            "MapGrowth",
            r"{1 : i \in 1..(4*x+4)} \cup {2,3,4}",
            End::NextError,
        ),
        (
            "MapOverlap",
            r"{1 : i \in 1..(4*x+4)} \cup {1,2}",
            End::Pass,
        ),
        ("OnlyRight", r"{2} \cup {1,1,1,1,1,1,1,1,1,1,1}", End::Pass),
    ] {
        Case::new(
            name,
            &format!(
                r"EXTENDS Naturals
VARIABLES x,t
Init == x \in {{1,2}} /\ t = {{}}
Next == x = 1 /\ t' = ({rhs}) /\ FALSE /\ x' = x"
            ),
            CFG,
        )
        .tlc_ints()
        .max_set_size(10)
        .compiles(end, (2, 2, 1));
    }
}

#[test]
fn filtering_a_raw_receiver_can_keep_duplicates() {
    for op in [r"\cap {1}", r"\ {2}"] {
        Case::new(
            "Repeated",
            &format!(
                r"EXTENDS Naturals
VARIABLE t
Init == t = {{}}
Next == t' = ({{1,1,1,1,1,1,1,1,1,1,1}} {op}) /\ FALSE"
            ),
            CFG,
        )
        .tlc_ints()
        .max_set_size(10)
        .declines(End::NextError, (1, 1, 1), Decline::Set);
    }
}
