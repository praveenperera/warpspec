//! Set enumeration, normalization and fault order under TLC's minimum vector capacity.
#[path = "support/parity.rs"]
mod parity;
use parity::{Case, Compiled, Decline, End, rustc_agrees};
use warpspec_abi::{FaultCause, TrapReason};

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

/// Exits and counts are those of TLC 2026.11.28 with `-maxSetSize 10`
#[test]
fn copied_repeats_count_toward_the_limit() {
    let mut models = Vec::new();
    for (name, set, end, counts) in [
        (
            "Fits",
            r"{n,n,n,n,n,n,n,n} \cup {4,5}",
            End::Pass,
            (4, 4, 4),
        ),
        (
            "Union",
            r"{n,n,n,n,n,n,n,n,n} \cup {4,5}",
            End::NextError,
            (1, 1, 1),
        ),
        (
            "Meet",
            r"({n,n,n,n,n,n,n,n,n} \cap 0..5) \cup {4,5}",
            End::NextError,
            (1, 1, 1),
        ),
        (
            "Listed",
            r"{i \in {n,n,n,n,n,n,n,n,n} : i < 5} \cup {4,5}",
            End::Pass,
            (4, 4, 4),
        ),
        (
            "Later",
            r"{n,n,n,n,n,n,n,n,3} \cup (4..(4+n))",
            End::NextError,
            (2, 2, 2),
        ),
    ] {
        models.push(
            Case::new(
                name,
                &format!(
                    r"EXTENDS Naturals, FiniteSets
VARIABLE n
Init == n = 0
Next == n < 3 /\ Cardinality({set}) < 30 /\ n' = n + 1"
                ),
                CFG,
            )
            .max_set_size(10)
            .compiles(end, counts),
        );
    }
    rustc_agrees(&models.iter().collect::<Vec<_>>());
}

/// A step that builds `set` at `n` of 0, 1 and 2
fn building(name: &str, set: &str) -> Case {
    Case::new(
        name,
        &format!(
            r"EXTENDS Naturals, FiniteSets, FiniteSetsExt
VARIABLE n
Add(s, acc) == acc \cup s
Init == n = 0
Next == n < 3 /\ Cardinality({set}) < 30 /\ n' = n + 1"
        ),
        CFG,
    )
}

/// Exits and counts are those of TLC 2026.11.28, with `-maxSetSize 10` where the limit is lowered.
/// A set no bound keeps under the limit stops the step TLC stops at
#[test]
fn chosen_folded_and_united_sets_keep_their_entry_bounds() {
    let choice =
        |copies: &str, at: u32| format!(r"(IF n = {at} THEN {{{copies}}} ELSE {{n}}) \cup {{4,5}}");
    let folded = r"FoldSet(Add, {}, {{1}, {n}, {3}}) \cup {4,5}";
    let united = r"(UNION {{0, n}, {n, 2}}) \cup {4,5}";
    let compiled = [
        building("ChoiceFits", &choice("n,n,n,n,n,n,n,n", 0))
            .max_set_size(10)
            .compiles(End::Pass, (4, 4, 4)),
        building("ChoiceLater", &choice("n,n,n,n,n,n,n,n,n", 2))
            .max_set_size(10)
            .compiles(End::NextError, (3, 3, 3)),
        building("UnionFits", united)
            .max_set_size(10)
            .compiles(End::Pass, (4, 4, 4)),
        building("Folded", folded).compiles(End::Pass, (4, 4, 4)),
    ];
    rustc_agrees(&compiled.iter().collect::<Vec<_>>());

    for (name, set, counts) in [
        (
            "FoldedOver",
            "FoldSet(Add, {}, {0..5, 6..(8+n)})",
            (3, 3, 3),
        ),
        (
            "UnionOver",
            "UNION {{0,1,2,3,4,5}, {6,7,8,9,10,n}}",
            (1, 1, 1),
        ),
        ("UnionLater", "UNION {{0,1,2,3,4,5}, 6..(8+n)}", (3, 3, 3)),
    ] {
        let model = building(name, set)
            .max_set_size(10)
            .compiles(End::NextError, counts);
        let traps = model.package.traps();
        assert!(
            traps.iter().any(|at| at.reason == TrapReason::SetCharge),
            "{name}: {traps:?}"
        );
        rustc_agrees(&[&model]);
    }
}

/// No step fills `queue`, so its elements have no sort of their own
#[test]
fn reads_of_a_queue_no_step_fills_still_compile() {
    let model = Case::new(
        "NeverFilled",
        r#"EXTENDS Naturals, Sequences
VARIABLES n, queue
Init == n = 0 /\ queue = [p \in 1..2 |-> <<>>]
Next == \/ n < 2 /\ n' = n + 1 /\ UNCHANGED queue
        \/ \E p \in 1..2 : /\ queue[p] # <<>>
                           /\ Head(queue[p]).kind = "add"
                           /\ n' = Head(queue[p]).by
                           /\ queue' = [queue EXCEPT ![p] = Tail(@)]
Inv == \A p \in 1..2 : \A i \in 1..Len(queue[p]) : queue[p][i] \in {n}"#,
        "INIT Init NEXT Next INVARIANT Inv CHECK_DEADLOCK FALSE",
    )
    .compiles(End::Pass, (3, 3, 3));
    rustc_agrees(&[&model]);
}

/// Exits and counts are those of TLC 2026.11.28 with `-maxSetSize 10`. `SelectSeq` lists what
/// it keeps, and `@@` the keys of both functions, in a vector that grows an entry at a time
#[test]
fn vectors_module_operators_grow_stop_past_the_limit() {
    let step = |name: &str, guard: &str| {
        Case::new(
            name,
            &format!(
                r"EXTENDS Naturals, Sequences, TLC
VARIABLE n
Init == n = 0
Next == n < 3 /\ ({guard}) /\ n' = n + 1"
            ),
            CFG,
        )
        .max_set_size(10)
    };
    let models: Vec<Compiled> = [
        (
            "KeptFits",
            r"Len(SelectSeq([i \in 1..12 |-> i + n], LAMBDA a: a > n + 2)) = 10",
        ),
        (
            "MergeFits",
            r"DOMAIN ([i \in 1..9 |-> i + n] @@ ((11 + n) :> 0)) # {}",
        ),
        (
            "MergeSame",
            r"DOMAIN ([i \in 1..10 |-> i] @@ (10 :> 0)) = 1..10",
        ),
        (
            "MergeKeyHeld",
            r"([i \in 1..10 |-> i + n] @@ ((1 + n) :> 0)) # <<>>",
        ),
        (
            "MergeEqualDomains",
            r"DOMAIN ([i \in 1..10 |-> i + n] @@ [i \in 1..10 |-> n]) # {}",
        ),
    ]
    .into_iter()
    .map(|(name, guard)| step(name, guard).compiles(End::Pass, (4, 4, 4)))
    .collect();
    let arena_free: Vec<_> = (models.iter())
        .filter(|m| !m.lir().meta.runtime && m.lir().intern.is_none())
        .collect();
    assert!(!arena_free.is_empty());
    rustc_agrees(&arena_free);
    for (name, guard, reached) in [
        (
            "KeptOver",
            r"Len(SelectSeq([i \in 1..12 |-> i + n], LAMBDA a: a > 5 - n)) < 12",
            3,
        ),
        (
            "MergeOver",
            r"DOMAIN ([i \in 1..(8 + n) |-> i] @@ (0 :> 1)) # {}",
            3,
        ),
        (
            "MergeKeyLost",
            r"([i \in 1..10 |-> i + n] @@ ((10 + n) :> 0)) # <<>>",
            2,
        ),
        (
            "MergeApplied",
            r"([i \in 1..10 |-> 1 + n] @@ (11 :> 1))[11] = 1",
            1,
        ),
        (
            "MergeAppliedElsewhere",
            r"([i \in 1..10 |-> 1 + n] @@ (11 :> 1))[1] > 0",
            1,
        ),
        (
            "KeptNow",
            r"Len(SelectSeq(<<1,2,3,4,5,6,7,8,9,10,11>>, LAMBDA a: TRUE)) = 11",
            1,
        ),
        (
            "MergeNow",
            r"DOMAIN ([i \in 1..10 |-> i] @@ (11 :> 0)) = 1..11",
            1,
        ),
        (
            "MergeNowCompared",
            r"([i \in 1..10 |-> 1] @@ (11 :> 1)) # <<>>",
            1,
        ),
        (
            "MergeNowApplied",
            r"([i \in 1..10 |-> 1] @@ (11 :> 1))[11] = 1",
            1,
        ),
    ] {
        let model = step(name, guard).compiles(End::NextError, (reached, reached, reached));
        let traps = model.package.traps();
        assert!(
            traps.iter().any(|at| at.reason == TrapReason::SetCharge),
            "{name}: {traps:?}"
        );
    }
}

/// Counts are those of TLC 2026.11.28. `TLCEval` lists a powerset, so a union of two such sets
/// is one enumeration, while a union with a set TLC keeps lazily gives each side's members
#[test]
fn a_union_of_converted_sets_gives_each_member_once() {
    let choosing = |name: &str, set: &str, generated| {
        Case::new(
            name,
            &format!(
                r"EXTENDS Naturals, TLC
VARIABLE x
Init == x = {{}}
Next == x' \in ({set})"
            ),
            CFG,
        )
        .compiles(End::Pass, (4, generated, 2));
    };
    for (name, set, generated) in [
        ("One", r"(SUBSET {1,2}) \cup TLCEval(SUBSET {1,2})", 33),
        ("Neither", r"(SUBSET {1,2}) \cup (SUBSET {1,2})", 33),
        (
            "Both",
            r"TLCEval(SUBSET {1,2}) \cup TLCEval(SUBSET {1,2})",
            17,
        ),
        ("Whole", r"TLCEval((SUBSET {1,2}) \cup (SUBSET {1,2}))", 17),
        (
            "Listed",
            r"TLCEval({{}, {1}}) \cup TLCEval({{}, {1}, {2}, {1,2}})",
            17,
        ),
    ] {
        choosing(name, set, generated);
    }
}
