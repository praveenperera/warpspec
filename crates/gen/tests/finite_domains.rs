//! One-worker TLC counts for closed scalar domains, whole histories and symmetry

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Decline, End, invariant_error, on_checker_stack};
use warpspec_gen::pipeline::{Sort, VarRepr};

#[test]
fn mixed_keys_keep_their_kind_and_skip_absent_updates() {
    on_checker_stack(|| {
        let model = Case::new(
            "Symbols",
            r#"EXTENDS Naturals
CONSTANT a, b
VARIABLES pc, key, color, seen
Domain == {a,"a"}
Init == /\ pc = [i \in Domain |-> "run"]
        /\ key = a /\ color = a /\ seen = {}
Next == /\ pc' = [pc EXCEPT ![key] = "done", ![b] = 1 \div 0]
        /\ key' = IF key = a THEN "a" ELSE a
        /\ color' = IF color = a THEN "a" ELSE a
        /\ seen' = seen \cup {[color |-> color]}
Inv == /\ pc[key] \in {"run", "done"}
       /\ key = color /\ color \in Domain
       /\ (color = "a") = (color /= a)
       /\ (key \in {a}) = (key = a)
       /\ (key \in {"a"}) = (key = "a")
       /\ seen \subseteq [color : Domain]
       /\ (CHOOSE x \in Domain : TRUE) = a"#,
            "CONSTANT a = a
CONSTANT b = b
INIT Init
NEXT Next
INVARIANT Inv",
        )
        .compiles(End::Pass, (4, 5, 4));
        let vars = &model.package.plan().schema.vars;
        assert!(matches!(&vars[0].sort, Sort::Function { dom, .. } if **dom == Sort::Symbol));
        assert!(matches!(&vars[3].repr, VarRepr::BitSet { universe, .. } if universe.len()==2));
        Case::new(
            "Absent",
            r#"CONSTANT a, b
VARIABLES pc, key
Init == pc = [i \in {a, "a"} |-> "run"] /\ key = a
Next == /\ key' = b /\ pc' = [pc EXCEPT ![a] = pc[key]]"#,
            "CONSTANT a = a
CONSTANT b = b
INIT Init
NEXT Next",
        )
        .compiles(End::NextError, (2, 2, 2));
    });
}

#[test]
fn mixed_values_follow_choice_and_reject_numeric_order() {
    on_checker_stack(|| {
        Case::new(
            "Choice",
            r#"CONSTANT a
VARIABLE x
Init == x = a
Next == x' = IF x = a THEN "a" ELSE a
Inv == (CHOOSE y \in {x, a} : TRUE) = a"#,
            "CONSTANT a = a
INIT Init
NEXT Next
INVARIANT Inv",
        )
        .compiles(End::Pass, (2, 3, 2));
        Case::new(
            "Order",
            r#"EXTENDS Naturals
CONSTANT a
VARIABLE x
Init == x = a
Next == x' = IF x = a THEN "a" ELSE a
Inv == x < 3"#,
            "CONSTANT a = a
INIT Init
NEXT Next
INVARIANT Inv",
        )
        .compiles(invariant_error("Inv"), (1, 1, 1));
        Case::new(
            "Sorted",
            r#"EXTENDS Naturals, TLC
CONSTANT a
VARIABLE x
Init == x = a
Next == x' = IF x = a THEN "a" ELSE a
Less(l,r) == l < r
Inv == SortSeq(<<x, a>>, Less)[1] = a"#,
            "CONSTANT a = a
INIT Init
NEXT Next
INVARIANT Inv",
        )
        .declines(invariant_error("Inv"), (1, 1, 1), Decline::Feature);
    });
}

#[test]
fn whole_histories_test_members_in_order() {
    on_checker_stack(|| {
        Case::new(
            "History",
            r#"EXTENDS Naturals, Sequences
CONSTANT None, Readers
VARIABLES h, slot
Init == h = [r \in Readers |-> <<>>] /\ slot = None
Next == \E r \in Readers :
    /\ Len(h[r]) < 3
    /\ h' = [h EXCEPT ![r] = Append(@, slot)]
    /\ slot' = IF slot = None THEN 0 ELSE None
Inv == /\ slot \in Nat \cup {None}
       /\ \A r \in Readers : (h[r] \in Seq(Nat)) = (\A i \in 1..Len(h[r]) : h[r][i] /= None)"#,
            "CONSTANT None = None
CONSTANT Readers = {a, b}
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv",
        )
        .compiles(End::Pass, (58, 63, 7));
        Case::new(
            "BadHistory",
            r#"EXTENDS Naturals, Sequences
CONSTANT R
VARIABLE h
Init == h = [r \in R |-> <<>>]
Next == \E r \in R :
    /\ Len(h[r]) < 2
    /\ h' = [h EXCEPT ![r] = Append(@, IF Len(@) = 0 THEN 1 ELSE "bad")]
Inv == \A r \in R : h[r] \in Seq(Nat)"#,
            "CONSTANT R = {a}
INIT Init
NEXT Next
INVARIANT Inv",
        )
        .compiles(invariant_error("Inv"), (3, 3, 3));
    });
}

#[test]
fn symmetry_renames_live_entries_and_keeps_padding_zero() {
    on_checker_stack(|| {
        Case::new(
            "Orbit",
            r#"EXTENDS Naturals, Sequences, TLC
CONSTANT N, Empty
VARIABLES log, lease
Sym == Permutations(N)
Init == log = [n \in N |-> <<>>] /\ lease = Empty
Next == \E n, m \in N :
    /\ Len(log[n]) < 2
    /\ log' = [log EXCEPT ![n] = Append(@, m)]
    /\ lease' = [owner |-> n, count |-> Len(log[n]) + 1]
Inv == lease = Empty \/ Len(log[lease.owner]) = lease.count"#,
            "CONSTANT N = {a,b,c}
CONSTANT Empty = Empty
INIT Init
NEXT Next
INVARIANT Inv
SYMMETRY Sym
CHECK_DEADLOCK FALSE",
        )
        .compiles(End::Pass, (1028, 2686, 7));
    });
}

#[test]
fn fairness_sees_both_symbol_kinds() {
    on_checker_stack(|| {
        Case::new(
            "Fair",
            r#"CONSTANT a
VARIABLE x
Init == x = a
Next == x' = IF x = a THEN "a" ELSE a
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == []<>(x = "a")"#,
            "CONSTANT a = a
SPECIFICATION Spec
PROPERTY Live",
        )
        .compiles(End::Pass, (2, 3, 2));
    });
}
