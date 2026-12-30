//! Finite tuple domains, symmetry and bounded loops in the search
#[path = "support/parity.rs"]
mod parity;

use std::collections::HashSet;

use parity::{Case, Decline, End, invariant_error};
use warpspec_gen::pipeline::VarRepr;

#[test]
fn bounded_search_loops_keep_initial_constraints_concrete() {
    // expanding the nested invariant exceeds the node budget, but the initial
    // constraint still needs its full quantifier to decide which states to keep
    Case::new(
        "Retry",
        r"EXTENDS Naturals
VARIABLE x
Init == x \in 0..2
Next == x' = (x + 2) % 6
Bound == \A i \in 1..20 : x < i + 5
Inv == \A i \in 1..32 : \A j \in 1..32 : \A k \in 1..32 : x < i + j + k + 3",
        "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Inv\n",
    )
    .compiles(End::Pass, (6, 9, 3));
}

fn pairs(body: &str) -> Case {
    Case::new(
        "Pairs",
        &format!(
            "EXTENDS Naturals, TLC\nCONSTANT Nodes\nVARIABLE f\nSym == Permutations(Nodes)\n{body}"
        ),
        "CONSTANT Nodes = {a,b,c}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nINVARIANT TypeOK\n",
    )
}

#[test]
fn all_six_images_move_the_key_and_its_value_together() {
    // each off-diagonal edge identifies a unique permutation of three nodes
    let model = pairs(
        r"Init == \E i,j \in Nodes : i # j /\ f = [k,l \in Nodes |-> IF k = i /\ l = j THEN j ELSE k]
Next == UNCHANGED f
TypeOK == f \in [Nodes \X Nodes -> Nodes]",
    ).compiles(End::Pass, (1, 7, 1));
    let repr = &model.package.plan().schema.vars[0].repr;
    assert!(
        matches!(repr, VarRepr::Function { keys, .. } if keys.len() == 9),
        "{repr:?}"
    );
    let (states, keys): (HashSet<_>, HashSet<_>) = model.keyed_initial_states().into_iter().unzip();
    assert_eq!((states.len(), keys.len()), (6, 1));
}

#[test]
fn membership_checks_the_product_and_every_value() {
    pairs(
        r"Init == f = [i,j \in Nodes |-> i # j]
Next == UNCHANGED f
TypeOK == /\ f \notin [Nodes \X {} -> BOOLEAN]
          /\ f \notin [Nodes \X Nodes -> {FALSE}]
          /\ f \in [Nodes \X Nodes -> BOOLEAN]",
    )
    .compiles(End::Pass, (1, 2, 1));
}

#[test]
fn a_product_needs_listed_comparable_factors() {
    let case = |factor: &str| {
        pairs(&format!(
            r"Init == f = [i,j \in Nodes |-> FALSE]
Next == \E i,j \in Nodes : f' = [f EXCEPT ![i,j] = ~@]
TypeOK == f \in [{factor} \X Nodes -> BOOLEAN]"
        ))
    };
    case("Nat").declines(invariant_error("TypeOK"), (1, 1, 1), Decline::Feature);
    case("{1, TRUE}").declines(invariant_error("TypeOK"), (1, 1, 1), Decline::Identity);
}

fn interval_product(init: &str, inv: &str) -> Case {
    Case::new(
        "Product",
        &format!(
            r"EXTENDS Naturals
VARIABLE f
Init == f = [i \in {init}, j \in 1..3 |-> i + j]
Next == UNCHANGED f
Inv == {inv}"
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
}

#[test]
fn product_membership_checks_keys_before_range_in_key_order() {
    interval_product(
        "1..2",
        r"/\ f \in [(1..2) \X (1..3) -> 2..5]
       /\ f \in [{2,1} \X (1..3) -> 2..5]
       /\ f \notin [(1..2) \X (2..1) -> BOOLEAN]
       /\ f \notin [(1..2) \X (1..3) -> 2..4]
       /\ f \notin [(1..2) \X (1..2) -> SUBSET {1}]",
    )
    .compiles(End::Pass, (1, 2, 1));
    interval_product("1..0", r"f \in [(1..65) \X (1..64) \X (2..1) -> Nat]")
        .compiles(End::Pass, (1, 2, 1));
    interval_product("1..2", r"f \in [(1..2) \X (1..3) -> SUBSET {1}]")
        .compiles(invariant_error("Inv"), (1, 1, 1));
}

#[test]
fn product_domain_bounds_each_interval_and_the_total() {
    for domain in [r"(1..4097) \X (1..1)", r"(1..65) \X (1..64)"] {
        interval_product("1..2", &format!(r"f \notin [{domain} -> Nat]")).declines(
            End::Pass,
            (1, 2, 1),
            Decline::Resource,
        );
    }
}

#[test]
fn a_view_must_cover_a_stored_guard_with_multiple_paths() {
    let case = |view: &str| {
        Case::new("StoredGuard", &format!(r"EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS p1, p2
VARIABLES a, f, x
Perms == Permutations({{p1, p2}})
Init == a \in {{p1, p2}} /\ x = 0 /\ f = [S \in SUBSET {{1}} |-> TRUE \/ TRUE]
Next == x < 3 /\ f[{{}}] /\ x' = x + 1 /\ UNCHANGED <<a, f>>
View == {view}"),
            "CONSTANTS p1 = p1 p2 = p2\nINIT Init\nNEXT Next\nSYMMETRY Perms\nVIEW View\nCHECK_DEADLOCK FALSE\n",
        ).compile_only()
    };
    for view in ["x", "<<a, x>>"] {
        assert_eq!(case(view).err(), Some(Decline::Identity));
    }
    case("<<x, f>>").unwrap().checks(End::Pass, (4, 5, 4));
}
