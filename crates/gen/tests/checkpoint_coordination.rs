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
    case("Nat").refused(Decline::Feature);
    case("{1, TRUE}").declines(invariant_error("TypeOK"), (1, 1, 1), Decline::Identity);
}
