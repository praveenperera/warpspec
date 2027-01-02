//! How TLC holds a set decides which membership tests and unions can be compiled. Each spec
//! here stops where the analysis loses a form that TLC's Java settles

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, End, on_checker_stack};
use warpspec_gen::pipeline::TrapReason;

/// A set of records with a part whose form no rule settles, and a test of `{member}` or of the
/// member against the set `chosen` gives
fn looked(name: &str, test: &str) -> Case {
    Case::new(
        name,
        &format!(
            r"EXTENDS Naturals, TLC
VARIABLES s, hit
Item(i) == [k |-> i, n |-> TLCEval(i)]
Init == s = {{}} /\ hit = 0
Add == \E i \in 1..3 : s' = s \cup {{Item(i)}} /\ UNCHANGED hit
Look == hit < 2 /\ {test} /\ hit' = hit + 1 /\ UNCHANGED s
Next == Add \/ Look"
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
}

#[test]
fn a_chosen_subset_is_an_enumeration_whatever_its_members_hold() {
    on_checker_stack(|| {
        looked(
            "ChosenSubset",
            r"Item(2) \in (CHOOSE S \in SUBSET s : s # {} => S # {})",
        )
        .compiles(End::Pass, (16, 53, 6));
        looked(
            "BoundSubset",
            r"(\E S \in SUBSET s : Item(2) \in S /\ Item(1) \notin S)",
        )
        .compiles(End::Pass, (16, 61, 6));
    });
}

/// A member of an enumeration is held as it was written, here as a lazy `SUBSET`
#[test]
fn a_chosen_member_of_an_enumeration_keeps_its_own_form() {
    on_checker_stack(|| {
        looked(
            "ChosenSet",
            r"{Item(2)} \in (CHOOSE S \in {SUBSET s} : TRUE)",
        )
        .stops(End::Pass, Some((16, 57, 6)), Some(TrapReason::MixedKinds));
    });
}

/// Messages made of `number` pass through a queue into `a` and `b`, which `seen` tests
fn queued(name: &str, number: &str, taken: &str, seen: &str) -> Case {
    Case::new(
        name,
        &format!(
            r"EXTENDS Naturals, Sequences, Bitwise
VARIABLES a, b, q, c
Init == a = {{}} /\ b = {{}} /\ q = <<>> /\ c = 0
Send == c < 3 /\ c' = c + 1 /\ q' = Append(q, [n |-> {number}]) /\ a' = a \cup {{Head(q')}} /\ UNCHANGED b
Get == q # <<>> /\ {seen} /\ b' = b \cup {{Head({taken})}} /\ q' = Tail(q) /\ UNCHANGED <<a, c>>
Next == Send \/ Get"
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
}

#[test]
fn a_bit_operation_gives_an_integer() {
    on_checker_stack(|| {
        queued("Bits", "c ^^ 5", "q", r"Head(q) \in a").compiles(End::Pass, (13, 14, 7));
    });
}

#[test]
fn select_seq_keeps_the_elements_it_selects_as_they_were() {
    on_checker_stack(|| {
        let taken = "SelectSeq(q, LAMBDA x : x.n >= 0)";
        queued("Selected", "c", taken, r"Head(q) \notin b").compiles(End::Pass, (19, 20, 7));
    });
}
