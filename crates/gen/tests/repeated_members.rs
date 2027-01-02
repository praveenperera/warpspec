//! A set TLC computes once and keeps as a lazy `UNION` names a member for each part that has it,
//! until a use builds the set in place. Parts that never overlap name each member once

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Decline, End, on_checker_stack};

/// An Init and a step that walk the constant set `All`, which two other uses build
fn walked(name: &str, all: &str) -> Case {
    Case::new(
        name,
        &format!(
            r"EXTENDS Naturals, Sequences, FiniteSets
VARIABLES s, c
Upto(S, n) == UNION {{[1..i -> S] : i \in 1..n}}
{all}
Init == s \in All /\ c = 0
Next == c < 2 /\ c' = c + 1 /\ s' \in All /\ (c = 1 => Cardinality(All) > 2)"
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
}

#[test]
fn a_union_of_parts_that_never_overlap_is_walked_whether_or_not_it_was_built() {
    on_checker_stack(|| {
        walked("Parts", r"All == Upto({1, 2}, 3)").compiles(End::Pass, (42, 406, 3));
        // as `SortedSeqs` of the LoopInvariance example
        walked(
            "Filtered",
            r"All == {t \in Upto({1, 2, 3}, 3) : \A i, j \in 1..Len(t) : i < j => t[i] <= t[j]}",
        )
        .compiles(End::Pass, (57, 741, 3));
        walked(
            "Ranges",
            r"All == UNION {10 * i + 1 .. 10 * i + 3 : i \in 0..2}",
        )
        .compiles(End::Pass, (27, 171, 3));
    });
}

/// How often such a set gives one successor depends on which use came first
#[test]
fn a_union_of_parts_that_may_overlap_is_not_compiled() {
    on_checker_stack(|| {
        for (name, all) in [
            ("Overlaps", r"All == UNION {[1..1 -> 1..i] : i \in 1..3}"),
            (
                "OneShared",
                r"All == UNION {2 * i .. 2 * i + 2 : i \in 0..2}",
            ),
            (
                "Interleaved",
                r"All == UNION {{t \in [1..2 -> 1..4] : t[1] % 2 = i} : i \in 0..1}",
            ),
        ] {
            walked(name, all).refused(Decline::Identity);
        }
        walked(
            "FilteredOverlaps",
            r"All == {t \in UNION {[1..1 -> 1..i] : i \in 1..3} : t[1] # 1}",
        )
        .declines(End::Pass, (4, 9, 2), Decline::Identity);
    });
}
