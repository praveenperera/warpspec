//! Applications of a constant function whose domain holds a record beside a tuple. A record asked
//! to compare itself with a tuple raises and a tuple asked to compare itself with a record does
//! not. TLC sorts the domain at startup and finds a key by halving, so the key alone decides
//! whether the lookup raises. Where the sort raises, TLC keeps nothing and each use asks every
//! member in turn. TLC 2026.11.28 gives each answer here
use super::built::{End, STEP, check};
use crate::evaluation_order::Decline;

const PAIRS: Decline = Decline::Generation("TLC's order cannot compare every pair of its members");

#[test]
fn a_recursive_function_finds_its_key_by_halving_the_sorted_domain() {
    let pair = r"F[k \in {[a |-> 0], <<1, 2>>}] == IF TRUE THEN 0 ELSE F[<<1, 2>>]";
    let four = r"F[k \in {[a |-> 0], <<1, 2>>, <<1, 2, 3>>, <<>>}] == IF TRUE THEN 0 ELSE F[<<>>]";
    let short = r"F[k \in {[a |-> 0], <<>>}] == IF TRUE THEN 0 ELSE F[<<>>]";
    let named = r"D == {[a |-> 0], <<1, 2>>} F[k \in D] == IF TRUE THEN 0 ELSE F[<<1, 2>>]";
    let bounds = r"F[k \in {[a |-> 0], <<1, 2>>}, j \in {1}] == IF TRUE THEN 0 ELSE F[<<1, 2>>, 1]";
    let record = "F[[a |-> 0]] = 0";
    check(&[
        ("MixedTuple", pair, STEP, "F[<<1, 2>>] = 0", End::Passes(2)),
        ("MixedRecord", pair, STEP, record, End::FailsOr(PAIRS, 1)),
        ("MixedNamed", named, STEP, record, End::FailsOr(PAIRS, 1)),
        (
            "MixedBounds",
            bounds,
            STEP,
            "F[[a |-> 0], 1] = 0",
            End::FailsOr(PAIRS, 1),
        ),
        (
            "MixedShort",
            short,
            STEP,
            "F[<<>>] = 0 /\\ F[[a |-> 0]] = 0",
            End::Passes(2),
        ),
        (
            "MixedFour",
            four,
            STEP,
            "F[<<1, 2, 3>>] = 0 /\\ F[<<>>] = 0",
            End::Passes(2),
        ),
        (
            "MixedFourRecord",
            four,
            STEP,
            record,
            End::FailsOr(PAIRS, 1),
        ),
    ]);
}

#[test]
fn a_key_of_the_state_raises_at_the_record_alone() {
    let pair = r"F[k \in {[a |-> 0], <<1, 2>>}] == IF TRUE THEN 0 ELSE F[<<1, 2>>]";
    let reads = r"F[k \in {[a |-> 0], <<1, 2>>}] == IF x > 5 THEN F[<<1, 2>>] ELSE 0";
    check(&[
        (
            "MixedLater",
            pair,
            STEP,
            "F[IF x = 0 THEN <<1, 2>> ELSE [a |-> 0]] = 0",
            End::FailsOr(PAIRS, 2),
        ),
        (
            "MixedDomain",
            pair,
            STEP,
            r"<<1, 2>> \in DOMAIN F",
            End::Passes(2),
        ),
        (
            "MixedDomainRecord",
            pair,
            STEP,
            r"[a |-> 0] \in DOMAIN F",
            End::FailsOr(PAIRS, 1),
        ),
        (
            "MixedStateEntry",
            reads,
            STEP,
            "F[[a |-> 0]] = 0",
            End::PassesOr(PAIRS, 2),
        ),
    ]);
}

#[test]
fn a_domain_startup_cannot_sort_is_asked_member_by_member() {
    let record = r"F[k \in {<<1, 2>>, [a |-> 0]}] == IF TRUE THEN 0 ELSE F[<<1, 2>>]";
    let plain = r"F == [k \in {[a |-> 0], <<1, 2>>} |-> 0]";
    let both = "F[<<1, 2>>] = 0 /\\ F[[a |-> 0]] = 0";
    check(&[
        ("MixedUnsorted", record, STEP, both, End::Passes(2)),
        ("MixedPlain", plain, STEP, both, End::FailsOr(PAIRS, 1)),
    ]);
}

/// TLC sorts the keys once more when it builds the function, by other comparisons than sorting the
/// domain made: the least key is asked about every other, and each later one about its neighbor
#[test]
fn building_a_function_sorts_its_keys_again() {
    let pair = r"F == [k \in {[a |-> 0], <<1, 2>>} |-> 0]";
    let recursive = r"F[k \in {[a |-> 0], <<1, 2>>}] == IF TRUE THEN 0 ELSE F[<<1, 2>>]";
    let three = r"F == [k \in {<<>>, [a |-> 0], <<1, 2>>} |-> 0]";
    let model = r"F == [k \in {m, [a |-> 0], <<1, 2>>} |-> 0]";
    let update = "[F EXCEPT ![[a |-> 0]] = 1] # F";
    let square = r"F == [j, k \in {<<>>, [a |-> 0], <<1, 2>>} |-> 0]";
    let two = r"[j \in {1}, k \in {<<>>, [a |-> 0], <<1, 2>>} |-> x] = [j \in {1}, k \in {<<>>, [a |-> 0], <<1, 2>>} |-> x]";
    let two_fail = r"[j \in {1}, k \in {[a |-> 0], <<1, 2>>} |-> x] = [j \in {1}, k \in {[a |-> 0], <<1, 2>>} |-> x]";
    check(&[
        ("BuiltPair", pair, STEP, "F = F", End::FailsOr(PAIRS, 1)),
        (
            "BuiltRecursive",
            recursive,
            STEP,
            "F = F",
            End::FailsOr(PAIRS, 1),
        ),
        ("BuiltUpdate", pair, STEP, update, End::FailsOr(PAIRS, 1)),
        (
            "BuiltThree",
            three,
            STEP,
            "F = F /\\ F[[a |-> 0]] = 0",
            End::Passes(2),
        ),
        ("BuiltModel", model, STEP, "F = F", End::Passes(2)),
        ("BuiltSquare", square, STEP, "F = F", End::FailsOr(PAIRS, 1)),
        ("BuiltBounds", "", STEP, two, End::PassesOr(PAIRS, 2)),
        (
            "BuiltBoundsFail",
            "",
            STEP,
            two_fail,
            End::FailsOr(PAIRS, 1),
        ),
    ]);
}
