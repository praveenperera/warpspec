//! Applications of a constant function whose domain holds a record beside a tuple. A record asked
//! to compare itself with a tuple raises and a tuple asked to compare itself with a record does
//! not. TLC sorts the domain at startup and finds a key by halving, so the key alone decides
//! whether the lookup raises. Where the sort raises, TLC keeps nothing and each use asks every
//! member in turn. TLC 2026.11.28 gives each answer here
use serde_json::json;

use super::built::{End, STEP, check};
use super::{OPAQUE, SHARED_CFG, check_conversion, check_function, shared_model};
use crate::evaluation_order::{Answer, Decline};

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
            End::FailsOr(OPAQUE, 1),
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

/// A key the pass built raises through its own source, which TLC goes past when it checks the
/// initial states again, so it counts both. It stops at once where the key has no source
#[test]
fn a_failed_lookup_counts_the_initial_states_by_the_source_of_its_key() {
    let single = r"F[k \in {[a |-> 0], <<1, 2>>}] == IF k = <<1, 2>> THEN 0 ELSE F[<<1, 2>>]";
    let bounds =
        r"F[j \in {1}, k \in {[a |-> 0], <<1, 2>>}] == IF k = <<1, 2>> THEN 0 ELSE F[1, <<1, 2>>]";
    let constant = format!("{single}\nR == [a |-> 0]");
    let update = format!("{single}\nG == [F EXCEPT ![<<1, 2>>] = 4]");
    let dir = tempfile::tempdir().unwrap();
    let trace = [json!({"x":"1"})];
    for (name, defs, inv, generated) in [
        ("SourceBuilt", single, "F[[a |-> 0]] = 0", 2),
        ("SourceBound", bounds, "F[1, [a |-> 0]] = 0", 2),
        ("SourceTuple", bounds, "F[<<1, [a |-> 0]>>] = 0", 2),
        (
            "SourceBranch",
            single,
            "F[IF x = 1 THEN [a |-> 0] ELSE <<1, 2>>] = 0",
            2,
        ),
        ("SourceConstant", &constant, "F[R] = 0", 1),
        ("SourceOutside", single, "F[<<7, 2>>] = 0", 1),
    ] {
        let tla = shared_model(name, defs, r"x \in {1, 2}", "UNCHANGED x", inv);
        let want = Answer::invariant_error(75, "Inv", (1, generated, 1), &trace);
        check_conversion(dir.path(), name, &tla, SHARED_CFG, PAIRS, want);
    }
    for (name, defs, inv) in [
        ("SourceBounds", bounds, "F[1, <<1, 2>>] = 0"),
        ("SourceUpdate", update.as_str(), "G[<<1, 2>>] = 4"),
    ] {
        let tla = shared_model(name, defs, r"x \in {1, 2}", "UNCHANGED x", inv);
        check_function(dir.path(), name, &tla, Answer::passed((2, 4, 1)));
    }
}

/// `DOMAIN` gives the set startup sorted, which stays sorted under the source a failed check gives
/// it, and a union with the empty set gives its other side or a new set as written
#[test]
fn a_set_an_operator_returns_keeps_its_order() {
    let pair = "S == {[a |-> 0], <<1, 2>>}\n\
                F[k \\in {[a |-> 0], <<1, 2>>}] == IF TRUE THEN 0 ELSE F[<<1, 2>>]";
    let dir = tempfile::tempdir().unwrap();
    let trace = [json!({"x":"0"})];
    for (name, inv) in [
        ("KeptDomain", r"[a |-> x] \in DOMAIN F"),
        ("KeptDomainLet", r"LET D == DOMAIN F IN [a |-> x] \in D"),
        ("KeptUnion", r"[a |-> x] \in ({} \cup S)"),
    ] {
        let tla = shared_model(name, pair, r"x \in {0, 1}", "UNCHANGED x", inv);
        let want = Answer::invariant_error(75, "Inv", (1, 2, 1), &trace);
        check_conversion(dir.path(), name, &tla, SHARED_CFG, PAIRS, want);
    }
    let inv = r"<<1, 2>> \in DOMAIN F";
    let tla = shared_model("KeptTuple", pair, r"x \in {0, 1}", "UNCHANGED x", inv);
    check_function(dir.path(), "KeptTuple", &tla, Answer::passed((2, 4, 1)));
}
