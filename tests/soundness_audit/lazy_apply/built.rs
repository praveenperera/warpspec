//! Operations that end differently on a function TLC has built and on one it has not: a test of a
//! key that fails in `EXCEPT` or `DOMAIN`. TLC 2026.11.28 gives each answer here. A compiled search
//! that cannot tell which function TLC holds runs both tests and stops only where they differ
use serde_json::json;

use super::{DIFFERS, SHARED_CFG, check_conversion, check_function, shared_model};
use crate::evaluation_order::{Answer, Decline, assert_answer};
use crate::support::write_spec;

const POWER: &str = r"F == [s \in SUBSET {1} |-> 0]";
pub(super) const STEP: &str = "x' = 1";
const WALK: &str = r"x < 3 /\ x' = x + 1";

/// How TLC ends a check of `x` from 0, and what the compiled searches make of it
pub(super) enum End {
    /// No error after this many states in one path
    Passes(u64),
    /// An error checking the last of this many states in one path, exit 75 on the initial one and
    /// 76 after it
    Fails(usize),
    /// [`End::Passes`], where the compiled searches stop
    PassesOr(Decline, u64),
    /// [`End::Fails`], where the compiled searches stop
    FailsOr(Decline, usize),
}

pub(super) fn check(cases: &[(&str, &str, &str, &str, End)]) {
    let dir = tempfile::tempdir().unwrap();
    let trace: Vec<_> = (0..4).map(|x| json!({"x":x.to_string()})).collect();
    let fails = |n: usize| {
        let (exit, totals) = (if n == 1 { 75 } else { 76 }, n as u64);
        Answer::invariant_error(exit, "Inv", (totals, totals, totals), &trace[..n])
    };
    for (name, defs, next, inv, end) in cases {
        let passes = |n: u64| Answer::passed((n, if *next == STEP { n + 1 } else { n }, n));
        let tla = shared_model(name, defs, "x = 0", next, inv);
        let (want, stops) = match *end {
            End::Passes(n) => (passes(n), None),
            End::Fails(n) => (fails(n), None),
            End::PassesOr(why, n) => (passes(n), Some(why)),
            End::FailsOr(why, n) => (fails(n), Some(why)),
        };
        match stops {
            None => check_function(dir.path(), name, &tla, want),
            Some(why) => check_conversion(dir.path(), name, &tla, SHARED_CFG, why, want),
        }
    }
}

#[test]
fn a_domain_lists_its_keys_only_once_the_function_is_built() {
    use End::{Fails, FailsOr, Passes, PassesOr};
    let either = Decline::Runner("unsupported construct in compiled model");
    let other = "IF x = 1 THEN F = F ELSE ";
    let either_way = |test: &str| format!("{other}{test}");
    let assumed = format!("{POWER}\nASSUME F = F");
    check(&[
        ("DomainUnbuilt", POWER, STEP, r"m \notin DOMAIN F", Fails(1)),
        (
            "DomainBuilt",
            POWER,
            STEP,
            r"F = F /\ m \notin DOMAIN F",
            Passes(2),
        ),
        (
            "DomainBuiltAtStartup",
            &assumed,
            STEP,
            r"m \notin DOMAIN F",
            Passes(2),
        ),
        (
            "DomainBuiltOnAnotherState",
            POWER,
            WALK,
            r"IF x = 1 THEN F = F ELSE x < 1 \/ m \notin DOMAIN F",
            PassesOr(either, 4),
        ),
        (
            "DomainBeforeBuilt",
            POWER,
            WALK,
            r"IF x = 2 THEN F = F ELSE x # 1 \/ m \notin DOMAIN F",
            FailsOr(either, 2),
        ),
        (
            "DomainInUnion",
            POWER,
            WALK,
            &either_way(r"m \notin (DOMAIN F \cup {{2}})"),
            FailsOr(either, 1),
        ),
        (
            "DomainOfDomain",
            POWER,
            WALK,
            &either_way(r"m \notin DOMAIN [s \in DOMAIN F |-> 1]"),
            FailsOr(either, 1),
        ),
        (
            "DomainSubset",
            POWER,
            WALK,
            &either_way(r"{m} \subseteq DOMAIN F \/ TRUE"),
            FailsOr(either, 1),
        ),
        (
            "ModelCompared",
            POWER,
            STEP,
            r"F # m /\ F[{}] = 0",
            Passes(2),
        ),
        // a filter over the domain of an unbuilt function tests only the key
        (
            "DomainFiltered",
            POWER,
            WALK,
            r"{} \in {s \in DOMAIN F : IF s = {} THEN TRUE ELSE 1 \div 0 = 0}",
            Passes(4),
        ),
        // a test that no key fails has one result for both functions
        (
            "DomainHolds",
            POWER,
            WALK,
            &either_way(r"{1} \in DOMAIN F"),
            Passes(4),
        ),
        (
            "DomainWalked",
            POWER,
            WALK,
            &either_way(r"\A s \in DOMAIN F : F[s] = 0"),
            Passes(4),
        ),
        (
            "DomainCompared",
            POWER,
            WALK,
            &either_way(r"DOMAIN F = {{}, {1}} /\ {{}, {1}} = DOMAIN F"),
            Passes(4),
        ),
        (
            "DomainCounted",
            POWER,
            WALK,
            &either_way(r"Cardinality(DOMAIN F) = 2"),
            Passes(4),
        ),
    ]);
}

/// Startup computes no function here, as nothing before the search reads one
#[test]
fn a_longer_key_asks_how_startup_constructs_the_function() {
    use End::{Fails, Passes, PassesOr};
    let either = Decline::Runner("unsupported construct in compiled model");
    let lazy = r"F == [i \in SUBSET {1}, j \in {1} |-> 0]";
    let listed = r"F == [i \in {1}, j \in {1} |-> 0]";
    let same = format!("{listed}\nA == F");
    check(&[
        (
            "LongKeyUnbuilt",
            lazy,
            WALK,
            r"x < 1 \/ F[<<{}, 1, 2>>] = 0",
            Passes(4),
        ),
        (
            "LongKeyBuilt",
            lazy,
            WALK,
            r"x < 1 \/ (F = F /\ F[<<{}, 1, 2>>] = 0)",
            Fails(2),
        ),
        (
            "LongKeyBuiltLater",
            lazy,
            WALK,
            r"IF x < 2 THEN x < 1 \/ F[<<{}, 1, 2>>] = 0 ELSE F = F",
            PassesOr(either, 4),
        ),
        (
            "LongKeyListed",
            listed,
            WALK,
            r"x < 1 \/ (F = F /\ F[<<1, 1, 2>>] = 0)",
            Fails(2),
        ),
        (
            "LongKeyListedAlias",
            &same,
            WALK,
            r"x < 1 \/ (A = A /\ F[<<1, 1, 2>>] = 0)",
            Fails(2),
        ),
        // TLC lists the domain at startup, where the entry at 0 fails, and drops the function
        (
            "LongKeyFailingEntry",
            r"F == [i \in {0, 1}, j \in {1} |-> 1 \div i]",
            WALK,
            r"x < 1 \/ F[<<1, 1, 2>>] = 1",
            PassesOr(either, 4),
        ),
        (
            "LongKeyUnreachedEntry",
            r"F == [i \in SUBSET {1}, j \in {1} |-> 1 \div Cardinality(i)]",
            WALK,
            r"x < 1 \/ F[<<{1}, 1, 2>>] = 1",
            Passes(4),
        ),
    ]);
}

#[test]
fn an_update_tests_its_key_in_every_part_of_the_domain() {
    use End::{Fails, FailsOr, Passes};

    let empty_powers = r"F == [s \in {3} \cup ((SUBSET {1}) \ (SUBSET {1})) |-> 0]";
    let empty_deeper = r"F == [s \in (SUBSET {1}) \cup ((SUBSET {{1}}) \ (SUBSET {{1}})) |-> 0]";
    let reduced = r"F == [s \in ((SUBSET {1}) \cap {}) \cup {3} |-> 0]";
    let functions = r"F == [s \in [{1} -> {}] |-> 0]";
    check(&[
        // the keys of the graph do not show a part of the domain that holds none
        (
            "UpdateEmptyPart",
            empty_powers,
            STEP,
            "[F EXCEPT ![4] = 1] = F",
            FailsOr(DIFFERS, 1),
        ),
        (
            "UpdateEmptyPartBuilt",
            empty_powers,
            STEP,
            r"F = F /\ [F EXCEPT ![4] = 1] = F",
            Passes(2),
        ),
        (
            "UpdateEmptyPartOfRecord",
            &format!("{empty_powers}\nG == [a |-> F, b |-> 1]"),
            STEP,
            "[G.a EXCEPT ![4] = 1] = G.a",
            FailsOr(DIFFERS, 1),
        ),
        (
            "UpdateEmptyPartChosen",
            empty_powers,
            STEP,
            "[(IF x = 0 THEN F ELSE F) EXCEPT ![4] = 1][3] = 0",
            FailsOr(
                Decline::Generation("EXCEPT on a possibly unconverted lazy function"),
                1,
            ),
        ),
        (
            "UpdateEmptyDeeperPart",
            empty_deeper,
            STEP,
            "[F EXCEPT ![{5}] = 1] = F",
            FailsOr(DIFFERS, 1),
        ),
        (
            "UpdateEmptyDeeperPartChosen",
            empty_deeper,
            STEP,
            "[(IF x = 0 THEN F ELSE F) EXCEPT ![{5}] = 1][{}] = 0",
            FailsOr(
                Decline::Generation("EXCEPT on a possibly unconverted lazy function"),
                1,
            ),
        ),
        // TLC reduces an intersection with a listed set, which leaves no other part
        (
            "UpdateReducedPart",
            reduced,
            STEP,
            "[F EXCEPT ![4] = 1] = F",
            Passes(2),
        ),
        (
            "UpdateReducedPartOfRecord",
            &format!("{reduced}\nG == [a |-> F, b |-> 1]"),
            STEP,
            r"Len(<<G>>) = 1 /\ [G.a EXCEPT ![4] = 1] = G.a",
            Passes(2),
        ),
        (
            "ApplyReducedPart",
            reduced,
            STEP,
            r"F[3] = 0 /\ F[4] = 0",
            Fails(1),
        ),
        // `F = F` in another state may or may not have built it
        (
            "UpdateFunctionKey",
            functions,
            STEP,
            r"<<>> = F /\ [F EXCEPT ![1] = 2] = <<>>",
            FailsOr(DIFFERS, 1),
        ),
        (
            "UpdateMemberKey",
            POWER,
            WALK,
            "IF x = 1 THEN F = F ELSE [F EXCEPT ![{1}] = 5][{1}] = 5 /\\ [F EXCEPT ![{2}] = 5] = F",
            Passes(4),
        ),
    ]);
}

#[test]
fn a_kept_function_takes_a_lazy_domain_of_any_shape() {
    use End::{Fails, Passes, PassesOr};
    let difference = r"F == [s \in (SUBSET {1, 2}) \ {{1}} |-> Cardinality(s)]";
    let meet = r"F == [s \in (SUBSET {1, 2}) \cap (SUBSET {2, 3}) |-> 0]";
    let pair = r"F == [s \in (SUBSET {1, 2}) \cap (SUBSET {2, 3}), j \in {1} |-> 0]";
    check(&[
        (
            "DifferenceApply",
            difference,
            STEP,
            r"F[{1, 2}] = 2 /\ F[{}] = 0",
            Passes(2),
        ),
        (
            "DifferenceOutside",
            difference,
            STEP,
            "F[{1}] = 1",
            Fails(1),
        ),
        (
            "DifferenceWalk",
            difference,
            WALK,
            r"\A s \in DOMAIN F : F[s] # 1 \/ s = {2}",
            Passes(4),
        ),
        (
            "DifferenceChoose",
            difference,
            WALK,
            r"(CHOOSE s \in DOMAIN F : TRUE) = {}",
            Passes(4),
        ),
        (
            "DifferenceBuiltOnAnotherState",
            difference,
            WALK,
            r"IF x = 1 THEN F = F ELSE x = 0 \/ [F EXCEPT ![m] = 1] = F",
            PassesOr(
                Decline::Runner("unsupported construct in compiled model"),
                4,
            ),
        ),
        (
            "MeetApply",
            meet,
            STEP,
            r"F[{2}] = 0 /\ {3} \notin DOMAIN F",
            Passes(2),
        ),
        ("MeetModelKey", meet, STEP, r"m \notin DOMAIN F", Fails(1)),
        (
            "MeetWalk",
            meet,
            WALK,
            r"{Cardinality(s) : s \in DOMAIN F} = {0, 1}",
            Passes(4),
        ),
        (
            "MeetPair",
            pair,
            STEP,
            r"F[{2}, 1] = 0 /\ [F EXCEPT ![{2}, 1] = 5][{2}, 1] = 5 /\ [F EXCEPT ![{3}, 1] = 5] = F",
            Passes(2),
        ),
    ]);
}

/// With one worker TLC checks the states in the order it found them, so the state that builds the
/// function comes before or after the one that needs it unbuilt
#[test]
fn the_state_that_builds_a_function_comes_in_the_order_of_one_worker() {
    let dir = tempfile::tempdir().unwrap();
    let trace = [json!({"x":"1500"}), json!({"x":"3500"})];
    for (name, needs, builds, want) in [
        ("NeededFirst", 2300, 3500, Answer::passed((6000, 6000, 3))),
        (
            "BuiltFirst",
            3500,
            2300,
            Answer::invariant_error(76, "Inv", (3500, 3500, 2), &trace),
        ),
    ] {
        let inv = format!(
            "IF x = {needs} THEN F[<<{{}}, 1, 2>>] = 0 ELSE IF x = {builds} THEN F = F ELSE TRUE"
        );
        let tla = shared_model(
            name,
            r"F == [i \in SUBSET {1}, j \in {1} |-> 0]",
            r"x \in 1..2000",
            r"x <= 4000 /\ x' = x + 2000",
            &inv,
        );
        let (spec, cfg) = write_spec(dir.path(), name, &tla, SHARED_CFG);
        for backend in ["auto", "interp"] {
            for threads in ["1", "4"] {
                let flags = ["--threads", threads].map(String::from);
                let (code, v) = crate::support::check(&spec, &cfg, backend, &flags);
                assert_answer(&format!("{name} {backend} {threads}"), code, &v, &want);
            }
        }
    }
}
