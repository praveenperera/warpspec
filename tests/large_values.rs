//! Sets, functions and sequences of more parts than the compiler writes code for one by one.
//! TLC was run on each spec

#[path = "support/harness.rs"]
mod harness;

use harness::{counts, json, run};
use serde_json::Value;

const SETS: &str = "Wide == 1..10000\n\
     Big == [a : 1..100, b : 1..100]\n\
     Pairs == (1..100) \\X (1..100)\n\
     Even == {2 * i : i \\in 1..5000}\n\
     S(n) == [i \\in 1..n |-> i + x]\n";

const COUNTER: &str = "Init == x = 1\nNext == x < 4 /\\ x' = x + 1\n";

/// Runs `behavior` and the invariants, each `name == test`, with forced `jit`, once with exact and
/// once with compact storage
fn check(name: &str, behavior: &str, invariants: &[(&str, &str)], code: i64) -> Vec<Value> {
    check_with(&[], name, behavior, invariants, code)
}

/// [`check`] with `options` too
fn check_with(
    options: &[&str],
    name: &str,
    behavior: &str,
    invariants: &[(&str, &str)],
    code: i64,
) -> Vec<Value> {
    let tmp = tempfile::tempdir().unwrap();
    let spec = tmp.path().join(format!("{name}.tla"));
    let defs: String = (invariants.iter())
        .map(|(n, test)| format!("{n} == {test}\n"))
        .collect();
    let names: Vec<&str> = invariants.iter().map(|(n, _)| *n).collect();
    std::fs::write(
        &spec,
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLE x\n\
             {SETS}{behavior}{defs}====\n"
        ),
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        format!(
            "INIT Init\nNEXT Next\nINVARIANTS {}\nCHECK_DEADLOCK FALSE\n",
            names.join(" ")
        ),
    )
    .unwrap();
    [&[][..], &["--compact", "65536"][..]]
        .iter()
        .map(|flags| {
            let path = spec.to_str().unwrap();
            let args = ["check", path, "--cpu", "--json", "--cpu-backend", "jit"];
            let v = json(&run(&[&args[..], options, flags].concat()));
            assert_eq!(v["exit_code"], code, "{name} {flags:?}: {v}");
            v
        })
        .collect()
}

/// Requires that every invariant holds and that the search meets TLC's distinct states, states
/// generated and depth
fn holds(name: &str, behavior: &str, invariants: &[(&str, &str)], totals: (u64, u64, u64)) {
    for v in check(name, behavior, invariants, 0) {
        assert_eq!(counts(&v), totals, "{name}");
    }
}

#[test]
fn quantifiers_walk_a_large_set() {
    holds(
        "Quantified",
        COUNTER,
        &[
            ("Some", "\\E y \\in Wide : y = 9000 + x"),
            ("All", "\\A y \\in Wide : y + x > x"),
            ("Negative", "\\E y \\in (-6000)..6000 : y = -5990 - x"),
            ("Gaps", "\\E y \\in Even : y = 9000 + 2 * x"),
            ("Record", "\\E e \\in Big : e.a = 2 /\\ e.b = 96 + x"),
            ("Pair", "\\E <<a, b>> \\in Pairs : a = x /\\ b = 101 - a"),
            (
                "Two",
                "\\E y \\in Wide, z \\in 1..4 : y = 9000 + x /\\ z = x",
            ),
            ("Member", "x \\in Wide /\\ {x, x + 9000} \\subseteq Wide"),
        ],
        (4, 4, 4),
    );
}

#[test]
fn choose_takes_the_first_member_that_holds() {
    holds(
        "Chosen",
        COUNTER,
        &[
            ("Integer", "(CHOOSE y \\in Wide : y > 9990 + x) = 9991 + x"),
            (
                "Gaps",
                "(CHOOSE y \\in Even : y > 9000 + 2 * x) = 9002 + 2 * x",
            ),
            (
                "Record",
                "(CHOOSE e \\in Big : e.a = 3 /\\ e.b > x).b = x + 1",
            ),
            (
                "Pair",
                "(CHOOSE p \\in Pairs : p[1] + p[2] = 150 + x) = <<50 + x, 100>>",
            ),
            // TLC tests no member after the first that holds, and 10 \div 0 stops it
            (
                "Later",
                "(CHOOSE y \\in Wide : y = 5 + x \\/ 10 \\div (y - 50) = 77) = 5 + x",
            ),
        ],
        (4, 4, 4),
    );
    for v in check(
        "NoneHolds",
        COUNTER,
        &[("Inv", "(CHOOSE y \\in Even : y > 9997 + x) > 1")],
        76,
    ) {
        assert_eq!(counts(&v), (3, 3, 3), "{v}");
        assert_eq!(v["trace"].as_array().unwrap().len(), 3, "{v}");
    }
}

#[test]
fn a_computed_set_holds_members_of_a_large_one() {
    holds(
        "Computed",
        COUNTER,
        &[
            ("Filter", "Cardinality({y \\in Wide : y % 5000 = x}) = 2"),
            ("Records", "Cardinality({e \\in Big : e.a = x}) = 100"),
            (
                "Pair",
                "Cardinality({p \\in Pairs : p[1] + p[2] = 100 + x}) = 101 - x",
            ),
            (
                "Map",
                "Cardinality({y \\div (1000 * x) : y \\in Wide}) < 12",
            ),
            ("Union", "Cardinality(Wide \\cup {x}) = 10000"),
            ("Minus", "Cardinality(Pairs \\ {<<x, x>>, <<0, x>>}) = 9999"),
            (
                "Within",
                "(Wide \\ {x}) \\subseteq Wide /\\ ~(Wide \\subseteq (Wide \\ {x}))",
            ),
            ("Differs", "Wide # {x}"),
        ],
        (4, 4, 4),
    );
}

#[test]
fn functions_take_keys_from_a_large_set() {
    holds(
        "Keyed",
        COUNTER,
        &[
            ("Apply", "[y \\in Wide |-> y * x][9999] = 9999 * x"),
            ("Domain", "DOMAIN [y \\in Wide |-> y * x] = Wide"),
            (
                "Update",
                "LET f == [[y \\in 0..5000 |-> y] EXCEPT ![4000 + x] = 7]\n\
                 \x20        IN f[4000 + x] = 7 /\\ f[3000 + x] = 3000 + x",
            ),
            (
                "Pair",
                "LET f == [p \\in (0..64) \\X (1..64) |-> p[1] + p[2] * x]\n\
                 \x20      IN f[<<64, 64>>] = 64 + 64 * x",
            ),
        ],
        (4, 4, 4),
    );
}

/// A sequence has as many places as its operands have, at any length
#[test]
fn long_sequences_grow() {
    for n in [64, 65, 1000] {
        let length = n.to_string();
        let tests = [
            ("Len", "Len(S(@)) = @"),
            ("Append", "Append(S(@), x)[@ + 1] = x"),
            ("Concat", "(S(@) \\o <<x, 5>>)[@ + 2] = 5"),
            ("Before", "Len(<<x>> \\o S(@)) = @ + 1"),
            ("Tail", "Tail(S(@))[@ - 1] = @ + x"),
            ("Update", "[S(@) EXCEPT ![x] = 0][x] = 0"),
            ("Key", "[q \\in {S(@)} |-> x][S(@)] = x"),
            ("Differs", "S(@) # <<x, x>>"),
        ]
        .map(|(name, test)| (format!("{name}Of"), test.replace('@', &length)));
        let tests = tests.each_ref().map(|(n, t)| (n.as_str(), t.as_str()));
        holds(&format!("Long{n}"), COUNTER, &tests, (4, 4, 4));
    }
    // each element is code of its own, so a longer one fills a model by itself
    let tests = [
        ("LenOf", "Len(S(5000)) = 5000"),
        ("AppendOf", "Append(S(5000), x)[5001] = x"),
    ];
    holds("Long5000", COUNTER, &tests, (4, 4, 4));
}

#[test]
fn actions_pick_from_a_large_set() {
    let inside = [("Inv", "x \\in Wide")];
    let init = "Init == x \\in Wide\nNext == x = 10000 /\\ x' = 0\n";
    for v in check("AnyStart", init, &inside, 12) {
        assert_eq!(counts(&v), (10001, 10001, 2), "{v}");
        let trace = v["trace"].as_array().unwrap();
        assert_eq!(trace.len(), 2, "{v}");
    }
    holds(
        "Filtered",
        "Init == x \\in {y \\in Wide : y % 7 = 0}\nNext == x < 15 /\\ x' = x + 1\n",
        &inside,
        (1435, 1436, 7),
    );
    holds(
        "Assigned",
        "Init == x = 1\nNext == x < 3 /\\ x' \\in Wide\n",
        &inside,
        (10000, 20001, 2),
    );
    holds(
        "Picked",
        "Init == x = 1\nNext == x < 3 /\\ \\E y \\in Wide : y > 9990 /\\ x' = y\n",
        &inside,
        (11, 11, 2),
    );
    holds(
        "Messages",
        "Init == x = {}\n\
         Next == Cardinality(x) < 2 /\\ \\E r \\in Big : r.a > 98 /\\ r.b > 98 /\\ x' = x \\cup {r}\n",
        &[
            ("Inv", "x \\subseteq Big"),
            ("Rest", "Cardinality(Big \\ x) = 10000 - Cardinality(x)"),
        ],
        (11, 21, 3),
    );
}

/// Only the state tells how long the sequence is
#[test]
fn a_sequence_is_as_long_as_the_state_says() {
    for (n, count) in [(65, 66), (1000, 1001)] {
        let behavior = format!("Init == x = 0\nNext == x < {n} /\\ x' = x + 1\n");
        let tests = [
            ("Built", "Len([i \\in 1..x |-> i * x]) = x"),
            ("Longer", "Append([i \\in 1..x |-> i * x], 7)[x + 1] = 7"),
        ];
        holds(
            &format!("Grows{n}"),
            &behavior,
            &tests,
            (count, count, count),
        );
    }
    let behavior = "Init == x = <<>>\n\
         Next == Len(x) < 1000 /\\ x' = [i \\in 1..(Len(x) * 2 + 1) |-> i]\n";
    let tests = [
        ("Twice", "Len(x \\o x) = 2 * Len(x)"),
        ("Rest", "Len(SubSeq(x, 2, Len(x))) <= Len(x)"),
        (
            "Some",
            "Len(SelectSeq(x, LAMBDA e : e > 3)) \\in {0, Len(x) - 3}",
        ),
    ];
    holds("Doubles", behavior, &tests, (11, 11, 11));
}

/// Only the state tells where the interval ends
#[test]
fn an_interval_is_as_long_as_the_state_says() {
    for n in [200, 300, 5000] {
        let behavior = format!("Init == x = {n} - 3\nNext == x < {n} /\\ x' = x + 1\n");
        let tests = [
            ("Size", "Cardinality((1..x) \\ {3, x}) = x - 2"),
            (
                "Within",
                "1..x \\subseteq 0..(x + 1) /\\ (1..x) \\cup {0} = 0..x",
            ),
            ("Map", "Cardinality({i * 2 : i \\in 1..x}) = x"),
            ("Filter", "{i \\in 1..x : i > x - 2} = {x - 1, x}"),
            (
                "Negative",
                "Cardinality((0 - x)..x) = 2 * x + 1 /\\ (0 - 5) \\in (0 - x)..x",
            ),
            ("Empty", "(x + 1)..x = {} /\\ (x + 300)..1 = {}"),
        ];
        holds(&format!("Ends{n}"), &behavior, &tests, (4, 4, 4));
    }
}

const CYCLE: &str = "Init == x = 0\nNext == x' = (x + 1) % 3\n";

/// TLC multiplies the sizes of the parts of such a set and lists no member
#[test]
fn a_set_is_counted_from_its_parts() {
    let sizes = [
        ("Interval", "1..5000000", 5_000_000),
        ("Below", "(-2000000000)..(-1)", 2_000_000_000),
        ("Power", "SUBSET (1..17)", 1 << 17),
        ("Powers", "SUBSET (1..30)", 1 << 30),
        ("Nested", "SUBSET SUBSET {1, 2}", 16),
        ("Functions", "[1..7 -> 1..10]", 10_000_000),
        ("OneValue", "[SUBSET (1..40) -> {3}]", 1),
        ("NoKeys", "[{} -> SUBSET (1..40)]", 1),
        ("Product", "(1..3000) \\X (1..3000)", 9_000_000),
        ("NoPart", "{} \\X SUBSET (1..40)", 0),
        ("Records", "[b : 1..3000, a : 1..3000]", 9_000_000),
        (
            "Inside",
            "[a : SUBSET (1..10), b : [1..3 -> 1..10]]",
            1_024_000,
        ),
    ];
    let tests: Vec<(&str, String)> = (sizes.iter())
        .map(|(name, set, size)| (*name, format!("Cardinality({set}) + x = {size} + x")))
        .collect();
    let tests: Vec<(&str, &str)> = tests.iter().map(|(n, t)| (*n, t.as_str())).collect();
    holds("Counted", CYCLE, &tests, (3, 4, 3));
}

/// The size of each of these passes 2^31 - 1, where TLC stops. In 64 bits it is a number, which
/// the interpreter gives and no compiled constant holds
#[test]
fn a_count_past_32_bits_fails_as_tlc_does() {
    for (name, set) in [
        ("WideInterval", "0..2147483647"),
        ("WidePower", "SUBSET (1..31)"),
        ("WideFunctions", "[1..10 -> 1..10]"),
        ("WideProduct", "(1..100000) \\X (1..100000)"),
        ("WideRecords", "[a : 1..100000, b : 1..100000]"),
        ("WideKeys", "[0..2147483647 -> {0}]"),
        ("WideFirst", "(0..2147483647) \\X {}"),
    ] {
        let test = format!("Cardinality({set}) + x >= 0");
        let tests = [("Inv", test.as_str())];
        for v in check_with(&["--tlc-ints"], name, CYCLE, &tests, 75) {
            assert_eq!(v["error"]["invariant"], "Inv", "{name}: {v}");
            assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{name}: {v}");
        }
    }
    let tests = [("Inv", "Cardinality(SUBSET (1..31)) + x >= 0")];
    for v in check("WidePower", CYCLE, &tests, 1) {
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["error"]["kind"], "generation", "{v}");
    }
}

/// A test of each member of a subset narrows the set the subsets are taken of
#[test]
fn a_filtered_power_set_lists_what_it_keeps() {
    let tests = [
        (
            "Some",
            "\\E F \\in {E \\in SUBSET (1..21) : \\A e \\in E : e <= 3} : Cardinality(F) = x + 1",
        ),
        (
            "Both",
            "Cardinality({E \\in SUBSET (1..18) : (\\A e \\in E : e > 8) /\\ \\A e \\in E : e % 2 = 0}) = 32",
        ),
        (
            "First",
            "(CHOOSE F \\in {E \\in SUBSET (1..21) : \\A e \\in E : e > 19} : Cardinality(F) = 1) = {20}",
        ),
        (
            "Empty",
            "{E \\in SUBSET (1..18) : \\A e \\in E : e > 18} = {{}}",
        ),
    ];
    holds("Narrowed", CYCLE, &tests, (3, 4, 3));
    let drawn = "Init == x \\in {E \\in SUBSET (1..21) : \\A e \\in E : e % 7 = 0}\n\
         Next == \\E y \\in x : x' = x \\ {y}\n";
    let tests = [("Inv", "x \\subseteq {7, 14, 21} /\\ Cardinality(x) <= 3")];
    holds("Drawn", drawn, &tests, (8, 20, 1));
}

/// A constant sequence may have as many elements as a set may have members
#[test]
fn a_constant_sequence_doubles() {
    let behavior = format!(
        "RECURSIVE D(_, _)\n\
         D(s, n) == IF n = 0 THEN s ELSE D(s \\o s, n - 1)\n{CYCLE}"
    );
    let tests = [("Inv", "Len(D(<<1>>, 13)) + x = 8192 + x")];
    holds("Doubled", &behavior, &tests, (3, 4, 3));
}

/// A quantifier over 6,561 functions, and a join of 24 copies of what the state holds
#[test]
fn sets_of_functions_and_joined_copies_have_room() {
    let tests = [("Inv", "\\E f \\in [1..4 -> 1..9] : f[1] = x + 1")];
    holds("FunctionSet", CYCLE, &tests, (3, 4, 3));
    let behavior = "Init == x = <<1, 2>>\n\
         Next == Len(x) < 3 /\\ x' = Append(x, 99000000)\n\
         Six(s) == s \\o s \\o s \\o s \\o s \\o s\n";
    let tests = [(
        "Inv",
        "Len(Six(x) \\o Six(x) \\o Six(x) \\o Six(x)) = 24 * Len(x)",
    )];
    holds("Copies", behavior, &tests, (2, 2, 2));
}

/// `x \subseteq S` gives an unassigned `x` each subset of `S`, as `x \in SUBSET S` does
#[test]
fn a_variable_takes_each_subset_of_thirteen() {
    let tests = [("Inv", "Cardinality(x) <= 13")];
    let init = "Init == x \\subseteq 1..13\nNext == UNCHANGED x\n";
    holds("SubsetInit", init, &tests, (8_192, 16_384, 1));
    let next = "Init == x = {1}\nNext == x = {1} /\\ x' \\subseteq 1..13\n";
    holds("SubsetNext", next, &tests, (8_192, 8_193, 2));
}
