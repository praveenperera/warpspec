//! Sets of many integers. Listing the members takes more room than one bit for each integer the
//! set can hold, and a size no fact bounds is a guess its first values can pass. TLC was run on
//! each spec

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use harness::{counts, json, run};
use serde_json::Value;

fn write(dir: &Path, (name, body, cfg): (&str, &str, &str)) -> String {
    let spec = dir.join(format!("{name}.tla"));
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nCONSTANT P\n\
         {body}====\n"
    );
    std::fs::write(&spec, tla).unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        format!(
            "CONSTANT P = {{p1, p2}}\nINIT Init\nNEXT Next\nINVARIANT Inv\n\
             CHECK_DEADLOCK FALSE\n{cfg}"
        ),
    )
    .unwrap();
    spec.to_str().unwrap().to_owned()
}

/// Requires TLC's exit code and its distinct states, states generated and depth of the spec, in
/// each way a search keeps its states
fn answers(spec: (&str, &str, &str), code: i64, totals: (u64, u64, u64)) -> Vec<Value> {
    let tmp = tempfile::tempdir().unwrap();
    let path = write(tmp.path(), spec);
    let runs = tmp.path().join("runs");
    std::fs::create_dir_all(&runs).unwrap();
    let spill = ["--compact", "65536", "--spill", runs.to_str().unwrap()];
    // a compact table takes no VIEW
    let ways = if spec.2.contains("VIEW") { 1 } else { 3 };
    [&[][..], &spill[..2], &spill[..]][..ways]
        .iter()
        .map(|flags| {
            let args = ["check", &path, "--cpu", "--json", "--cpu-backend", "jit"];
            let v = json(&run(&[&args[..], flags].concat()));
            assert_eq!(v["exit_code"], code, "{} {flags:?}: {v}", spec.0);
            assert_eq!(counts(&v), totals, "{} {flags:?}", spec.0);
            v
        })
        .collect()
}

/// The steps of the report's `auto_widen`, each as whether it gave sets a bit for every integer
fn widened(v: &Value) -> Vec<bool> {
    (v["auto_widen"]["steps"].as_array().into_iter().flatten())
        .map(|step| step["to"]["set_range"].as_bool().unwrap())
        .collect()
}

#[test]
fn a_large_set_of_integers_takes_a_bit_for_each() {
    let body = "VARIABLE x\n\
         Init == x = 1..3000\n\
         Next == \\E j \\in 1..3 : x' = x \\ {j}\n\
         Inv == 3000 \\in x\n";
    answers(("Large", body, ""), 0, (8, 25, 4));
    let body = "VARIABLE x\n\
         Init == x = [k \\in 1..4 |-> 1..900]\n\
         Next == \\E j \\in 1..2, k \\in 1..4 : x' = [x EXCEPT ![k] = @ \\ {j}]\n\
         Inv == \\A k \\in 1..4 : 9 \\in x[k]\n";
    answers(("InFunction", body, ""), 0, (256, 2049, 9));
}

#[test]
fn a_large_set_keeps_its_members_in_a_trace() {
    let body = "VARIABLE x\n\
         Init == x = {i * 2 - 200 : i \\in 1..200}\n\
         Next == \\E j \\in {0 - 198, 0, 200} : x' = (x \\ {j}) \\cup {j + 1}\n\
         Inv == 0 - 198 \\in x \\/ 200 \\in x\n";
    for v in answers(("Trace", body, ""), 12, (6, 7, 3)) {
        let states = v["trace"].as_array().unwrap();
        assert_eq!(states.len(), 3, "{v}");
        let last = states[2].to_string();
        assert!(last.contains("-197") && last.contains("201"), "{last}");
        assert!(!last.contains("-198") && !last.contains("200,"), "{last}");
    }
}

#[test]
fn symmetric_and_viewed_functions_hold_large_sets() {
    let body = "VARIABLE x\n\
         Init == x = [p \\in P |-> 1..1500]\n\
         Next == \\E p \\in P, j \\in 1..2 : x' = [x EXCEPT ![p] = @ \\ {j}]\n\
         Inv == \\A p \\in P : 9 \\in x[p]\n\
         Sym == Permutations(P)\n\
         Seen == [p \\in P |-> x[p] \\cap 2..1500]\n";
    answers(("Swapped", body, "SYMMETRY Sym\n"), 0, (10, 41, 5));
    answers(("Viewed", body, "VIEW Seen\n"), 0, (4, 17, 3));
}

/// Nothing bounds these sizes, and the first value is already past the guess
#[test]
fn a_guessed_size_holds_the_values_of_init() {
    let body = "VARIABLES x, y\n\
         Init == x = 1..300 /\\ y = 100..400\n\
         Next == \\/ \\E j \\in 1..2 : x' = x \\ {j} /\\ y' = y \\cup {j}\n\
         \x20       \\/ x' = x \\cap y /\\ y' = y \\ x\n\
         \x20       \\/ x' = x \\cup y /\\ y' = {n \\in y : n % 2 = 0}\n\
         Inv == x \\subseteq 1..400 /\\ Cardinality(y) < 302\n";
    answers(("Operands", body, ""), 12, (2, 2, 2));
    let body = "VARIABLES x, k\n\
         Init == x = {<<i, i * 7>> : i \\in 1..40} /\\ k = 0\n\
         Next == k < 3 /\\ k' = k + 1 /\\ x' = x \\cup {<<k, 0 - k>>}\n\
         Inv == Cardinality(x) < 50\n";
    answers(("PairsOfInit", body, ""), 0, (4, 4, 4));
}

/// The set grows past the guess. It can hold few enough integers that the next layout has a
/// bit for each, and no set of them outgrows that one
#[test]
fn a_set_that_outgrows_its_guess_gets_a_bit_for_each_integer() {
    let body = "VARIABLES x, k\n\
         Init == x = {} /\\ k = 0\n\
         Next == /\\ k < 3\n\
         \x20       /\\ k' = k + 1\n\
         \x20       /\\ x' = x \\cup {i * 37 % 1000 : i \\in (k * 40)..(k * 40 + 39)}\n\
         Inv == Cardinality(x) < 130\n";
    for v in answers(("Grows", body, ""), 0, (4, 4, 4)) {
        assert_eq!(widened(&v), [true], "{v}");
    }
}

/// No list and no row of bits holds these sets, so the search keeps them outside the state
#[test]
fn a_set_that_outgrows_every_list_is_kept_whole() {
    let next = "x' = [x EXCEPT ![p] = 1..(Cardinality(@) * 2 + 1)]";
    let sets = format!(
        "VARIABLE x\n\
         Sym == Permutations(P)\n\
         Init == x = [p \\in P |-> {{}}]\n\
         Next == \\E p \\in P : Cardinality(x[p]) < 300 /\\ {next}\n\
         Inv == \\A p \\in P : Cardinality(x[p]) < 600\n"
    );
    for (name, body, cfg, code, totals) in [
        (
            "Interval",
            "VARIABLE x\n\
             Init == x = {}\n\
             Next == Cardinality(x) < 5000 /\\ x' = 1..(Cardinality(x) * 2 + 1)\n\
             Inv == x \\subseteq 1..100000\n",
            "",
            0,
            (14, 14, 14),
        ),
        (
            "InRecord",
            "VARIABLE x\n\
             Init == x = [a |-> {}, b |-> 0]\n\
             Next == x.b < 9 /\\ x' = [x EXCEPT !.a = 1..(Cardinality(@) * 2 + 1), !.b = @ + 1]\n\
             Inv == \\A i \\in x.a : i < 600\n",
            "",
            0,
            (10, 10, 10),
        ),
        (
            "InSet",
            "VARIABLE x\n\
             Init == x = {{}}\n\
             Next == \\E s \\in x : Cardinality(s) < 9000 /\\ x' = {1..(Cardinality(s) * 2 + 1)}\n\
             Inv == \\A s \\in x : Cardinality(s) < 5000\n",
            "",
            12,
            (14, 14, 14),
        ),
        (
            "Pairs",
            "VARIABLE x\n\
             Init == x = {}\n\
             Next == /\\ Cardinality(x) < 300\n\
             \x20       /\\ x' = {<<i, 0 - i>> : i \\in 1..(Cardinality(x) * 2 + 1)}\n\
             Inv == \\A y \\in x : y[1] < 200\n",
            "",
            12,
            (9, 9, 9),
        ),
        ("InFunction", &sets, "", 0, (100, 181, 19)),
        ("Symmetric", &sets, "SYMMETRY Sym\n", 0, (55, 100, 19)),
    ] {
        for v in answers((name, body, cfg), code, totals) {
            let steps = v["auto_widen"]["steps"].as_array().unwrap();
            assert_eq!(
                steps.last().unwrap()["to"]["set_whole"],
                true,
                "{name}: {v}"
            );
            if code == 12 {
                let trace = v["trace"].as_array().unwrap();
                assert_eq!(trace.len() as u64, totals.2, "{name}");
            }
        }
    }
}

/// How many records there are says nothing of how many the sets hold
#[test]
fn a_small_set_of_many_possible_members_starts_small() {
    for (name, totals, body) in [
        (
            "Few",
            (5, 11, 4),
            "VARIABLE s\n\
             Msg == [from : 1..100, to : 1..100]\n\
             Init == s = {[from |-> 1, to |-> 2], [from |-> 3, to |-> 99]}\n\
             Next == \\/ s' = {[from |-> m.to, to |-> m.from] : m \\in s} \\cup {m \\in s : m.from > 1}\n\
             \x20       \\/ s' = {m \\in s : m.from < m.to}\n\
             Inv == s \\subseteq Msg\n",
        ),
        (
            "Filtered",
            (7, 7, 4),
            "VARIABLE s, n\n\
             Msg == (1..60) \\X (1..60)\n\
             Init == n \\in {0, 1} /\\ s = {m \\in Msg : m[1] + m[2] < 4 + n}\n\
             Next == n < 3 /\\ n' = n + 1 /\\ s' = {<<(m[2] % 50) + 1, m[1]>> : m \\in s} \\cup s\n\
             Inv == Cardinality(s) < 30\n",
        ),
    ] {
        for v in answers((name, body, ""), 0, totals) {
            assert!(widened(&v).is_empty(), "{name}");
        }
    }
}
