//! States of many slots. Each slot has the width its own values need, and a loop over a table of
//! their places reads and writes them. TLC was run on each spec

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use harness::{counts, json, run};
use serde_json::Value;

fn write(dir: &Path, name: &str, body: &str, cfg: &str) -> String {
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nCONSTANT P\nVARIABLE x\n\
         {body}====\n"
    );
    let spec = dir.join(format!("{name}.tla"));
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
fn answers(
    (name, body, cfg): (&str, &str, &str),
    code: i64,
    totals: (u64, u64, u64),
) -> Vec<Value> {
    let tmp = tempfile::tempdir().unwrap();
    let spec = write(tmp.path(), name, body, cfg);
    let runs = tmp.path().join("runs");
    std::fs::create_dir_all(&runs).unwrap();
    let spill = ["--compact", "65536", "--spill", runs.to_str().unwrap()];
    [&[][..], &spill[..2], &spill[..]]
        .into_iter()
        .map(|flags| {
            let args = ["check", &spec, "--cpu", "--json", "--cpu-backend", "jit"];
            let v = json(&run(&[&args[..], flags].concat()));
            assert_eq!(v["exit_code"], code, "{name} {flags:?}: {v}");
            assert_eq!(counts(&v), totals, "{name} {flags:?}");
            v
        })
        .collect()
}

/// At one width for every slot this state is wider than the 512 words a compiled search holds. The
/// slots that change are at both ends of the sequence, so neither a narrow start nor a narrow end
/// alone answers
#[test]
fn a_sequence_of_growing_numbers_is_stored_by_each_ones_width() {
    for (name, slots) in [("Near512", "1..3"), ("Ends", "{1, 1350, 2700}")] {
        let body = format!(
            "Init == x = [i \\in 1..2700 |-> i]\n\
             Next == \\E j \\in {slots} : x' = [x EXCEPT ![j] = 1]\n\
             Inv == Len(x) = 2700\n"
        );
        answers((name, &body, ""), 0, (4, 13, 3));
    }
}

/// A function on other keys than `1..n` has a width for each as well, whatever its keys are
#[test]
fn a_function_on_other_keys_is_stored_by_each_ones_width() {
    answers(
        (
            "FromZero",
            "Init == x = [i \\in 0..2699 |-> i]\n\
             Next == \\E j \\in {0, 1350, 2699} : x' = [x EXCEPT ![j] = 1]\n\
             Inv == x[5] = 5\n",
            "",
        ),
        0,
        (8, 25, 4),
    );
    answers(
        (
            "Pairs",
            "Init == x = [i \\in 1..60, j \\in 1..45 |-> i * j]\n\
             Next == \\E j \\in 1..3 : x' = [x EXCEPT ![j, 1] = 1]\n\
             Inv == x[4, 4] = 16\n",
            "",
        ),
        0,
        (4, 13, 3),
    );
}

/// Each 32-bit integer leaves half a word, which the Booleans beside them share
#[test]
fn narrow_parts_fill_the_words_wide_ones_leave() {
    answers(
        (
            "Parts",
            "Init == x = [i \\in 1..600 |->\n  \
               <<IF i = 1 THEN 2000000000 ELSE i * 3000000, i % 2 = 0>>]\n\
             Next == \\E j \\in {1, 300, 600} :\n  \
               /\\ x[j][1] > 1799000000\n  \
               /\\ x' = [x EXCEPT ![j] = <<@[1] - 1000000, ~@[2]>>]\n\
             Inv == Len(x) = 600\n",
            "",
        ),
        0,
        (404, 605, 203),
    );
}

/// A slot may leave the value it starts at, in a successor a CONSTRAINT prunes too
#[test]
fn a_slot_holds_every_value_it_takes() {
    answers(
        (
            "Grows",
            "Init == x = [i \\in 1..2700 |-> i]\n\
             Next == \\E j \\in {2, 2047, 2700} : x' = [x EXCEPT ![j] = @ + 1]\n\
             Con == x[2] < 5 /\\ x[2047] < 2050 /\\ x[2700] < 2702\n\
             Inv == Len(x) = 2700\n",
            "CONSTRAINT Con\n",
        ),
        0,
        (18, 55, 6),
    );
}

#[test]
fn a_trace_reads_each_slot_at_its_own_width() {
    let reports = answers(
        (
            "Traced",
            "Init == x = [i \\in 1..2700 |-> i]\n\
             Next == \\E j \\in 1..3 : x' = [x EXCEPT ![j] = 1]\n\
             Inv == x[2] = 2 \\/ x[3] = 3\n",
            "",
        ),
        12,
        (4, 7, 3),
    );
    let last: Vec<String> = (1..=2700)
        .map(|i| if i <= 3 { 1 } else { i }.to_string())
        .collect();
    for v in reports {
        let trace = v["trace"].as_array().unwrap();
        assert_eq!(trace.len(), 3);
        let text = trace[2].to_string();
        assert!(
            text.contains(&format!("<<{}>>", last.join(", "))),
            "{:.300}",
            text
        );
    }
}

/// A permutation moves the value at one key to another, whose slot then has to hold it
#[test]
fn keys_a_symmetry_swaps_have_one_width() {
    answers(
        (
            "Swapped",
            "Init == x = [k \\in P \\X (1..1350) |-> k[2]]\n\
             Next == \\E j \\in 1..2, k \\in P : x' = [x EXCEPT ![k, j] = 1]\n\
             Perms == Permutations(P)\n\
             Inv == \\A k \\in P : x[k, 7] = 7\n",
            "SYMMETRY Perms\n",
        ),
        0,
        (3, 13, 3),
    );
}

/// Code for each slot was more than one model may have
#[test]
fn a_model_with_many_slots_stays_within_its_size() {
    answers(
        (
            "SymKeys",
            "Init == x = [k \\in P |-> [i \\in 1..1350 |-> i]]\n\
             Next == \\E j \\in 1..2, k \\in P : x' = [x EXCEPT ![k][j] = 1]\n\
             Perms == Permutations(P)\n\
             Inv == \\A k \\in P : Len(x[k]) = 1350\n",
            "SYMMETRY Perms\n",
        ),
        0,
        (3, 13, 3),
    );
}

/// The slots a loop handles hold integers of any sign, Booleans, strings, model values, and tuples
/// and records of them, in a sequence, a set or a function on any keys
#[test]
fn every_form_of_slot_is_read_and_written_by_a_loop() {
    for (name, totals, body) in [
        (
            "Strs",
            (64, 769, 4),
            "S == {\"a\",\"b\",\"c\",\"d\"}\n\
             Init == x = [i \\in 1..90 |-> IF i % 2 = 0 THEN \"a\" ELSE \"c\"]\n\
             Next == \\E i \\in {1, 45, 90}, s \\in S : x' = [x EXCEPT ![i] = s]\n\
             Inv == \\A i \\in 1..90 : x[i] \\in S\n",
        ),
        (
            "Bools",
            (16, 65, 5),
            "Init == x = [i \\in 1..130 |-> i % 3 = 0]\n\
             Next == \\E i \\in {1, 64, 65, 130} : x' = [x EXCEPT ![i] = ~@]\n\
             Inv == x[3] /\\ ~x[2]\n",
        ),
        (
            "Recs",
            (294, 883, 18),
            "Init == x = [i \\in 1..70 |-> [b |-> i % 2 = 0, a |-> i, c |-> <<\"s\", i * 1000>>]]\n\
             Next == \\E i \\in {1, 35, 70} : x' = [x EXCEPT ![i].a = (@ % 3) + 1, ![i].b = ~@, ![i].c[1] = IF @ = \"s\" THEN \"t\" ELSE \"s\"]\n\
             Inv == \\A i \\in 1..70 : x[i].c[2] = i * 1000\n",
        ),
        (
            "Neg",
            (8, 25, 4),
            "Init == x = [i \\in 1..80 |-> -i * i]\n\
             Next == \\E i \\in {1, 40, 80} : x' = [x EXCEPT ![i] = -@]\n\
             Inv == \\A i \\in 1..80 : x[i] * x[i] = i*i*i*i\n",
        ),
        (
            "Push",
            (25, 45, 11),
            "Init == x = <<>>\n\
             Next == \\/ Len(x) < 100 /\\ x' = x \\o [i \\in 1..25 |-> (Len(x) + i) % 7]\n\
             \x20       \\/ Len(x) > 0 /\\ x' = SubSeq(x, 1, Len(x) - 10)\n\
             Inv == \\A i \\in 1..Len(x) : x[i] < 7\n",
        ),
        (
            "Cut",
            (36, 70, 13),
            "Init == x = [i \\in 1..80 |-> [v |-> i % 4, s |-> IF i % 2 = 0 THEN \"e\" ELSE \"o\"]]\n\
             Next == \\/ Len(x) > 7 /\\ x' = SubSeq(x, 8, Len(x))\n\
             \x20       \\/ Len(x) > 0 /\\ x' = [x EXCEPT ![1].v = 3 - @, ![Len(x)].s = \"o\"]\n\
             Inv == \\A i \\in 1..Len(x) : x[i].v \\in 0..3\n",
        ),
        (
            "NegKeys",
            (27, 82, 7),
            "K == {3 * i : i \\in -40..40}\n\
             Init == x = [k \\in K |-> -k]\n\
             Next == \\E k \\in {-120, 0, 120} : x' = [x EXCEPT ![k] = IF @ = 5 THEN -5 ELSE 5]\n\
             Inv == DOMAIN x = K\n",
        ),
        (
            "Pairs",
            (8, 25, 4),
            "Init == x = {<<i, i % 3>> : i \\in 1..80}\n\
             Next == \\E i \\in {1, 40, 80} : x' = IF <<i, i % 3>> \\in x THEN x \\ {<<i, i % 3>>} ELSE x \\cup {<<i, i % 3>>}\n\
             Inv == Cardinality(x) >= 77\n",
        ),
        (
            "Same",
            (9, 9, 9),
            "Init == x = [i \\in 1..90 |-> IF i = 50 THEN 1 ELSE 7]\n\
             Next == x[50] < 9 /\\ x' = [x EXCEPT ![50] = @ + 1]\n\
             Inv == x[1] = 7 /\\ x[90] = 7\n",
        ),
        (
            "Climb",
            (41, 41, 41),
            "Init == x = [i \\in 1..70 |-> 0]\n\
             Next == x[70] < 40 /\\ x' = [x EXCEPT ![70] = @ + 1, ![1] = @ + 2]\n\
             Inv == x[1] = 2 * x[70]\n",
        ),
        (
            "ModelValues",
            (4, 17, 3),
            "Init == x = [i \\in 1..70 |-> CHOOSE p \\in P : TRUE]\n\
             Next == \\E p \\in P, j \\in {1, 70} : x' = [x EXCEPT ![j] = p]\n\
             Inv == x[1] \\in P\n",
        ),
        (
            "Deep",
            (42, 85, 12),
            "Init == x = <<[i \\in 1..70 |-> i], {[i \\in 1..66 |-> i % 2]}, [f |-> [i \\in 0..70 |-> \"q\"]]>>\n\
             Next == \\E j \\in {1, 66} : x' = [x EXCEPT ![1][j] = (@ + 1) % 3, ![3].f[j] = IF @ = \"q\" THEN \"r\" ELSE \"q\"]\n\
             Inv == Cardinality(x[2]) = 1\n",
        ),
    ] {
        answers((name, body, ""), 0, totals);
    }
}

/// The violated state is rebuilt from the table the search wrote it with
#[test]
fn a_trace_reads_slots_a_loop_wrote() {
    let body = "Init == x = [i \\in 1..90 |-> \"a\"]\n\
                Next == \\E i \\in {1, 90}, s \\in {\"a\", \"b\", \"c\"} : x' = [x EXCEPT ![i] = s]\n\
                Inv == ~(x[1] = \"c\" /\\ x[90] = \"b\")\n";
    for v in answers(("Letters", body, ""), 12, (8, 18, 3)) {
        let trace = v["trace"].as_array().unwrap();
        let last = trace[2].to_string().replace("\\\"", "'");
        assert!(
            last.contains("<<'c', 'a', 'a'") && last.contains("'a', 'b'>>"),
            "{last}"
        );
    }
}
