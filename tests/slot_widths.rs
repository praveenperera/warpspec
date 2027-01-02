//! States whose slots need very different widths. At one width for all of them each spec here
//! is wider than the 512 words a compiled search holds. TLC was run on each

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use harness::{counts, json, run};
use serde_json::Value;

fn write(dir: &Path, name: &str, body: &str, cfg: &str) -> String {
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals, Sequences, TLC\nCONSTANT P\nVARIABLE x\n\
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

/// The slots that change are at both ends of the sequence, so neither a narrow start nor a
/// narrow end alone answers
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
