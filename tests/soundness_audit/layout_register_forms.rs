//! A layout sorts the values it lists by their join, so a listed value can hold a sequence, a
//! set or a record whose own sort is narrower than the sort of its register. Register capacity
//! and set universes once followed the value's own sort, so the compiled backends stopped with
//! a compiler defect on specs TLC checks. TLC 2026.11.28 gives every answer here

use serde_json::json;

use crate::support::{BACKENDS, check_modes, stopped_counts};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// Asserts `body` gives exit code `exit`, TLC's distinct, generated and depth `counts`, and
/// `trace`, each state's variables or none, on every backend and storage mode
fn assert_tlc(body: &str, exit: i32, counts: (u64, u64, u64), trace: Option<serde_json::Value>) {
    let tla =
        format!("---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets\n{body}\n====\n");
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(&tla, CFG, &[], backend) {
            assert_eq!(code, Some(exit), "{mode}: {v}");
            assert_eq!(stopped_counts(&v), counts, "{mode}: {v}");
            let states = v["trace"]
                .as_array()
                .map(|t| t.iter().map(|s| s["tla"].clone()).collect());
            assert_eq!(states, trace, "{mode}: {v}");
        }
    }
}

#[test]
fn an_error_after_a_set_of_sequences_over_joined_records() {
    assert_tlc(
        r#"VARIABLES var0, step
Vals == {{<<[value1 |-> "1"]>>}, {<<[value2 |-> "2"]>>}}
Init == var0 \in Vals /\ step = 0
Next == step < 1 /\ step' = step + 1 /\ var0' = CASE step > 3 -> {}
Inv == TRUE"#,
        75,
        (2, 2, 1),
        Some(json!([{"step": "0", "var0": r#"{<<[value1 |-> "1"]>>}"#}])),
    );
}

#[test]
fn a_violation_over_a_set_of_sequences_over_joined_records() {
    let first = r#"{<<[value1 |-> "1"]>>}"#;
    assert_tlc(
        r#"VARIABLES var0, step
Vals == {{<<[value1 |-> "1"]>>}, {<<[value2 |-> "2"]>>}, {<<[value3 |-> "3"]>>}}
Init == var0 \in Vals /\ step = 0
Next == step < 3 /\ step' = step + 1 /\ var0' \in Vals
Inv == step < 2"#,
        12,
        (7, 13, 3),
        Some(json!([
            {"step": "0", "var0": first},
            {"step": "1", "var0": first},
            {"step": "2", "var0": first},
        ])),
    );
}

#[test]
fn a_set_of_sequences_over_joined_records_passes() {
    assert_tlc(
        r#"VARIABLES var0, step
Vals == {{<<[value1 |-> "1"]>>}, {<<[value2 |-> "2"]>>}, {<<[value3 |-> "3"]>>}}
Init == var0 \in Vals /\ step = 0
Next == step < 3 /\ step' = step + 1 /\ var0' \in Vals
Inv == step <= 3"#,
        0,
        (12, 30, 4),
        None,
    );
}

#[test]
fn nested_sets_outside_another_variables_universe_pass() {
    assert_tlc(
        r#"VARIABLES var0, var1, step
Vals == {{{<<1, "a">>}}, {{<<2, "b">>}}}
Vals1 == {{}, {<<3, "c">>}}
Init == var0 \in Vals /\ var1 \in Vals1 /\ step = 0
Next == step < 3 /\ step' = step + 1 /\ var0' \in Vals /\ var1' \in Vals1
Inv == step <= 3"#,
        0,
        (16, 52, 4),
        None,
    );
}

#[test]
fn record_alternatives_over_joined_sequences_and_sets_pass() {
    assert_tlc(
        r"VARIABLES var0, var1, step
Vals == {[k |-> <<[a |-> 1]>>], [k |-> <<[b |-> 2], [b |-> 3]>>],
         [j |-> {{[a |-> 1], [a |-> 2]}, {[b |-> 1]}}]}
Init == var0 \in Vals /\ var1 = {} /\ step = 0
Next == step < 3 /\ step' = step + 1 /\ var0' \in Vals /\ var1' = {var0}
Inv == step <= 3",
        0,
        (30, 66, 4),
        None,
    );
}
