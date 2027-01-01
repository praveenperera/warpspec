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
    assert_configured(body, CFG, exit, counts, trace);
}

/// [`assert_tlc`] under the configuration `cfg`
fn assert_configured(
    body: &str,
    cfg: &str,
    exit: i32,
    counts: (u64, u64, u64),
    trace: Option<serde_json::Value>,
) {
    let tla =
        format!("---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets\n{body}\n====\n");
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(&tla, cfg, &[], backend) {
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

/// `p` is stored as bits and `q`, whose integers no fact bounds, as its members. A set register
/// over the universe of `p` holds no other member of the sort they share
#[test]
fn a_listed_set_beside_a_bitset_of_its_sort_passes() {
    assert_tlc(
        r"VARIABLES p, q
Init == p = {} /\ q = {}
Next ==
  \/ (\E s, t \in 1..2 : p' = p \cup {<<s, t>>}) /\ UNCHANGED q
  \/ (\A z \in q : z[1] < 4) /\ q' = {<<1 + y[1], y[2]>> : y \in q \cup p} /\ UNCHANGED p
Inv == \A z \in q : z[1] <= 4",
        0,
        (196, 885, 7),
        None,
    );
}

/// The graph exploration of `MCReachability`, whose function of levels starts empty and feeds
/// the set of pending successors
#[test]
fn successors_listed_beside_a_bitset_of_edges_pass() {
    assert_tlc(
        r"VARIABLES p, q, L
A == << {2}, {1, 3}, {1} >>
Put(s, n) == [t \in DOMAIN L \cup {s} |-> IF t = s THEN n ELSE L[t]]
Init == p = {} /\ q = {} /\ L = [s \in {} |-> 0]
Next ==
  \/ (\E s \in {1, 2} \ DOMAIN L : L' = Put(s, 0)) /\ UNCHANGED <<p, q>>
  \/ /\ q = {}
     /\ \E s \in DOMAIN L :
          /\ q' = {<<L[s] + 1, t>> : t \in A[s] \ DOMAIN L}
          /\ p' = p \cup {<<s, t>> : t \in A[s]}
     /\ UNCHANGED L
  \/ (\E x \in q : q' = q \ {x} /\ L' = Put(x[2], x[1])) /\ UNCHANGED p
Inv == q = {} \/ p # {}",
        0,
        (26, 58, 7),
        None,
    );
}

/// Both variables hold sets of integers, stored as bits in `p` and as members in `q`, whose
/// integers no fact bounds
#[test]
fn a_list_of_integers_beside_bits_of_integers_passes() {
    assert_tlc(
        r"VARIABLES p, q
Init == p = {} /\ q = {}
Next ==
  \/ (\E s \in 1..3 : p' = p \cup {s}) /\ UNCHANGED q
  \/ (\A z \in q : z < 5) /\ q' = {y + 1 : y \in q \cup p} /\ UNCHANGED p
Inv == \A z \in q : z <= 5",
        0,
        (48, 179, 6),
        None,
    );
}

/// The list is inside a record of a sequence, so the form of a set of pairs is decided by a
/// part of a variable rather than by a variable
#[test]
fn a_list_nested_in_another_variable_beside_a_bitset_passes() {
    assert_tlc(
        r"VARIABLES p, h
Init == p = {} /\ h = <<[seen |-> {}]>>
Next ==
  \/ (\E s, t \in 1..2 : p' = p \cup {<<s, t>>}) /\ UNCHANGED h
  \/ /\ \A z \in h[1].seen : z[1] < 3
     /\ h' = <<[seen |-> {<<1 + y[1], y[2]>> : y \in h[1].seen \cup p}]>>
     /\ UNCHANGED p
Inv == \A z \in h[1].seen : z[1] <= 3",
        0,
        (100, 437, 6),
        None,
    );
}

/// Sets of Booleans, strings, integers and pairs, each stored as bits and built at run time from
/// the others
#[test]
fn sets_of_every_member_sort_keep_their_members_between_states() {
    assert_tlc(
        r#"VARIABLES b, s, i, c
Init == b = {} /\ s = {} /\ i = {} /\ c = {}
Next ==
  /\ \E x \in BOOLEAN : b' = b \cup {x}
  /\ \E x \in {"u", "v"} : s' = (s \ {x}) \cup {"w"}
  /\ i' = {k \in 0..3 : Cardinality(b') <= k}
  /\ c' = {<<x, k>> \in s' \X i' : k > 1}
Inv == Cardinality(c) <= 2 * Cardinality(i)"#,
        0,
        (4, 17, 3),
        None,
    );
}

/// `s` may hold the model value and `t` holds strings alone, so a bit for one string is at a
/// different position in each. A set of either form meets the other in every operation
const ATOMS: &str = r#"CONSTANT m
VARIABLES s, t
S == {"a", "b", "c"}
Init == s = {} /\ t = {}"#;

const ATOMS_CFG: &str = "CONSTANT m = m\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn a_set_of_strings_meets_a_set_that_may_hold_a_model_value() {
    assert_configured(
        &format!(
            r#"{ATOMS}
Next ==
  \/ \E e \in S \cup {{m}} : s' = s \cup {{e}} /\ t' = t
  \/ \E e \in S : t' = (IF e \in t THEN t \ {{e}} ELSE t \cup {{e}}) /\ s' = s
  \/ s' = s \cup t /\ t' = t
  \/ t \subseteq s /\ s' = s \ t /\ t' = {{}}
Inv ==
  /\ (t \subseteq s) = (\A e \in t : e \in s)
  /\ (s \subseteq t) = (\A e \in s : e \in t)
  /\ (s = t) = (s \subseteq t /\ t \subseteq s)
  /\ Cardinality(s \cap t) <= Cardinality(t)
  /\ m \in s \/ s \subseteq S"#
        ),
        ATOMS_CFG,
        0,
        (128, 1079, 6),
        None,
    );
}

#[test]
fn a_subset_test_between_strings_and_a_model_value_set_is_violated() {
    assert_configured(
        &format!(
            r#"{ATOMS}
Next ==
  \/ s = {{}} /\ s' = {{m}} /\ t' = t
  \/ s = {{m}} /\ t = {{}} /\ t' = {{"b"}} /\ s' = s
  \/ s = {{m}} /\ t # {{}} /\ s' = {{m, "b"}} /\ t' = t
Inv == t = {{}} \/ ~(t \subseteq s)"#
        ),
        ATOMS_CFG,
        12,
        (4, 4, 4),
        Some(json!([
            {"s": "{}", "t": "{}"},
            {"s": "{m}", "t": "{}"},
            {"s": "{m}", "t": r#"{"b"}"#},
            {"s": r#"{m, "b"}"#, "t": r#"{"b"}"#},
        ])),
    );
}
