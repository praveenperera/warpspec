//! A register form holds every value the state layout lists, where the layout's sort at a place
//! joins values whose own sorts differ. Counts are TLC 2026.11.28's

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Counts, End, rustc_agrees, violated};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn case(name: &str, body: &str) -> Case {
    let body = format!("EXTENDS Integers, Sequences, FiniteSets\n{body}");
    Case::new(name, &body, CFG)
}

fn passes(name: &str, body: &str, counts: Counts) {
    rustc_agrees(&[&case(name, body).compiles(End::Pass, counts)]);
}

#[test]
fn a_bit_set_of_sequences_over_joined_records() {
    let model = |inv: &str| {
        format!(
            r#"VARIABLES var0, step
Vals == {{{{<<[value1 |-> "1"]>>}}, {{<<[value2 |-> "2"]>>}}, {{<<[value3 |-> "3"]>>}}}}
Init == var0 \in Vals /\ step = 0
Next == step < 3 /\ step' = step + 1 /\ var0' \in Vals
Inv == {inv}"#
        )
    };
    passes("JoinedBits", &model("step <= 3"), (12, 30, 4));
    case("JoinedBitsViolated", &model("step < 2")).compiles(violated("Inv"), (7, 13, 3));
}

#[test]
fn an_evaluation_error_after_a_joined_bit_set() {
    case(
        "JoinedBitsError",
        r#"VARIABLES var0, step
Vals == {{<<[value1 |-> "1"]>>}, {<<[value2 |-> "2"]>>}}
Init == var0 \in Vals /\ step = 0
Next == step < 1 /\ step' = step + 1 /\ var0' = CASE step > 3 -> {}
Inv == TRUE"#,
    )
    .compiles(End::NextError, (2, 2, 1));
}

#[test]
fn a_nested_set_whose_members_another_variables_universe_lacks() {
    passes(
        "NestedSets",
        r#"VARIABLES var0, var1, step
Vals == {{{<<1, "a">>}}, {{<<2, "b">>}}}
Vals1 == {{}, {<<3, "c">>}}
Init == var0 \in Vals /\ var1 \in Vals1 /\ step = 0
Next == step < 3 /\ step' = step + 1 /\ var0' \in Vals /\ var1' \in Vals1
Inv == step <= 3"#,
        (16, 52, 4),
    );
}

#[test]
fn record_alternatives_whose_fields_hold_joined_sequences_and_sets() {
    case(
        "JoinedFields",
        r"VARIABLES var0, var1, step
Vals == {[k |-> <<[a |-> 1]>>], [k |-> <<[b |-> 2], [b |-> 3]>>],
         [j |-> {{[a |-> 1], [a |-> 2]}, {[b |-> 1]}}]}
Init == var0 \in Vals /\ var1 = {} /\ step = 0
Next == step < 3 /\ step' = step + 1 /\ var0' \in Vals /\ var1' = {var0}
Inv == step <= 3",
    )
    .compiles(End::Pass, (30, 66, 4));
}

#[test]
fn function_keys_that_are_joined_sequences() {
    passes(
        "JoinedKeys",
        r"VARIABLES var0, var1, step
D == {<<[a |-> 1]>>, <<[b |-> 2]>>}
Init == var0 \in [D -> 0..1] /\ var1 \in SUBSET D /\ step = 0
Next == /\ step < 3 /\ step' = step + 1
        /\ \E d \in D : var0' = [var0 EXCEPT ![d] = 1 - @]
        /\ var1' = {d \in DOMAIN var0 : var0[d] = 1}
Inv == step <= 3",
        (40, 80, 4),
    );
}

/// Sequences of one length keep it where one of another length turns up late, only where a
/// CONSTRAINT prunes it, or inside another value
#[test]
fn sequences_of_one_length() {
    passes(
        "LateShort",
        r"VARIABLES x, n
Init == x = <<1, 2, 3>> /\ n = 0
Next == n < 40 /\ n' = n + 1 /\ x' = IF n = 30 THEN <<n>> ELSE x
Inv == Len(x) > 0",
        (41, 41, 41),
    );
    case(
        "TailBreaks",
        r"VARIABLES x, n
Init == x = <<1, 2, 3>> /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ x' = IF n = 1 THEN Tail(x) ELSE <<x[2], x[3], x[1]>>
Inv == x \in [1..3 -> 0..3]",
    )
    .compiles(violated("Inv"), (3, 3, 3));
    case(
        "FixedInMap",
        r"VARIABLES x, n
Init == x = [i \in {} |-> <<0, 0>>] /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ \E k \in 5..7 : x' = [i \in DOMAIN x \cup {k} |-> <<n, i>>]
Inv == \A k \in DOMAIN x : Len(x[k]) = 2",
    )
    .compiles(End::Pass, (17, 31, 4));
    for (name, past) in [("PrunedShort", "Tail(x)"), ("PrunedLong", "Append(x, 1)")] {
        let body = format!(
            r"EXTENDS Naturals, Sequences
VARIABLES x, n
Init == x = <<1, 2, 3>> /\ n = 0
Next == n < 4 /\ n' = n + 1 /\ x' = IF n = 2 THEN {past} ELSE <<x[2], x[3], x[1]>>
Con == Len(x) = 3
Inv == TRUE"
        );
        Case::new(name, &body, &format!("{CFG}CONSTRAINT Con\n")).compiles(End::Pass, (3, 4, 3));
    }
}
