//! Filters and quantifiers over a set of records where a condition reads the member and a value
//! only a run tells, beside conditions on the member alone, and one whose first condition fails.
//! The counts and the violations are TLC 2026.11.28's

use crate::harness::counts;
use crate::support::check_all_modes;

const MAIL: &str = r#"---- MODULE Mail ----
EXTENDS Naturals, FiniteSets
CONSTANTS p, q
VARIABLES msgs, cur, got

Message == [type : {"a"}, bal : 0..1] \cup [type : {"b"}, acc : {p, q}, bal : {1}]
From(x) == {m \in msgs : m.type = "b" /\ m.acc = x}
Other == CHOOSE x \in {p, q} : x # cur

Init == msgs = {} /\ cur = p /\ got = 0

Send ==
  /\ \E m \in Message \ msgs : msgs' = msgs \cup {m}
  /\ UNCHANGED <<cur, got>>

Look ==
  /\ cur' = Other
  /\ got' = IF \E m \in msgs : m.type = "b" /\ m.acc = cur
              THEN Cardinality(From(cur)) + Cardinality(From(Other))
              ELSE 0
  /\ (\A m \in msgs : m.type = "b" => m.acc # cur) => got' = 0
  /\ UNCHANGED msgs

Next == Send \/ Look

Kept ==
  /\ got <= Cardinality({m \in msgs : ~(m.type = "a")})
  /\ (\E m \in msgs : m.type = "b" /\ \E n \in msgs : n.type = "a" /\ n.bal = m.bal)
       <=> Cardinality(msgs) > Cardinality({m \in msgs : m.type = "a" => m.bal = 0}) /\ From(p) \cup From(q) # {}
Apart == ~(got = 2 /\ \A m \in msgs : m.type = "a" => m.bal = got - 1)
Unguarded == \A m \in msgs : m.acc = cur => m.type = "b"
====
"#;

fn cfg(invariant: &str) -> String {
    format!("CONSTANTS p = p q = q\nINIT Init\nNEXT Next\nINVARIANT {invariant}\n")
}

#[test]
fn a_mask_for_each_value_keeps_the_members_a_loop_would() {
    let dir = tempfile::tempdir().expect("temp dir");
    check_all_modes(dir.path(), "Mail", MAIL, &cfg("Kept"), |at, code, v| {
        assert_eq!(code, Some(0), "{at}: {v}");
        assert_eq!(counts(v), (56, 153, 7), "{at}: {v}");
    });
    check_all_modes(dir.path(), "Mail", MAIL, &cfg("Apart"), |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "Apart", "{at}: {v}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(4), "{at}: {v}");
    });
}

/// TLC reads the field no member need have before the condition that tells
#[test]
fn a_condition_that_fails_for_a_member_still_fails() {
    let dir = tempfile::tempdir().expect("temp dir");
    check_all_modes(
        dir.path(),
        "Mail",
        MAIL,
        &cfg("Unguarded"),
        |at, code, v| {
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["trace"].as_array().map(Vec::len), Some(2), "{at}: {v}");
        },
    );
}
