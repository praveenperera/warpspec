//! TLC applies Java overrides only to matching declarations

use crate::support::{Verdict, assert_verdict};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn scoped_function_value_survives_unary_java_method() {
    let spec = r#"---- MODULE M ----
EXTENDS Combinatorics
VARIABLE x
Init == x = factorial
Next == UNCHANGED x
Inv == x = 7
====
"#;
    assert_verdict(
        "scoped factorial",
        spec,
        &format!("{CFG}CONSTANT factorial = [Combinatorics] 7\n"),
        &[],
        Verdict::Ok(1, 2),
    );
}

#[test]
fn sequence_string_callbacks() {
    let spec = r#"---- MODULE M ----
EXTENDS SequencesExt
VARIABLE x
Init == x = ReplaceFirstSubSeq("X", "ab", "abab")
Next == UNCHANGED x
Inv == /\ x = "Xab"
       /\ ReplaceAllSubSeqs("X", "ab", "abab") = "XX"
       /\ ReplaceAllSubSeqs("X", "", "ab") = "XaXb"
       /\ ReplaceFirstSubSeq("X", "", "ab") = "Xab"
====
"#;
    assert_verdict("string replacements", spec, CFG, &[], Verdict::Ok(1, 2));
}
#[test]
fn register_wrapper_uses_configured_getter() {
    let spec = r#"---- MODULE M ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Get(key, default) == 11
ASSUME TLCGetAndSet(5, +, 1, 0) = 11
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
"#;
    assert_verdict(
        "source wrapper",
        spec,
        &format!("{CFG}CONSTANT TLCGetOrDefault <- Get\n"),
        &[],
        Verdict::Ok(1, 2),
    );
}
#[test]
fn random_wrapper_uses_configured_draw() {
    let spec = r#"---- MODULE M ----
EXTENDS Naturals, Randomization, Bitwise
VARIABLE x
Draw(k, n, s) == {{}}
Init == x = TestRandomSetOfSubsets(0, 0, {})
Next == UNCHANGED x
Inv == /\ x = <<1, 1, 1, 1, 1>>
       /\ (3 & 2) = 2 /\ (3 | 4) = 7 /\ (3 ^^ 2) = 1
====
"#;
    assert_verdict(
        "source wrapper",
        spec,
        &format!("{CFG}CONSTANT RandomSetOfSubsets <- Draw\n"),
        &[],
        Verdict::Ok(1, 2),
    );
}
