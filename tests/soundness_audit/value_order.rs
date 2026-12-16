//! TLC orders sets by size and members, and functions by their current domain order

use crate::support::{Expect, Tlc, assert_report, check_every_run};
use serde_json::json;

fn verify(body: &str, config: &str, want: Tlc<'_>, compiled: Tlc<'_>) {
    let tla = format!("---- MODULE M ----\nEXTENDS Naturals, TLC, {body}\n====\n");
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{config}\n");
    for (run, code, report) in check_every_run(&tla, &cfg, &[], &[]) {
        let expected = Expect {
            tier0: want,
            compiled,
            compact: compiled,
        }
        .of(run);
        let at = format!("{run:?} {body}");
        let report = assert_report(&at, code, report, &expected);
        if matches!(expected, Tlc::Refused) {
            assert_eq!(report["result"], "stopped", "{at}");
            assert!(
                report["trace"].is_null() && report["stats"].is_null(),
                "{at}"
            );
        }
    }
}

#[test]
fn one_set_in_two_forms_cannot_get_two_slots() {
    for inv in ["", "INVARIANT Inv"] {
        verify(
            r"FiniteSets
VARIABLE s
S1 == [a : {1}, b : {2}]
S2 == {[a |-> 1, b |-> 2]}
Init == s = {S1}
Next == s' = s \cup {S2}
Inv == Cardinality(s) = 1",
            inv,
            Tlc::Passed((1, 2, 1)),
            Tlc::Refused,
        );
    }
}

#[test]
fn a_smaller_described_set_precedes_a_larger_interval() {
    let records = json!([{"a":1,"b":1},{"a":1,"b":2}]);
    let trace = [json!({"s":[records]}), json!({"s":[records,[1,2,3]]})];
    let want = Tlc::Violated("Inv", &trace);
    verify(
        r"FiniteSets
VARIABLE s
S1 == [a : {1}, b : {1, 2}]
S2 == 1..3
Init == s = {S1}
Next == s' = s \cup {S2}
Inv == Cardinality(s) = 1",
        "INVARIANT Inv",
        want,
        want,
    );
}

#[test]
fn comparison_of_computed_names_depends_on_intern_order() {
    let pass = Tlc::Passed((2, 3, 2));
    verify(
        r"Sequences, SequencesExt
VARIABLE x
Init == x = Len(ToString(10 + 10)) - 2
Next == x' = Len(SetToSeq([a : {ToString(50 + 50), ToString(10 + 10)}])[1].a)
Inv == x \in {0, 2}",
        "INVARIANT Inv",
        pass,
        Tlc::Refused,
    );
    verify(
        r"Sequences
VARIABLE x
Init == x = Len(ToString(10 + 10)) - 2
Next == LET S1 == [a : {ToString(50 + 50)}] S2 == [a : {ToString(10 + 10)}]
        IN x' = Len((CHOOSE r \in (CHOOSE s \in {S1, S2} : TRUE) : TRUE).a)
Inv == x \in {0, 2}",
        "INVARIANT Inv",
        pass,
        Tlc::Refused,
    );
    verify(
        r#"Sequences, FiniteSets
VARIABLE x
Init == x = Len(ToString(10 + 10)) - 2
Next == LET k1 == ToString(10 + 10) k2 == ToString(50 + 50)
            f1 == (k1 :> 1) @@ (k2 :> "ok") f2 == (k1 :> "bad") @@ (k2 :> "diff")
        IN x' = Cardinality({f1, f2})"#,
        "",
        Tlc::Successor(75, "next_evaluation", &[json!({"x":0})]),
        Tlc::Refused,
    );
}

#[test]
fn failed_constant_normalization_preserves_construction_order() {
    let want = Tlc::Passed((1, 2, 1));
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let tla = r#"---- MODULE M ----
EXTENDS TLC
VARIABLE x
Prior == [z1 |-> 0, a1 |-> 0]
ASSUME PrintT("a1" :> 1 @@ "z1" :> 1)
Init == x = 0 /\ LET p == "a1" :> 1 @@ "z1" :> 2
                 IN /\ PrintT(<<p, p :> 9>>)
                    /\ PrintT(ToString(p))
                    /\ PrintT(<<2>> :> 1 @@ <<1>> :> 2)
                    /\ PrintT(ToString(([a |-> 1] :> 2) @@ (<<1, 2>> :> 1)))
Next == x' = x
Inv == TRUE
===="#;
    for (run, code, v) in check_every_run(tla, cfg, &[], &[]) {
        let report = assert_report(&format!("{run:?}"), code, v, &want);
        assert_eq!(
            report["prints"],
            json!([
                "[z1 |-> 1, a1 |-> 1]",
                "<<[z1 |-> 2, a1 |-> 1], ([a1 |-> 1, z1 |-> 2] :> 9)>>",
                r#""[a1 |-> 1, z1 |-> 2]""#,
                "(<<1>> :> 2 @@ <<2>> :> 1)",
                r#""([a |-> 1] :> 2 @@ <<1, 2>> :> 1)""#,
            ]),
            "{run:?}"
        );
    }
    for init in [
        r"PrintT(f) /\ x = 0",
        r"Print(f, 0) = 0 /\ x = 0",
        r"f = f /\ x = 0",
        r"f = (1 :> 1) \/ x = 0",
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nf == ([a |-> 1] :> 2) @@ (<<1, 2>> :> 1)\nInit == {init}\nNext == x' = x\nInv == TRUE\n===="
        );
        for (run, code, v) in check_every_run(&tla, cfg, &[], &[]) {
            let at = format!("{init} {run:?}");
            let report = assert_report(&at, code, v, &Tlc::InitEvaluation);
            assert_eq!(report["prints"], json!([]), "{at}");
        }
    }
    verify(
        r#"FiniteSets
VARIABLE x
C == << (<<2>> :> 1) @@ (<<1>> :> 2), {1, "a"} >>
Init == x = ToString(C[1])
Next == x' = x
Inv == x = "(<<2>> :> 1 @@ <<1>> :> 2)""#,
        "INVARIANT Inv",
        want,
        want,
    );
}

#[test]
fn excessive_format_precision_is_a_refusal() {
    verify(
        r#"IOUtils
VARIABLE x
Init == x = 0
Next == x' = x
ASSUME IOExecTemplate(<<"/bin/true", "%.2000000s">>, <<"x">>).exitValue = 0"#,
        "",
        Tlc::Refused,
        Tlc::Refused,
    );
}

#[test]
fn bag_string_keys_that_are_not_identifiers_print_as_functions() {
    let pass = Tlc::Passed((1, 2, 1));
    for assertion in [
        r#"ToString(("0" :> 1) (+) ("1" :> 2)) = "(\"0\" :> 1 @@ \"1\" :> 2)""#,
        r#"ToString(("0" :> 1) (+) ("0" :> 2)) = "(\"0\" :> 3)""#,
    ] {
        verify(
            &format!("Bags\nVARIABLE x\nInit == x = 0\nNext == x' = x\nASSUME {assertion}"),
            "",
            pass,
            pass,
        );
    }
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, TLC, Bags
VARIABLE x
Init == x = (("0" :> 1) (+) ("1" :> 2))
Next == x' = x
Inv == x = <<>>
===="#;
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";
    for (run, code, v) in check_every_run(tla, cfg, &[], &[]) {
        let trace = [json!({"x":{"0":1,"1":2}})];
        let report = assert_report(&format!("{run:?}"), code, v, &Tlc::Violated("Inv", &trace));
        assert_eq!(
            report["trace"][0]["tla"]["x"], r#"("1" :> 2 @@ "0" :> 1)"#,
            "{run:?}"
        );
    }
}
