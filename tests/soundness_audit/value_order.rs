//! TLC orders sets by size and members, and functions by their current domain order

use crate::support::{
    Expect, Tlc, Verdict, assert_report, assert_verdict, assert_verdict_past, check_every_run,
};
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

/// A function over 32 or more keys of several kinds holds them in TLC's order, which sorts
/// by size before kind, so TLC's binary search finds each key the way TLC does
#[test]
fn mixed_keys_are_searched_in_tlc_order() {
    let module = |inv: &str| {
        format!(
            r"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {{0, 1}}
Next == UNCHANGED x
S == {{<<j>> : j \in 1..11}} \cup {{(5 :> j @@ 6 :> 0) : j \in 1..11}} \cup {{<<j, 0, 0>> : j \in 1..11}}
H == [k \in S |-> IF k \in {{<<5, 0, 0>>, <<6, 0, 0>>}} THEN 1 ELSE 0]
Inv == x # 0 \/ {inv}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for inv in [
        "H[<<5, 0, 0>>] = 0",
        "H[<<x + 5, 0, 0>>] = 0",
        "H[(5 :> 3 @@ 6 :> 0)] = 1",
    ] {
        assert_verdict(inv, &module(inv), cfg, &[], Verdict::Violated(12, "Inv"));
    }
}

/// Two equal functions TLC holds apart, one in an order whose first key cannot compare
/// itself with the argument, keep apart through a selection, a tuple and an application, so
/// each state looks its key up as TLC does
#[test]
fn equal_functions_in_different_orders_keep_apart() {
    let module = |inv: &str| {
        format!(
            r"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {{0, 1}}
Next == UNCHANGED x
Bad == [a |-> 1, b |-> 2] :> 0 @@ <<1>> :> 0
Good == [k \in {{<<1>>, [a |-> 1, b |-> 2]}} |-> 0]
Inv == {inv}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for lookup in [
        "(IF x = 0 THEN Bad ELSE Good)[<<1>>]",
        "(IF x = 0 THEN <<Bad>> ELSE <<Good>>)[1][<<1>>]",
        r"[i \in {0, 1} |-> IF i = 0 THEN Bad ELSE Good][x][<<1>>]",
    ] {
        // only the state that selects Bad fails
        for (skip, verdict) in [(0, Verdict::Ok(2, 4)), (1, Verdict::Error(75))] {
            let inv = format!("x = {skip} \\/ {lookup} = 0");
            assert_verdict(&inv, &module(&inv), cfg, &[], verdict);
        }
    }
}

/// TLC sorts a set from the order it holds the members in, and a record only compares itself
/// with a tuple as the receiver of a smaller one's comparison, so whether the sort stops
/// depends on that order: `{[a |-> 0], <<0, 0>>}` passes and `{<<0, 0>>, [a |-> 0]}` raises,
/// as does the domain of a merge that holds the record first. A literal and a merged
/// function keep their construction order. A runtime set can lose that order, so the
/// generator refuses it when the order decides the result
#[test]
fn a_set_sort_follows_the_order_it_holds_members_in() {
    let module = |init: &str, inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == {init}\nNext == UNCHANGED x\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (inv, verdict) in [
        ("{[a |-> 0], <<0, 0>>} # {}", Verdict::Ok(1, 2)),
        ("{<<0, 0>>, [a |-> 0]} # {}", Verdict::Error(75)),
        ("{<<0, 0>>, [a |-> 0], <<1, 1>>} # {}", Verdict::Error(75)),
        ("{[a |-> 0], <<0, 0>>, <<1, 1>>} # {}", Verdict::Ok(1, 2)),
    ] {
        assert_verdict(inv, &module("x = 0", inv), cfg, &[], verdict);
    }
    for (inv, tier0) in [
        ("{[a |-> x], <<x, 0>>} # {}", Verdict::Ok(2, 4)),
        ("{<<x, 0>>, [a |-> x]} # {}", Verdict::Error(75)),
        ("{[a |-> 0], <<x, 0>>} # {}", Verdict::Ok(2, 4)),
    ] {
        let tla = module(r"x \in {0, 1}", inv);
        assert_verdict_past(inv, &tla, cfg, &[], Verdict::Refused, tier0);
    }
    let inv = "DOMAIN (([a |-> 0] :> x) @@ (<<0, 0>> :> x)) # {}";
    assert_verdict(
        inv,
        &module(r"x \in {0, 1}", inv),
        cfg,
        &[],
        Verdict::ErrorTrace(75, "x", &["0"]),
    );
}

/// Two functions with the same graph that TLC holds apart, one whose lookup of `<<1>>` asks
/// a record first and raises, one normalized so the tuple answers: a set built from either
/// keeps the one it was built from, so the function a quantifier or `CHOOSE` picks still
/// raises or answers as TLC's does
#[test]
fn sets_of_equal_functions_keep_each_ones_identity() {
    let module = |inv: &str| {
        format!(
            r"---- MODULE M ----
EXTENDS Naturals, CBOR, Sequences, TLC
VARIABLE x
Init == x \in {{0, 1}}
Next == UNCHANGED x
Bad == [a |-> 1, b |-> 2] :> 0 @@ <<1>> :> 0
Good == FromCBOR(<<217,128,232,130,130,162,97,97,1,97,98,2,0,130,129,1,0>>)
Inv == {inv}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let pick = r"(CHOOSE f \in (IF x = 0 THEN {Bad} ELSE {Good}) : TRUE)[<<1>>] = 0";
    let every = r"\A f \in (IF x = 0 THEN {Bad} ELSE {Good}) : f[<<1>>] = 0";
    for (inv, verdict) in [
        (format!("x = 1 => {pick}"), Verdict::Ok(2, 4)),
        (format!("x = 0 => {pick}"), Verdict::Error(75)),
        (format!("x = 1 => {every}"), Verdict::Ok(2, 4)),
        (format!("x = 0 => {every}"), Verdict::Error(75)),
    ] {
        assert_verdict(&inv, &module(&inv), cfg, &[], verdict);
    }
}

/// A function a runtime value may be keeps the order it was built in and the error TLC's
/// lookup meets walking it, and an `IF` between two functions joins them entry by entry only
/// where TLC holds them alike apart from their images
#[test]
fn a_function_a_runtime_value_may_be_keeps_how_tlc_holds_it() {
    let module = |inv: &str| {
        format!(
            r"---- MODULE M ----
EXTENDS Naturals, CBOR, Sequences, TLC
VARIABLE x
Init == x \in {{0, 1}}
Next == UNCHANGED x
z == x
Bad == (<<>> :> z @@ [a |-> 1, b |-> 2] :> z) @@ (<<1>> :> z)
Good == FromCBOR(<<217,128,232,131,130,128,0,130,162,97,97,1,97,98,2,0,130,129,1,0>>)
Inv == {inv}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (inv, verdict) in [
        (
            r"x = 0 => (CHOOSE f \in {Bad} : TRUE)[<<1>>] = z",
            Verdict::Error(75),
        ),
        (
            r"x = 0 => \A f \in {Bad} : f[<<1>>] = z",
            Verdict::Error(75),
        ),
        (
            r"x = 1 \/ (CHOOSE f \in (IF x = 0 THEN {Bad} ELSE {0}) : TRUE)[<<1>>] = z",
            Verdict::Error(75),
        ),
        (r"x = 0 => Good[<<1>>] = z", Verdict::Ok(2, 4)),
    ] {
        assert_verdict(inv, &module(inv), cfg, &[], verdict);
    }
    // the arms differ in how TLC holds them, so the generator selects between whole values,
    // which it cannot list here
    for inv in [
        r"Append(<<0>>, IF x = 0 THEN Good ELSE Bad)[2][<<1>>] = 0",
        r"Append(<<0>>, IF x = 0 THEN Bad ELSE Good)[2][<<1>>] = 0",
        r"[<<0, 0>> EXCEPT ![2] = IF x = 0 THEN Good ELSE Bad][2][<<1>>] = 0",
        r"(<<0>> \o <<IF x = 0 THEN Good ELSE Bad>>)[2][<<1>>] = 0",
    ] {
        assert_verdict_past(
            inv,
            &module(inv),
            cfg,
            &[],
            Verdict::Refused,
            Verdict::Error(75),
        );
    }
}

/// A set inside another compares as TLC sorts it, wherever the comparison is made, and set
/// equality compares each pair of members it reaches, even a set's member with itself, and
/// none when the sizes differ
#[test]
fn nested_sets_compare_as_tlc_sorts_and_pairs_them() {
    let module = |inv: &str| {
        format!(
            r#"---- MODULE M ----
EXTENDS Naturals, FiniteSets, Functions
VARIABLE x
Init == x \in {{0, 1}}
Next == UNCHANGED x
Inv == {inv}
====
"#
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for inv in [
        r#"Cardinality({1..1, {1, "a"}}) = 2"#,
        r#"{[a |-> {1, "a"}], [a |-> {1}]} # {}"#,
        r#"{[a |-> {1, "a"}], [a |-> {1, "a"}]} # {}"#,
        r#"{<<{1, "a"}>>, <<{1}>>} # {}"#,
        r#"Cardinality({{1, "a"}, {1}}) = 2"#,
        r#"IsInjective(<<{1, "a"}, {1}>>)"#,
        r#"{{1, "a"}} = {{1, "a"}}"#,
    ] {
        assert_verdict(inv, &module(inv), cfg, &[], Verdict::Error(75));
    }
    // the interned arena would sort `{x, "a"}` as it builds it, which TLC does only where it
    // compares it, so the generator refuses
    for (inv, tier0) in [
        (r#"LET s == {{x, "a"}} IN s = s"#, Verdict::Error(75)),
        (r#"LET s == {{x, "a"}} IN s # {}"#, Verdict::Ok(2, 4)),
    ] {
        assert_verdict_past(inv, &module(inv), cfg, &[], Verdict::Refused, tier0);
    }
}
