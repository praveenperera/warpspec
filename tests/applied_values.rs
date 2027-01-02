//! Function domains and Java operator arguments at the point where TLC evaluates them

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};
use serde_json::json;

enum Outcome {
    Pass(u64, u64),
    InitError,
}

#[derive(Clone, Copy)]
enum Compilation {
    Required,
    Refused,
    MayDecline,
}

fn check(source: &str, outcome: Outcome, prints: &[&str], compilation: Compilation) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("M.tla");
    std::fs::write(&spec, source).unwrap();
    std::fs::write(spec.with_extension("cfg"), "INIT Init\nNEXT Next\n").unwrap();
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let output = run(&[
            "check",
            spec.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&output);
        let case = format!("{backend}: {source}\n{v}");
        assert_eq!(
            output.status.code().map(i64::from),
            v["exit_code"].as_i64(),
            "{case}"
        );
        assert!(v["trace"].is_null() && v["violation"].is_null(), "{case}");
        let forced = matches!(backend, "jit" | "rustc");
        let decline = match compilation {
            Compilation::Required => false,
            Compilation::Refused => true,
            Compilation::MayDecline => output.status.code() == Some(1),
        };
        if forced && decline {
            assert_eq!(output.status.code(), Some(1), "{case}");
            assert_eq!(v["result"], "stopped", "{case}");
            assert_eq!(v["error"]["reason"], "unsupported", "{case}");
            for part in ["cpu_backend", "stats", "stopped_bfs", "compiled_bfs"] {
                assert!(v[part].is_null(), "{part} {case}");
            }
            assert_eq!(v["prints"], json!([]), "{case}");
            continue;
        }
        assert_eq!(v["prints"], json!(prints), "{case}");
        match outcome {
            Outcome::Pass(generated, distinct) => {
                assert_eq!(output.status.code(), Some(0), "{case}");
                assert_eq!(v["result"], "ok", "{case}");
                assert_eq!(counts(&v), (distinct, generated, distinct), "{case}");
                assert_eq!(v["stats"]["init"], 1, "{case}");
                assert!(v["error"].is_null(), "{case}");
                if forced {
                    assert_eq!(v["cpu_backend"], backend, "{case}");
                }
            }
            Outcome::InitError => {
                assert_eq!(output.status.code(), Some(75), "{case}");
                assert_eq!(v["error"]["kind"], "init_evaluation", "{case}");
                assert_eq!(counts(&v), (0, 0, 0), "{case}");
            }
        }
    }
}

#[test]
fn selected_domains_retain_the_callers_values() {
    for (expr, global, compilation) in [
        (
            r"LET r[t \in {V}] == Len(t) IN r[<<1,2,3>>]",
            "",
            Compilation::Required,
        ),
        (
            r"LET r[t \in {Len(V)}] == t IN r[3]",
            "",
            Compilation::Required,
        ),
        (
            r"[t \in {V} |-> Len(t)][<<1,2,3>>]",
            "",
            Compilation::Required,
        ),
        (
            r"LET r == [t \in {V} |-> Len(t)] IN r[<<1,2,3>>]",
            "",
            Compilation::Required,
        ),
        ("LenOf(V)", "", Compilation::Refused),
        (
            "GlobalLen[<<1,2,3>>]",
            r"GlobalLen[t \in {V}] == Len(t)",
            Compilation::Refused,
        ),
    ] {
        let source = format!("{DOMAIN}\n{global}\nInit == x = {expr}\nNext == UNCHANGED x\n====");
        check(&source, Outcome::Pass(2, 1), &[], compilation);
    }
}

const DOMAIN: &str = r#"---- MODULE M ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Variant(tag, val) == [t \in {tag} |-> val]
VariantGetOrElse(tag, v, d) == IF tag \in DOMAIN v THEN v[tag] ELSE d
V == VariantGetOrElse("A", Variant("B", CASE FALSE -> <<1>>), <<1,2,3>>)
LenOf(s) == LET r[t \in {s}] == Len(t) IN r[s]"#;

#[test]
fn a_domain_effect_runs_once_even_when_the_body_recurses() {
    for (expr, print) in [
        (
            r"LET r[t \in {Print(7,V)}] == Len(t) IN r[<<1,2,3>>]",
            "7  <<1, 2, 3>>",
        ),
        (
            r"LET r[t \in {Print(7,1),2}] == IF t = 1 THEN 0 ELSE r[1] IN r[2]",
            "7  1",
        ),
    ] {
        let source = format!("{DOMAIN}\nInit == x = {expr}\nNext == UNCHANGED x\n====");
        check(
            &source,
            Outcome::Pass(2, 1),
            &[print],
            Compilation::MayDecline,
        );
    }
}

#[test]
fn next_enters_the_selected_action_but_init_builds_every_entry() {
    check(
        r"---- MODULE M ----
EXTENDS Integers, Sequences, TLC
VARIABLES x,y
Init == x = 1 /\ y = 0
Next == [i \in {1} |-> y' = i][1] /\ UNCHANGED x
====",
        Outcome::Pass(3, 2),
        &[],
        Compilation::Required,
    );
    for (other, outcome) in [
        ("CASE FALSE -> TRUE", Outcome::InitError),
        ("TRUE", Outcome::Pass(2, 1)),
    ] {
        let source = format!(
            r"---- MODULE M ----
EXTENDS Integers, Sequences, TLC
VARIABLE y
Init == [i \in {{1,2}} |-> IF i = 1 THEN TRUE ELSE {other}][1] /\ y = 1
Next == UNCHANGED y
===="
        );
        check(&source, outcome, &[], Compilation::Required);
    }
}

#[test]
fn java_checks_operator_arguments_before_iterating() {
    let refused = [
        ("SequencesExt", "SortSeq(<<>>, Bin)"),
        ("SequencesExt", "SelectInSeq(<<>>, Op)"),
        ("SequencesExt", "SelectLastInSeq(<<>>, Op)"),
        ("SequencesExt", "SelectInSubSeq(<<>>, 1, 0, Op)"),
        ("SequencesExt", "SelectLastInSubSeq(<<>>, 1, 0, Op)"),
        ("FiniteSetsExt", "Quantify({}, Op)"),
        ("Bags", "BagOfAll(Op, <<>>)"),
        (
            "GraphViz",
            "DotDiGraph([node |-> {}, edge |-> {}], Good, Op)",
        ),
        ("VectorClocks", "CausalOrder(<<>>, Good, Good, Op)"),
        ("GraphViz", "DotDiGraph([node |-> {}, edge |-> {}], Op, Op)"),
        ("VectorClocks", "CausalOrder(<<>>, Op, Op, Op)"),
    ];
    let folds = [
        ("SequencesExt", "FoldLeft(Bin, 0, <<>>)"),
        ("SequencesExt", "FoldRight(Bin, <<>>, 0)"),
        ("SequencesExt", "FoldLeftDomain(Bin, 0, <<>>)"),
        ("SequencesExt", "FoldRightDomain(Bin, <<>>, 0)"),
        ("SequencesExt", "FoldSeq(Bin, 0, <<>>)"),
        ("Functions", "FoldFunction(Bin, 0, <<>>)"),
        ("Functions", "FoldFunctionOnSet(Bin, 0, <<>>, {})"),
        ("FiniteSetsExt", "FoldSet(Bin, 0, {})"),
        ("BagsExt", "FoldBag(Bin, 0, <<>>)"),
    ];
    let selected = ("SequencesExt", "SelectSeq(<<1>>, Op)");
    let cases = (refused.map(|c| (c, Compilation::Refused)).into_iter())
        .chain(folds.map(|c| (c, Compilation::Required)))
        .chain([(selected, Compilation::Required)]);
    for ((module, expr), operator) in cases {
        for (op, bin, outcome, compilation) in [
            // where Init fails on a literal, the interpreter answers for a declined search
            ("1", "1", Outcome::InitError, Compilation::Required),
            ("TRUE", "a < b", Outcome::Pass(2, 1), operator),
        ] {
            let source = format!(
                "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC, {module}\nVARIABLE x\nOp(a) == {op}\nBin(a,b) == {bin}\nGood(a) == a\nInit == x = {expr}\nNext == UNCHANGED x\n===="
            );
            check(&source, outcome, &[], compilation);
        }
    }
}

#[test]
fn only_select_seq_skips_the_literal_check_on_empty_input() {
    for (body, outcome) in [
        ("1", Outcome::InitError),
        (r#""bad""#, Outcome::InitError),
        ("TRUE", Outcome::Pass(2, 1)),
        ("a + 1", Outcome::Pass(2, 1)),
    ] {
        let source = format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC, SequencesExt\nVARIABLE x\nOp(a) == {body}\nInit == x = RemoveFirstMatch(<<>>, Op)\nNext == UNCHANGED x\n===="
        );
        let compilation = match outcome {
            Outcome::InitError => Compilation::Required,
            Outcome::Pass(..) => Compilation::Refused,
        };
        check(&source, outcome, &[], compilation);
    }
    for expr in ["SelectSeq(<<>>, Op)", "Len(SelectSeq(<<>>, Op))"] {
        let source = format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC, SequencesExt\nVARIABLE x\nOp(a) == 1\nInit == x = {expr}\nNext == UNCHANGED x\n===="
        );
        check(&source, Outcome::Pass(2, 1), &[], Compilation::Required);
    }
}
