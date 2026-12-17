//! Record-set membership and finiteness follow TLC's field-interning order (`UniqueString` token
//! rank), not alphabetical order (TLC 2026.11.28). Comparing `[b |-> "x", a |-> 1] \notin
//! [a : {2}, b : {1}]` raises exit 76 when `b` is interned before `a` and passes when an earlier
//! definition interns `a` first; `IsFiniteSet([b : 1, a : {}])` likewise raises exit 76 when `b`
//! is interned first and passes when `a` is interned first
//!
//! TLC holds a record or function as it was built until something normalizes it, and every
//! printer shows the order it holds now. The checker once kept states whose records a VIEW,
//! a lazy set or the parallel wire left unnormalized, so they printed in their written order
//! where TLC's showed its order of the names, and a state memo served a set built from a
//! record TLC had since normalized. Each spec interns `a` before `b` (and `c` before `d`, `p`
//! before `q`), so a record written `[b |-> .., a |-> ..]` is out of TLC's order

use serde_json::json;

use crate::harness::AUTO_COLD;
use crate::support::{
    BACKENDS, Expect, Tlc, assert_every_run, assert_promoted, between, tlc, write_spec,
};

#[test]
fn record_set_membership_and_finiteness_follow_tlcs_field_order() {
    let trace = [json!({"x": 0}), json!({"x": 1})];
    for module in ["RecMemOrderErr", "RecMemOrderDynamic", "FiniteRecFirstErr"] {
        let want = Tlc::InvEvaluation(&trace);
        assert_every_run(module, &[], &Expect::everywhere(want));
        assert_promoted(module, &want);
    }
    for module in [
        "RecMemOrderInterned",
        "FiniteRecSecondErr",
        "FiniteRecInterned",
    ] {
        let want = Tlc::Passed((2, 2, 2));
        assert_every_run(module, &[], &Expect::everywhere(want));
        assert_promoted(module, &want);
    }
}

/// A spec, its cfg, the extra arguments of its check, and what TLC 2026.11.28 gives for it
struct Case<'a> {
    name: &'a str,
    tla: &'a str,
    cfg: &'a str,
    args: &'a [&'a str],
    exit: i32,
    /// The lines TLC prints, in order: every line starting `<<` or `"`
    prints: &'a [&'a str],
    /// TLC's totals line
    totals: Option<&'a str>,
    /// The counterexample from `State 1:` up to the totals line, each step named by its
    /// action as warpspec names it
    trace: Option<&'a str>,
}

const ORD: &str = "Ord == [a |-> 0, b |-> 0, c |-> 0, d |-> 0, p |-> 0, q |-> 0]";

/// Runs `case` on every CPU backend and asserts TLC's exit code, prints, totals and trace.
/// The cold default check answers as tier 0 does, which must be TLC's answer; a compiled
/// backend gives TLC's answer too or stops, unsupported, with no totals
fn follows_tlc(case: &Case<'_>) {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let tla = format!("---- MODULE {} ----\n{}\n====\n", case.name, case.tla);
    write_spec(d, case.name, &tla, case.cfg);
    for b in BACKENDS {
        let mut args = case.args.to_vec();
        args.push(case.name);
        let (code, text) = tlc(d, b, &args);
        let at = format!("{} on {b}", case.name);
        if b != AUTO_COLD
            && code == Some(1)
            && text.contains("warpspec stopped while generating its model")
        {
            assert!(!text.contains("states generated"), "{at}: {text}");
            continue;
        }
        assert_eq!(code, Some(case.exit), "{at}: {text}");
        let prints: Vec<&str> = text
            .lines()
            .filter(|l| l.starts_with("<<") || l.starts_with('"'))
            .collect();
        assert_eq!(prints, case.prints, "{at}: {text}");
        if let Some(totals) = case.totals {
            assert!(text.lines().any(|l| l == totals), "{at}: {text}");
        }
        if let Some(trace) = case.trace {
            assert_eq!(
                between(&text, "State 1:", "states generated"),
                trace,
                "{at}: {text}"
            );
        }
    }
}

/// A VIEW once kept the state unsettled, so a set literal's record printed as written
#[test]
fn a_view_keeps_a_record_in_a_set_literal_normalized() {
    follows_tlc(&Case {
        name: "ViewPlainRec",
        tla: &format!(
            "EXTENDS TLC\n{ORD}\nVARIABLE x, y\n\
             Init == x = [b |-> 1, a |-> 2] /\\ y = {{[d |-> 1, c |-> 2]}}\n\
             Next == UNCHANGED <<x, y>>\n\
             V == PrintT(<<\"view\", ToString(x), ToString(y)>>)\n\
             Inv == PrintT(<<\"inv\", ToString(x), ToString(y)>>)"
        ),
        cfg: "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\n",
        args: &[],
        exit: 0,
        prints: &[
            r#"<<"view", "[a |-> 2, b |-> 1]", "{[c |-> 2, d |-> 1]}">>"#,
            r#"<<"inv", "[a |-> 2, b |-> 1]", "{[c |-> 2, d |-> 1]}">>"#,
            r#"<<"view", "[a |-> 2, b |-> 1]", "{[c |-> 2, d |-> 1]}">>"#,
        ],
        totals: Some("2 states generated, 1 distinct states found, 0 states left on queue."),
        trace: None,
    });
}

/// A record inside a lazily held union, under a VIEW and without one
#[test]
fn a_kept_lazy_set_holds_its_record_normalized() {
    for (name, cfg, prints) in [
        (
            "ViewLazyRec1",
            "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\n",
            &[
                r#"<<"view", "{[a |-> 2, b |-> 1]}">>"#,
                r#"<<"inv", "{[a |-> 2, b |-> 1]}">>"#,
                r#"<<"view", "{[a |-> 2, b |-> 1]}">>"#,
            ][..],
        ),
        (
            "NoViewLazyRec1",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            &[r#"<<"inv", "{[a |-> 2, b |-> 1]}">>"#][..],
        ),
    ] {
        follows_tlc(&Case {
            name,
            tla: &format!(
                "EXTENDS TLC\n{ORD}\nVARIABLE x\n\
                 Init == x = {{[b |-> 1, a |-> 2]}} \\cup {{}}\nNext == UNCHANGED x\n\
                 V == PrintT(<<\"view\", ToString(x)>>)\nInv == PrintT(<<\"inv\", ToString(x)>>)"
            ),
            cfg,
            args: &[],
            exit: 0,
            prints,
            totals: Some("2 states generated, 1 distinct states found, 0 states left on queue."),
            trace: None,
        });
    }
}

/// A function over a lazy domain whose images are records, under a VIEW
#[test]
fn a_view_keeps_a_lazy_functions_records_normalized() {
    follows_tlc(&Case {
        name: "ViewLazyFcn",
        tla: &format!(
            "EXTENDS TLC\n{ORD}\nVARIABLE x\n\
             Init == x = [s \\in {{\"a\"}} \\cup {{\"b\"}} |-> [q |-> 1, p |-> 2]]\n\
             Next == UNCHANGED x\n\
             V == PrintT(<<\"view\", ToString(x)>>)\nInv == PrintT(<<\"inv\", ToString(x)>>)"
        ),
        cfg: "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\n",
        args: &[],
        exit: 0,
        prints: &[
            r#"<<"view", "[a |-> [p |-> 2, q |-> 1], b |-> [p |-> 2, q |-> 1]]">>"#,
            r#"<<"inv", "[a |-> [p |-> 2, q |-> 1], b |-> [p |-> 2, q |-> 1]]">>"#,
            r#"<<"view", "[a |-> [p |-> 2, q |-> 1], b |-> [p |-> 2, q |-> 1]]">>"#,
        ],
        totals: Some("2 states generated, 1 distinct states found, 0 states left on queue."),
        trace: None,
    });
}

/// Without a VIEW, a written record and a set literal's record in the kept state
#[test]
fn a_kept_state_holds_its_records_normalized() {
    follows_tlc(&Case {
        name: "NoViewPlainRec",
        tla: &format!(
            "EXTENDS TLC\n{ORD}\nVARIABLE x, y\n\
             Init == x = [b |-> 1, a |-> 2] /\\ y = {{[d |-> 1, c |-> 2]}}\n\
             Next == UNCHANGED <<x, y>>\n\
             Inv == PrintT(<<\"inv\", ToString(x), ToString(y)>>)"
        ),
        cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        args: &[],
        exit: 0,
        prints: &[r#"<<"inv", "[a |-> 2, b |-> 1]", "{[c |-> 2, d |-> 1]}">>"#],
        totals: Some("2 states generated, 1 distinct states found, 0 states left on queue."),
        trace: None,
    });
}

/// States that cross the parallel workers' wire keep their records normalized
#[test]
fn records_crossing_the_parallel_wire_stay_normalized() {
    follows_tlc(&Case {
        name: "ParRecStr",
        tla: "EXTENDS TLC, Naturals\nOrd == [a |-> 0, b |-> 0]\nVARIABLES i, j, r\n\
              Init == i \\in 1..64 /\\ j = 0 /\\ r = [b |-> 1, a |-> 2]\n\
              Next == \\/ j < 3 /\\ j' = j + 1 /\\ i' = i /\\ r' = r\n\
              \x20       \\/ j = 3 /\\ UNCHANGED <<i, j, r>>\n\
              Inv == ToString(r) = \"[a |-> 2, b |-> 1]\"",
        cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        args: &["-workers", "4"],
        exit: 0,
        prints: &[],
        totals: Some("320 states generated, 256 distinct states found, 0 states left on queue."),
        trace: None,
    });
}

/// An ALIAS that chooses from a record set shows the set's normalized member, alone and
/// nested in a record the ALIAS writes
#[test]
fn an_alias_from_a_record_set_prints_normalized() {
    follows_tlc(&Case {
        name: "RecSetAliasOrd",
        tla: "Ord == [a |-> 0, b |-> 0]\nVARIABLE x\nInit == x = 0 /\\ \"a\" = \"a\"\n\
              Next == x = 0 /\\ x' = 1\nInv == x = 0\n\
              A == CHOOSE r \\in [b : {x}, a : {2}] : TRUE",
        cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n",
        args: &[],
        exit: 12,
        prints: &[],
        totals: Some("2 states generated, 2 distinct states found, 0 states left on queue."),
        trace: Some(
            "State 1: <Initial predicate>\n/\\ a = 2\n/\\ b = 0\n\n\
             State 2: <Next>\n\
             /\\ a = 2\n/\\ b = 1\n",
        ),
    });
    follows_tlc(&Case {
        name: "RecSetAliasNestedOrd",
        tla: "Ord == [a |-> 0, b |-> 0]\nVARIABLE x\nInit == x = 0 /\\ \"a\" = \"a\"\n\
              Next == x = 0 /\\ x' = 1\nInv == x = 0\n\
              A == [x |-> x, r |-> CHOOSE r \\in [b : {x}, a : {2}] : TRUE]",
        cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n",
        args: &[],
        exit: 12,
        prints: &[],
        totals: Some("2 states generated, 2 distinct states found, 0 states left on queue."),
        trace: Some(
            "State 1: <Initial predicate>\n/\\ x = 0\n/\\ r = [a |-> 2, b |-> 0]\n\n\
             State 2: <Next>\n\
             /\\ x = 1\n/\\ r = [a |-> 2, b |-> 1]\n",
        ),
    });
}

/// The state memo of a set built from a primed variable: a key equal to the last one but
/// held in another order must not be served the last one's printed result
#[test]
fn a_state_memo_serves_no_result_printed_in_another_order() {
    let memo = |head: &str, f: &str, steps: &str| {
        format!(
            "{head}\nVARIABLES x, y\nF == {f}\nInit == x = [a |-> 1, b |-> 2] /\\ y = 0\n\
             Next == \\/ /\\ y = 0\n{steps}\n        \\/ y = 1 /\\ UNCHANGED <<x, y>>"
        )
    };
    let totals = Some("3 states generated, 2 distinct states found, 0 states left on queue.");
    let cfg = "INIT Init\nNEXT Next\n";
    follows_tlc(&Case {
        name: "MemoNorm",
        tla: &memo(
            "EXTENDS TLC",
            "{s \\in {ToString(x)} : TRUE}",
            "           /\\ x' = [b |-> 2, a |-> 1]\n           /\\ y' = 1\n\
             \x20          /\\ PrintT(<<\"first\", F'>>)\n\
             \x20          /\\ \"[b |-> 2, a |-> 1]\" \\in F'\n\
             \x20          /\\ x' = [a |-> 1, b |-> 2]\n\
             \x20          /\\ PrintT(<<\"second\", F'>>)\n\
             \x20          /\\ \"[a |-> 1, b |-> 2]\" \\in F'",
        ),
        cfg,
        args: &[],
        exit: 0,
        prints: &[
            r#"<<"first", {"[b |-> 2, a |-> 1]"}>>"#,
            r#"<<"second", {"[a |-> 1, b |-> 2]"}>>"#,
        ],
        totals,
        trace: None,
    });
    for (name, f, last, first, second) in [
        (
            "MemoKey",
            "{r \\in {x} : TRUE}",
            "",
            r#"<<"first", "{[b |-> 2, a |-> 1]}">>"#,
            r#"<<"second", "{[a |-> 1, b |-> 2]}">>"#,
        ),
        (
            "MemoExcept",
            "{r \\in {[x EXCEPT !.a = 3]} : TRUE}",
            "\n           /\\ ToString(F') = \"{[a |-> 3, b |-> 2]}\"",
            r#"<<"first", "{[b |-> 2, a |-> 3]}">>"#,
            r#"<<"second", "{[a |-> 3, b |-> 2]}">>"#,
        ),
    ] {
        follows_tlc(&Case {
            name,
            tla: &memo(
                "EXTENDS TLC, Naturals\nOrd == [a |-> 0, b |-> 0]",
                f,
                &format!(
                    "           /\\ y' = 1\n           /\\ x' = [b |-> 2, a |-> 1]\n\
                     \x20          /\\ PrintT(<<\"first\", ToString(F')>>)\n\
                     \x20          /\\ x' = [a |-> 1, b |-> 2]\n\
                     \x20          /\\ PrintT(<<\"second\", ToString(F')>>){last}"
                ),
            ),
            cfg,
            args: &[],
            exit: 0,
            prints: &[first, second],
            totals,
            trace: None,
        });
    }
}

/// A memoized result that a comparison later normalizes in place: TLC's next read shows the
/// same set object, so both prints show the order the comparison left
#[test]
fn a_state_memo_result_keeps_the_order_a_comparison_left() {
    follows_tlc(&Case {
        name: "MemoResult",
        tla: "EXTENDS TLC, Naturals\nOrd == [a |-> 0, b |-> 0]\nVARIABLES x, y\n\
              F == {r \\in {[b |-> x, a |-> 0]} : TRUE}\nInit == x = 0 /\\ y = 0\n\
              Next == \\/ /\\ y = 0\n           /\\ y' = 1\n           /\\ x' = 0\n\
              \x20          /\\ PrintT(<<\"first\", ToString(F')>>)\n\
              \x20          /\\ F' = {[a |-> 0, b |-> 0]}\n\
              \x20          /\\ PrintT(<<\"second\", ToString(F')>>)\n\
              \x20          /\\ ToString(F') = \"{[b |-> 0, a |-> 0]}\"\n\
              \x20       \\/ y = 1 /\\ UNCHANGED <<x, y>>",
        cfg: "INIT Init\nNEXT Next\n",
        args: &[],
        exit: 0,
        prints: &[
            r#"<<"first", "{[b |-> 0, a |-> 0]}">>"#,
            r#"<<"second", "{[b |-> 0, a |-> 0]}">>"#,
        ],
        totals: Some("3 states generated, 2 distinct states found, 0 states left on queue."),
        trace: None,
    });
}

/// Reading a written record's domain, range and fields iterates TLC's order of the names,
/// whatever order the record prints in
#[test]
fn iterating_a_written_record_follows_the_names_order() {
    follows_tlc(&Case {
        name: "OrdObs",
        tla: "EXTENDS Sequences, SequencesExt, Functions, TLC, Naturals\n\
              Ord == [a |-> 0, b |-> 0]\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
              R == [b |-> 2, a |-> 1]\n\
              ASSUME PrintT(<<\"seq\", SetToSeq(DOMAIN R)>>)\n\
              ASSUME PrintT(<<\"dom\", DOMAIN R>>)\n\
              ASSUME PrintT(<<\"quant\", \\E k \\in DOMAIN R : PrintT(k)>>)\n\
              ASSUME PrintT(<<\"map\", {PrintT(k) : k \\in DOMAIN R}>>)\n\
              ASSUME PrintT(<<\"fcn\", [k \\in DOMAIN R |-> PrintT(k)]>>)\n\
              ASSUME PrintT(<<\"range\", Range(R)>>)\n\
              ASSUME PrintT(<<\"choose\", CHOOSE k \\in DOMAIN R : TRUE>>)\n\
              ASSUME PrintT(<<\"fold\", FoldFunction(LAMBDA v, acc : Append(acc, v), <<>>, R)>>)\n\
              ASSUME PrintT(<<\"err\", \\A k \\in DOMAIN R : k = \"b\" => 1 \\div 0 = 0>>)",
        cfg: "INIT Init\nNEXT Next\n",
        args: &[],
        exit: 10,
        prints: &[
            r#"<<"seq", <<"a", "b">>>>"#,
            r#"<<"dom", {"a", "b"}>>"#,
            r#""a""#,
            r#"<<"quant", TRUE>>"#,
            r#""a""#,
            r#""b""#,
            r#"<<"map", {TRUE}>>"#,
            r#""a""#,
            r#""b""#,
            r#"<<"fcn", [a |-> TRUE, b |-> TRUE]>>"#,
            r#"<<"range", {1, 2}>>"#,
            r#"<<"choose", "a">>"#,
            r#"<<"fold", <<1, 2>>>>"#,
        ],
        totals: None,
        trace: None,
    });
}
