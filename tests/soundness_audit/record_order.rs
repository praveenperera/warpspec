//! Record-set membership and finiteness follow TLC's field-interning order (`UniqueString` token
//! rank), not alphabetical order (TLC 2026.11.28). Comparing `[b |-> "x", a |-> 1] \notin
//! [a : {2}, b : {1}]` raises exit 76 when `b` is interned before `a` and passes when an earlier
//! definition interns `a` first; `IsFiniteSet([b : 1, a : {}])` likewise raises exit 76 when `b`
//! is interned first and passes when `a` is interned first; `x \subseteq [a : {1}, b : {"bad"}]`
//! tests `b` first the same way
//!
//! TLC holds a record or function as it was built until something normalizes it, and every
//! printer shows the order it holds now. The checker once kept states whose records a VIEW,
//! a lazy set or the parallel wire left unnormalized, so they printed in their written order
//! where TLC's showed its order of the names, and a state memo served a set built from a
//! record TLC had since normalized. Each spec interns `a` before `b` (and `c` before `d`, `p`
//! before `q`), so a record written `[b |-> .., a |-> ..]` is out of TLC's order

use std::path::Path;

use serde_json::json;

use crate::evaluation_order::{self as audit, Decline as Stop};
use crate::gen_error_class::{Answer, Decline, EVERY_BACKEND, forced};
use crate::support::{
    BACKENDS, Ends, Expect, Tlc, assert_every_run, assert_promoted, between, check, ends_as, tlc,
    write_spec,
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

#[test]
fn a_record_subset_tests_fields_in_tlcs_field_order() {
    // `x \subseteq [a : {1}, b : {"bad"}]` tests the field b first, as TLC interned "b" before
    // "a", and raises exit 76 comparing 1 with "bad"; written order would test a first and
    // find the invariant false (exit 12)
    let trace = [
        json!({"x": [{"a": 2, "b": 0}]}),
        json!({"x": [{"a": 2, "b": 1}]}),
    ];
    let want = Tlc::InvEvaluation(&trace);
    assert_every_run("RecSubsetOrderErr", &[], &Expect::everywhere(want));
    assert_promoted("RecSubsetOrderErr", &want);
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

/// What a compiled backend asked for by name does with a case
#[derive(Clone, Copy)]
enum Compiled {
    /// The JIT gives TLC's answer
    Answers,
    /// It gives TLC's answer or stops, unsupported, with no totals
    MayDecline,
    /// It declines for this reason, and the default check and the interpreter report this depth
    Declines(Decline, u32),
}

/// Runs `case` on every CPU backend and asserts TLC's exit code, prints, totals and trace.
/// The cold default check answers as tier 0 does, which must be TLC's answer
fn follows_tlc(case: &Case<'_>) {
    follows_tlc_compiled(case, Compiled::MayDecline);
}

/// Runs `case` as [`follows_tlc`] does, where a compiled backend does as `compiled` says
fn follows_tlc_compiled(case: &Case<'_>, compiled: Compiled) {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let tla = format!("---- MODULE {} ----\n{}\n====\n", case.name, case.tla);
    write_spec(d, case.name, &tla, case.cfg);
    for b in EVERY_BACKEND {
        let mut args = case.args.to_vec();
        args.push(case.name);
        let (code, text) = tlc(d, b, &args);
        let at = format!("{} on {b}", case.name);
        if let Compiled::Declines(why, depth) = compiled {
            if forced(b) {
                why.assert_tlc(&at, code, &text);
                continue;
            }
            let depth = format!("The depth of the complete state graph search is {depth}.");
            assert!(text.lines().any(|l| l == depth), "{at}: {text}");
            assert!(!text.contains("State 1:"), "{at}: {text}");
        }
        let may_stop = match compiled {
            Compiled::Answers => b == "rustc",
            Compiled::MayDecline | Compiled::Declines(..) => forced(b),
        };
        if may_stop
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

/// `\subseteq` walks a record product on its left in the order TLC lists it and stops at the
/// first member outside, so that order decides whether a member outside or a member whose
/// test raises comes first. TLC 2026.11.28 walks `b |-> 1` first: where those members are
/// outside it passes (1 distinct, 2 generated), and where they raise it stops with exit 75.
/// Every backend gives the same answer, never the other order's, or stops before searching:
/// the reference interpreter refuses a filter whose predicate fails on a member
#[test]
fn a_record_product_subset_walks_tlcs_listing() {
    let dir = tempfile::tempdir().expect("temp dir");
    let product = "[b : {1, 2}, a : {10, 20}]";
    for (name, first, tlc) in [
        ("SubsetWalkOutside", 1, Ends::Passes(1, 2, 1)),
        ("SubsetWalkRaises", 2, Ends::Raises(1, 1, 1)),
    ] {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
                 Next == UNCHANGED x\nInv == ~({product} \\subseteq {{r \\in {product} : \
                 IF r.b = {first} THEN r.a = 99 ELSE r.a = \"x\"}})\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for backend in BACKENDS {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} on {backend}");
            let want = match code {
                Some(1) => Ends::Stops,
                _ => tlc,
            };
            ends_as(&at, code, &v, want);
        }
    }
}

/// A VIEW once kept the state unsettled, so a set literal's record printed as written
#[test]
fn a_view_keeps_a_record_in_a_set_literal_normalized() {
    follows_tlc_compiled(
        &Case {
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
        },
        Compiled::Declines(Decline::EffectInCheck, 1),
    );
}

/// A record inside a lazily held union, under a VIEW and without one
#[test]
fn a_kept_lazy_set_holds_its_record_normalized() {
    for (name, compiled, cfg, prints) in [
        (
            "ViewLazyRec1",
            Compiled::Declines(Decline::EffectInCheck, 1),
            "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\n",
            &[
                r#"<<"view", "{[a |-> 2, b |-> 1]}">>"#,
                r#"<<"inv", "{[a |-> 2, b |-> 1]}">>"#,
                r#"<<"view", "{[a |-> 2, b |-> 1]}">>"#,
            ][..],
        ),
        (
            "NoViewLazyRec1",
            Compiled::Answers,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            &[r#"<<"inv", "{[a |-> 2, b |-> 1]}">>"#][..],
        ),
    ] {
        follows_tlc_compiled(
            &Case {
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
                totals: Some(
                    "2 states generated, 1 distinct states found, 0 states left on queue.",
                ),
                trace: None,
            },
            compiled,
        );
    }
}

/// A function over a lazy domain whose images are records, under a VIEW
#[test]
fn a_view_keeps_a_lazy_functions_records_normalized() {
    follows_tlc_compiled(
        &Case {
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
        },
        Compiled::Declines(Decline::EffectInCheck, 1),
    );
}

/// Without a VIEW, a written record and a set literal's record in the kept state
#[test]
fn a_kept_state_holds_its_records_normalized() {
    follows_tlc_compiled(
        &Case {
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
        },
        Compiled::Answers,
    );
}

/// States that cross the parallel workers' wire keep their records normalized
#[test]
fn records_crossing_the_parallel_wire_stay_normalized() {
    let case = Case {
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
    };
    follows_tlc_compiled(&case, Compiled::Answers);
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = format!("---- MODULE {} ----\n{}\n====\n", case.name, case.tla);
    let (spec, cfg) = write_spec(dir.path(), case.name, &tla, case.cfg);
    for b in EVERY_BACKEND {
        let (code, v) = check(&spec, &cfg, b, &["--threads".into(), "4".into()]);
        if b != "rustc" || code != Some(1) {
            Answer::new(0, (256, 320, 4)).assert(b, code, &v);
        }
    }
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
             State 2: <Next line 5, col 9 to line 5, col 23 of module RecSetAliasOrd>\n\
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
             State 2: <Next line 5, col 9 to line 5, col 23 of module RecSetAliasNestedOrd>\n\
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
    follows_tlc_compiled(
        &Case {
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
        },
        Compiled::Declines(Decline::HeldRecord, 2),
    );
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
        follows_tlc_compiled(
            &Case {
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
            },
            Compiled::Declines(Decline::HeldRecord, 2),
        );
    }
}

/// A memoized result that a comparison later normalizes in place: TLC's next read shows the
/// same set object, so both prints show the order the comparison left
#[test]
fn a_state_memo_result_keeps_the_order_a_comparison_left() {
    follows_tlc_compiled(
        &Case {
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
        },
        Compiled::Declines(Decline::HeldRecord, 2),
    );
}

/// Reading a written record's domain, range and fields iterates TLC's order of the names,
/// whatever order the record prints in
#[test]
fn iterating_a_written_record_follows_the_names_order() {
    // TLC faafd17 prints six more lines before the last assumption fails (exit 10).
    // WarpSpec stops before the function entries can print out of order:
    // "a"
    // "b"
    // <<"fcn", [a |-> TRUE, b |-> TRUE]>>
    // <<"range", {1, 2}>>
    // <<"choose", "a">>
    // <<"fold", <<1, 2>>>>
    let case = Case {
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
        exit: 1,
        prints: &[
            r#"<<"seq", <<"a", "b">>>>"#,
            r#"<<"dom", {"a", "b"}>>"#,
            r#""a""#,
            r#"<<"quant", TRUE>>"#,
            r#""a""#,
            r#""b""#,
            r#"<<"map", {TRUE}>>"#,
        ],
        totals: None,
        trace: None,
    };
    let why = "PrintT in the entries of a function built in full, which TLC evaluates only at the entries it applies";
    let dir = tempfile::tempdir().unwrap();
    let tla = format!("---- MODULE {} ----\n{}\n====\n", case.name, case.tla);
    let (spec, cfg) = write_spec(dir.path(), case.name, &tla, case.cfg);
    for backend in EVERY_BACKEND {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        audit::assert_declined_after(backend, code, &v, Stop::Generation(why), case.prints);
    }
    follows_tlc(&case);
}

const PARTS: Stop =
    Stop::Identity("a comparison with a set TLC may compare by parts of several kinds");
const LAZY: Stop =
    Stop::Identity("membership in a set whose lazy TLC form the syntax does not tell");

fn check_product(name: &str, tla: &Path, cfg: &Path, decline: Option<Stop>, answer: audit::Answer) {
    for backend in EVERY_BACKEND {
        let (code, v) = check(tla, cfg, backend, &[]);
        let at = format!("{name} on {backend}");
        if let Some(why) = decline.filter(|_| forced(backend)) {
            audit::assert_declined(&at, code, &v, why);
        } else {
            audit::assert_answer(&at, code, &v, &answer);
        }
    }
}

/// `SetOfRcdsValue` tests a record against a product by walking both name lists in TLC's
/// intern order in lockstep: a different field count is false at once, a name mismatch is
/// false only once every field before it passed, and a matching field is tested where the
/// walk meets it. A lazy union tests the operand TLC computed at once first, the rest in written
/// order, and stops at the first that holds, and two products compare their field sets in the
/// same lockstep. Each spec interns `b` before
/// `c` before `a`, so the products' walks meet `b` first. The default check gives TLC
/// 2026.11.28's answer; the compiled backends give it too or refuse before searching
#[test]
fn a_record_product_walks_its_fields_in_lockstep_with_the_candidate() {
    let dir = tempfile::tempdir().expect("temp dir");
    let product = r#"[a : {1}, b : {"bad"}]"#;
    let raised = Ends::Raises(1, 1, 1);
    let cases = [
        // b matches first and 1 is compared with "bad"
        (
            "RcdLockRaises",
            "{[b |-> 1, c |-> 2]}",
            format!(r"s \subseteq {product}"),
            raised,
            None,
        ),
        (
            "RcdLockAlias",
            "{[b |-> 1, c |-> 2]}",
            r#"LET R == [a : {}, b : {"bad"}] IN s \subseteq R"#.to_string(),
            raised,
            None,
        ),
        // one field against two: false before any field is tested
        (
            "RcdLockLengths",
            "{[b |-> 1]}",
            format!(r"s \subseteq {product}"),
            Ends::Violates,
            None,
        ),
        // c is interned first here, so the walk meets c against b and stops false
        (
            "RcdLockMismatch",
            "{[c |-> 2, b |-> 1]}",
            format!(r"s \subseteq {product}"),
            Ends::Violates,
            None,
        ),
        (
            "RcdLockUnionHolds",
            "{[b |-> 1, c |-> 2]}",
            format!(r"s \subseteq ([b : {{1}}, c : {{2}}] \cup {product})"),
            Ends::Passes(1, 2, 1),
            None,
        ),
        (
            "RcdLockUnionRaises",
            "{[b |-> 1, c |-> 2]}",
            format!(r"s \subseteq ({product} \cup [b : {{1}}, c : {{2}}])"),
            raised,
            None,
        ),
        // TLC keeps a lazy union with its enumerated operand first, so the literal holds the
        // candidate before the product compares 2 with "bad", whichever side it is written on
        (
            "RcdLockUnionSwapped",
            "{[a |-> 1, b |-> 2]}",
            format!(r"s \subseteq ({product} \cup {{[a |-> 1, b |-> 2]}})"),
            Ends::Passes(1, 2, 1),
            None,
        ),
        (
            "RcdLockUnionWritten",
            "{[a |-> 1, b |-> 2]}",
            format!(r"s \subseteq ({{[a |-> 1, b |-> 2]}} \cup {product})"),
            Ends::Passes(1, 2, 1),
            None,
        ),
        (
            "RcdLockIn",
            "{[b |-> 1, c |-> 2]}",
            format!(r"\A r \in s : r \in {product}"),
            raised,
            None,
        ),
        (
            "RcdLockNotIn",
            "{[b |-> 1, c |-> 2]}",
            format!(r"\A r \in s : r \notin {product}"),
            raised,
            None,
        ),
        (
            "RcdLockProducts",
            "{[b |-> 1, c |-> 2]}",
            format!(r"[b : {{1}}, c : {{2}}] = {product}"),
            raised,
            Some(PARTS),
        ),
        // a record compares its whole domain first
        (
            "RcdLockRecords",
            "{[b |-> 1, c |-> 2]}",
            r#"\A r \in s : r = [a |-> 1, b |-> "bad"]"#.to_string(),
            Ends::Violates,
            None,
        ),
    ];
    for (name, init, inv, tlc, decline) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE s\n\
                 Init == s = {init}\nNext == UNCHANGED s\nInv == {inv}\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for backend in EVERY_BACKEND {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} on {backend}");
            if let Some(why) = decline.filter(|_| forced(backend)) {
                audit::assert_declined(&at, code, &v, why);
            } else if matches!(tlc, Ends::Raises(..)) {
                audit::assert_answer(
                    &at,
                    code,
                    &v,
                    &audit::Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"s":init})]),
                );
            } else {
                ends_as(&at, code, &v, tlc);
            }
        }
    }
}

/// A record product a state holds, or a definition, a record field or a lazy union holds,
/// tests a candidate's fields in TLC's intern order whichever way the analysis reached it:
/// through a field of a written record, a variable's product compared with another product,
/// a product `Init` chose that a conjunct tests before the state is fingerprinted, and a lazy
/// union a successor holds that the invariant walks once fingerprinting normalized it. Each
/// spec interns `b` before `a` or `a` before `b` as written. The default check gives TLC
/// 2026.11.28's answer, including the value it shows for each held product
#[test]
fn a_held_record_product_walks_its_fields_in_tlcs_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let inv = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let lazy = "A == {[a |-> 2, b |-> 0]}\nB == [a : {1}, b : {0}]\n";
    for (name, vars, defs, cfg, tlc, decline) in [
        (
            "HeldRcdVar",
            "s",
            "Init == s = [b : {\"bad\"}, a : {1}]\nNext == UNCHANGED s\n\
             Inv == [b |-> 0, c |-> 2] \\notin s"
                .to_string(),
            inv,
            audit::Answer::invariant_error(
                75,
                "Inv",
                (1, 1, 1),
                &[json!({"s":"{[b |-> \"bad\", a |-> 1]}"})],
            ),
            None,
        ),
        // an empty field set still compares the candidate's first field
        (
            "HeldRcdEmpty",
            "s",
            "Init == s = [b : {\"bad\"}, a : {}]\nNext == UNCHANGED s\n\
             Inv == [b |-> 0, c |-> 2] \\notin s"
                .to_string(),
            inv,
            audit::Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"s":"{}"})]),
            None,
        ),
        (
            "HeldRcdField",
            "r",
            "Init == r = [f |-> [b : {\"bad\"}, a : {1}]]\nNext == UNCHANGED r\n\
             Inv == [b |-> 0, c |-> 2] \\notin r.f"
                .to_string(),
            inv,
            audit::Answer::invariant_error(
                75,
                "Inv",
                (1, 1, 1),
                &[json!({"r":"[f |-> {[b |-> \"bad\", a |-> 1]}]"})],
            ),
            Some(LAZY),
        ),
        (
            "HeldRcdProducts",
            "s, t",
            "Init == s = [b : {\"bad\"}, a : {1}] /\\ t = [b : {0}, c : {1}]\n\
             Next == UNCHANGED <<s, t>>\nInv == s # t"
                .to_string(),
            inv,
            audit::Answer::invariant_error(
                75,
                "Inv",
                (1, 1, 1),
                &[json!({"s":"{[b |-> \"bad\", a |-> 1]}","t":"{[b |-> 0, c |-> 1]}"})],
            ),
            Some(PARTS),
        ),
        (
            "HeldRcdDefField",
            "s",
            "R == [f |-> [b : {\"bad\"}, a : {1}]]\nInit == s = 0\nNext == UNCHANGED s\n\
             Inv == [b |-> 0, c |-> 2] \\notin R.f"
                .to_string(),
            inv,
            audit::Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"s":"0"})]),
            Some(Stop::Identity(
                "membership in a set whose lazy TLC form the syntax does not tell",
            )),
        ),
        // Init tests the product it chose before TLC fingerprints the state
        (
            "HeldRcdInit",
            "s",
            "Init == s \\in {[b : {\"bad\"}, a : {1}]} /\\ [b |-> 0, c |-> 2] \\notin s\n\
             Next == UNCHANGED s"
                .to_string(),
            "INIT Init\nNEXT Next\n",
            audit::Answer::error(75, "init_evaluation", (0, 0, 0), &[]),
            Some(LAZY),
        ),
        // fingerprinting normalized the union, so [a |-> 1, b |-> 0] is tested first and
        // compares 0 with "bad"
        (
            "HeldRcdUnion",
            "u",
            format!(
                "{lazy}Init == u = A \\cup B\nNext == UNCHANGED u\n\
                 Inv == ~(u \\subseteq [a : {{1}}, b : {{\"bad\"}}])"
            ),
            inv,
            audit::Answer::invariant_error(
                75,
                "Inv",
                (1, 1, 1),
                &[json!({"u":"{[a |-> 1, b |-> 0], [a |-> 2, b |-> 0]}"})],
            ),
            Some(Stop::MemberOrder),
        ),
        // the same once a successor holds the union
        (
            "HeldRcdSuccessor",
            "u, x",
            format!(
                "{lazy}Init == u = {{}} /\\ x = 0\nNext == x = 0 /\\ x' = 1 /\\ u' = A \\cup B\n\
                 Inv == x = 0 \\/ ~(u \\subseteq [a : {{1}}, b : {{\"bad\"}}])"
            ),
            inv,
            audit::Answer::invariant_error(
                76,
                "Inv",
                (2, 2, 2),
                &[
                    json!({"u":"{}","x":"0"}),
                    json!({"u":"{[a |-> 1, b |-> 0], [a |-> 2, b |-> 0]}","x":"1"}),
                ],
            ),
            Some(Stop::SetOrder),
        ),
    ] {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!("---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES {vars}\n{defs}\n====\n"),
            cfg,
        );
        check_product(name, &tla, &cfg, decline, tlc);
    }
}

/// Comparing two values that hold record products compares the products themselves, field
/// by field in TLC's intern order, wherever they sit: inside a function set, a set, a record,
/// a tuple, a function, a membership or subset test, `\`, `\cap`, an eager `\cup`, a set
/// literal's normalization, a function lookup, an EXCEPT, `@@`, a record product's field
/// set, or the domain of a function over a fingerprinted product. `b` is interned first, so
/// each compares `{"bad"}` with `{0}` and raises exit 76 in TLC 2026.11.28 (2 generated, 2
/// distinct)
#[test]
fn a_record_product_inside_a_compared_value_walks_its_fields() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (bad, ok) = (r#"[b : {"bad"}, a : {1}]"#, "[b : {0}, c : {1}]");
    let mixed = Stop::Runner("comparison of mixed value kinds depends on TLC's Java class order");
    let cases = [
        (
            "NestFcnSet",
            format!("[{bad} -> {{0}}] # [{ok} -> {{0}}]"),
            Some(mixed),
        ),
        ("NestSet", format!("{{{bad}}} # {{{ok}}}"), Some(mixed)),
        (
            "NestRecord",
            format!("[k |-> {bad}] # [k |-> {ok}]"),
            Some(mixed),
        ),
        ("NestTuple", format!("<<{bad}>> # <<{ok}>>"), Some(mixed)),
        (
            "NestFunction",
            format!(r"[i \in {{1}} |-> {bad}] # [i \in {{1}} |-> {ok}]"),
            Some(mixed),
        ),
        ("NestNotIn", format!(r"{ok} \notin {{{bad}}}"), Some(mixed)),
        (
            "NestSubset",
            format!(r"{{{ok}}} \subseteq {{{bad}}}"),
            Some(mixed),
        ),
        (
            "NestMinus",
            format!(r"{{{ok}}} \ {{{bad}}} = {{{ok}}}"),
            Some(mixed),
        ),
        (
            "NestCap",
            format!(r"{{{ok}}} \cap {{{bad}}} = {{}}"),
            Some(mixed),
        ),
        (
            "NestCup",
            format!(r"{{{bad}}} \cup {{{ok}}} = {{}}"),
            Some(mixed),
        ),
        (
            "NestLiteral",
            format!("Cardinality({{{bad}, {{{ok}}}}}) = 7"),
            Some(Stop::SetOrder),
        ),
        (
            "NestShape",
            format!(r"[k |-> {bad}] \in [k : {{{ok}}}]"),
            Some(mixed),
        ),
        (
            "NestApply",
            format!(r"[r \in {{{bad}}} |-> 0][{ok}] = 0"),
            Some(mixed),
        ),
        (
            "NestExcept",
            format!(r"[[r \in {{{bad}}} |-> 0] EXCEPT ![{ok}] = 1] = 0"),
            None,
        ),
        (
            "NestAtAt",
            format!("(({bad} :> 0) @@ ({ok} :> 1)) = 0"),
            None,
        ),
    ];
    for (name, inv, decline) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC, FiniteSets\nVARIABLE x\n\
                     Init == x = 0\nNext == x = 0 /\\ x' = 1\nInv == x = 0 \\/ ({inv})\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        check_product(
            name,
            &tla,
            &cfg,
            decline,
            audit::Answer::invariant_error(
                76,
                "Inv",
                (2, 2, 2),
                &[json!({"x":"0"}), json!({"x":"1"})],
            ),
        );
    }
    // DOMAIN of a function over a product the state holds is that product itself
    let (tla, cfg) = write_spec(
        dir.path(),
        "NestDomain",
        "---- MODULE NestDomain ----\nEXTENDS Naturals\nVARIABLES s, x\n\
         Init == s = [b : {\"bad\"}, a : {1}] /\\ x = 0\nNext == s' = s /\\ x' = 1\n\
         Inv == x = 0 \\/ ([b |-> 0, c |-> 1] \\notin DOMAIN [r \\in s |-> 0])\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let trace = ["0", "1"].map(|x| json!({"s":r#"{[b |-> "bad", a |-> 1]}"#,"x":x}));
    check_product(
        "NestDomain",
        &tla,
        &cfg,
        None,
        audit::Answer::invariant_error(76, "Inv", (2, 2, 2), &trace),
    );
}
