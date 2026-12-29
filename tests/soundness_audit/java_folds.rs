//! The CommunityModules operators that take an operator and that TLC overrides in Java
//! (TLC 2026.11.28): FoldSet, FoldFunction, FoldFunctionOnSet, FoldSeq, FoldLeft, FoldRight,
//! FoldLeftDomain, FoldRightDomain, FoldBag, Quantify, SelectInSeq and its kin and
//! RemoveFirstMatch. Each method evaluates its arguments, then calls the operator on each
//! element with values, in its own order, and stops where it stops; TLC does so through an
//! INSTANCE too. `MapThenFoldSet` has no method, so TLC evaluates its definition, whose
//! operator arguments are passed by name. Tier 0 once ran MapThenFoldSet natively, choosing
//! every element first and mapping them in reverse, and evaluated the overridden folds
//! through their definitions, so a register write ran out of TLC's order and a check passed
//! that TLC fails. The generator once staged FoldBag and Quantify through their definitions:
//! FoldBag counted its base once per key and ran out of memory on a runtime bag, and
//! Quantify bounded the filter it counts by `-maxSetSize` where TLC lists an interval whole

use serde_json::json;

use crate::evaluation_order::{
    Answer, Decline, assert_declined, assert_verdict_declined, forces_compiled,
};
use crate::startup_checks::JAVA;
use crate::support::{
    Expect, Tlc, Verdict, assert_every_run, assert_tlc, assert_tlc_adapter, assert_verdict,
};

/// A spec over `b`, which `init` sets and `next` changes, with `body` after it
fn bag_spec(init: &str, next: &str, body: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, Bags, BagsExt, FiniteSets, FiniteSetsExt, TLC\nVARIABLE b\nInit == {init}\nNext == {next}\n{body}\n====\n"
    )
}

const BAG_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// TLC's FoldBag folds each copy of each key onto the accumulator, `op(acc, key)`, from
/// `base`, where the definition folds each key's images once and counts `base` once per
/// key (34 for the first bag here). Every verdict was confirmed with TLC 2026.11.28 and the
/// CommunityModules jar on its classpath
#[test]
fn fold_bag_folds_each_copy_as_the_java_method_does() {
    let cases: [(&str, &str, &str, Verdict); 4] = [
        // TLC: no error, 1 distinct and 2 generated states, on constants and on a state's bag
        (
            "fold_bag_values",
            "b = (1 :> 2) @@ (2 :> 1)",
            "ASSUME FoldBag(LAMBDA x, y : x + y, 10, (1 :> 2) @@ (2 :> 1)) = 14\n\
             ASSUME SumBag((3 :> 2) @@ (1 :> 1)) = 7 /\\ ProductBag((3 :> 2) @@ (2 :> 1)) = 18\n\
             ASSUME FoldBag(LAMBDA a, x : Append(a, x), <<>>, (7 :> 3)) = <<7, 7, 7>>\n\
             ASSUME FoldBag(LAMBDA x, y : x \\/ y, FALSE, (TRUE :> 2) @@ (FALSE :> 1))\n\
             ASSUME FoldBag(LAMBDA x, y : x * y, 1, (2 :> 30)) = 1073741824\n\
             ASSUME FoldBag(LAMBDA x, y : x + y, 7, <<>>) = 7\n\
             Inv == FoldBag(LAMBDA x, y : x + y, 10, b) = 14",
            Verdict::Ok(1, 2),
        ),
        // TLC: Inv violated by the initial state <<1, 2>>, whose sum is 5
        (
            "fold_bag_runtime_counts",
            "b \\in [1..2 -> 1..2]",
            "Inv == SumBag(b) # 5",
            Verdict::Violated(12, "Inv"),
        ),
        // TLC: exit 75, a multiplicity of 0 is no element of Nat where the method reaches it
        (
            "fold_bag_runtime_zero_count",
            "b \\in {(1 :> 1), (1 :> 0)}",
            "Inv == FoldBag(LAMBDA x, y : x + y, 10, b) > 0",
            Verdict::Error(75),
        ),
        // TLC: exit 10, the ASSUME fails on the same error
        (
            "fold_bag_constant_zero_count",
            "b = 0",
            "ASSUME FoldBag(LAMBDA x, y : x + y, 10, (1 :> 0)) = 10\nInv == TRUE",
            Verdict::Error(10),
        ),
    ];
    for (what, init, body, want) in cases {
        let tla = bag_spec(init, "UNCHANGED b", body);
        assert_verdict(what, &tla, BAG_CFG, &[], want);
    }
}

/// TLC walks a bag's keys in the order it built the bag, `(2 :> 1) @@ (1 :> 2)` visiting 2
/// first, and orders strings by when it met them, so FoldBag with an operator whose result
/// depends on that order is refused on every backend. TLC passes the first (`<<2, 1, 1>>`)
/// and finds the second false here, though the CommunityModules' own test, which meets the
/// strings in another order, passes it
#[test]
fn fold_bag_refuses_an_order_it_does_not_keep() {
    for (what, assume) in [
        (
            "fold_bag_built_order",
            "ASSUME FoldBag(LAMBDA a, x : Append(a, x), <<>>, (2 :> 1) @@ (1 :> 2)) = <<2, 1, 1>>",
        ),
        (
            "fold_bag_string_order",
            "ASSUME FoldBag(LAMBDA x, y : Append(x, y), <<>>, SetToBag({\"a\", \"b\"}) (+) SetToBag({\"a\"})) = <<\"a\", \"a\", \"b\">>",
        ),
    ] {
        let tla = bag_spec("b = 0", "UNCHANGED b", &format!("{assume}\nInv == TRUE"));
        assert_verdict(what, &tla, BAG_CFG, &[], Verdict::Refused);
    }
}

/// TLC's Quantify lists its set with `toSetEnum`, which `-maxSetSize` bounds only where the
/// list grows: an interval lists whole, a product past the bound fails inside the method.
/// The definition counts a filter of the set, which the bound stopped at 2,000,000 members.
/// TLC: the first passes (1 distinct, 2 generated), the second fails its ASSUME (exit 10),
/// the third violates Inv once the set holds 3 and 4
#[test]
fn quantify_lists_its_set_as_the_java_method_does() {
    let cases: [(&str, &str, &str, &str, Verdict); 2] = [
        (
            "quantify_interval",
            "b = 0",
            "UNCHANGED b",
            "ASSUME LET S == 1..2000000 IN Quantify(S, LAMBDA s : TRUE) = Cardinality(S)\nInv == TRUE",
            Verdict::Ok(1, 2),
        ),
        (
            "quantify_product",
            "b = 0",
            "UNCHANGED b",
            "ASSUME Quantify({1, 2} \\X (1..600000), LAMBDA s : TRUE) > 0\nInv == TRUE",
            Verdict::Error(10),
        ),
    ];
    for (what, init, next, body, want) in cases {
        assert_verdict(what, &bag_spec(init, next, body), BAG_CFG, &[], want);
    }
    // over a set the search builds, the compiled tier has no proven order for its members
    assert_verdict_declined(
        "quantify_runtime_set",
        &bag_spec(
            "b = {}",
            "\\E x \\in 1..4 : b' = b \\cup {x}",
            "Inv == Quantify(b, LAMBDA e : e > 2) <= 1",
        ),
        BAG_CFG,
        Decline::Generation(JAVA),
        Answer::violated(
            "Inv",
            (11, 17, 3),
            &["{}", "{3}", "{3, 4}"].map(|b| json!({"b": b})),
        ),
    );
}

#[test]
fn map_then_fold_set_maps_each_element_as_its_definition_does() {
    // Map(1) then Map(2) leaves register 0 at 2, so Inv fails before storage matters
    let init = [json!({ "x": 0 })];
    assert_every_run(
        "MapOrder",
        &[],
        &Expect::everywhere(Tlc::Violated("Inv", &init)),
    );
    assert_tlc_adapter(
        "MapOrder",
        12,
        &["Error: Invariant Inv is violated by the initial state:"],
    );
    // an argument the operator ignores is never evaluated, base is evaluated once, where
    // the recursion ends, and each choose before the f it feeds; the generator refuses
    // these register writes
    assert_every_run(
        "MapLazy",
        &[],
        &Expect {
            tier0: Tlc::Passed((1, 2, 1)),
            compiled: Tlc::Refused,
            compact: Tlc::Refused,
        },
    );
    assert_tlc_adapter(
        "MapLazy",
        0,
        &["Model checking completed. No error has been found."],
    );
}

#[test]
fn a_java_fold_runs_its_operator_in_the_methods_order() {
    // FoldSet over {1, 2, 3} with a non-commuting operator is <<3, 2, 1>>, where the
    // definition through MapThenFoldSet gives <<1, 2, 3>>
    assert_every_run(
        "JavaFoldOrder",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
    assert_tlc_adapter(
        "JavaFoldOrder",
        0,
        &["Model checking completed. No error has been found."],
    );
    // the method calls an operator that ignores the accumulator at every element
    assert_every_run(
        "JavaFoldEffects",
        &[],
        &Expect {
            tier0: Tlc::Passed((1, 2, 1)),
            compiled: Tlc::Refused,
            compact: Tlc::Refused,
        },
    );
    // an error the operator raises inside the method is TLC's evaluation error, after
    // which TLC replays the step to x = 1
    let trace = [json!({ "x": 0 }), json!({ "x": 1 })];
    assert_every_run(
        "JavaFoldError",
        &[],
        &Expect {
            tier0: Tlc::InvReplay(76, &trace, (2, 0)),
            compiled: Tlc::InvEvaluation(&trace),
            compact: Tlc::InvEvaluation(&trace),
        },
    );
}

#[test]
fn a_java_select_stops_at_the_first_match() {
    let dir = tempfile::tempdir().unwrap();
    for (module, expr) in [
        ("SequencesExt", "SortSeq(<<>>, Bin)"),
        ("SequencesExt", "SelectSeq(<<1>>, Op)"),
        ("SequencesExt", "SelectInSeq(<<>>, Op)"),
        ("SequencesExt", "SelectLastInSeq(<<>>, Op)"),
        ("SequencesExt", "SelectInSubSeq(<<>>, 1, 0, Op)"),
        ("SequencesExt", "SelectLastInSubSeq(<<>>, 1, 0, Op)"),
        ("SequencesExt", "FoldLeft(Bin, 0, <<>>)"),
        ("SequencesExt", "FoldRight(Bin, <<>>, 0)"),
        ("SequencesExt", "FoldLeftDomain(Bin, 0, <<>>)"),
        ("SequencesExt", "FoldRightDomain(Bin, <<>>, 0)"),
        ("SequencesExt", "FoldSeq(Bin, 0, <<>>)"),
        ("Functions", "FoldFunction(Bin, 0, <<>>)"),
        ("Functions", "FoldFunctionOnSet(Bin, 0, <<>>, {})"),
        ("FiniteSetsExt", "FoldSet(Bin, 0, {})"),
        ("FiniteSetsExt", "Quantify({}, Op)"),
        ("BagsExt", "FoldBag(Bin, 0, <<>>)"),
        ("Bags", "BagOfAll(Op, <<>>)"),
        (
            "GraphViz",
            "DotDiGraph([node |-> {}, edge |-> {}], Good, Op)",
        ),
        ("VectorClocks", "CausalOrder(<<>>, Good, Good, Op)"),
        ("GraphViz", "DotDiGraph([node |-> {}, edge |-> {}], Op, Op)"),
        ("VectorClocks", "CausalOrder(<<>>, Op, Op, Op)"),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC, {module}\nVARIABLE x\nOp(a) == 1\nBin(a,b) == 1\nGood(a) == a\nInit == x = {expr}\nNext == UNCHANGED x\n====\n"
        );
        let (spec, cfg) =
            crate::support::write_spec(dir.path(), "M", &tla, "INIT Init\nNEXT Next\n");
        for backend in ["interp"].into_iter().chain(
            crate::support::BACKENDS
                .into_iter()
                .filter(|_| module == "GraphViz"),
        ) {
            let (code, v) = crate::support::check(&spec, &cfg, backend, &[]);
            if backend == "interp" {
                assert_eq!(code, Some(75), "{expr}: {v}");
                assert_eq!(v["stopped_bfs"]["generated"], 0, "{expr}: {v}");
                assert_eq!(v["stopped_bfs"]["distinct"], 0, "{expr}: {v}");
                assert!(v["trace"].is_null(), "{expr}: {v}");
            }
            let want = if backend != "interp" && code == Some(1) {
                Tlc::Refused
            } else {
                Tlc::InitEvaluation
            };
            crate::support::assert_report(module, code, v, &want);
        }
    }
    for (method, body, want) in [
        ("RemoveFirstMatch", "1", Tlc::InitEvaluation),
        ("RemoveFirstMatch", r#""bad""#, Tlc::InitEvaluation),
        ("RemoveFirstMatch", "TRUE", Tlc::Passed((1, 2, 1))),
        ("RemoveFirstMatch", "a + 1", Tlc::Passed((1, 2, 1))),
        ("SelectSeq", "1", Tlc::Passed((1, 2, 1))),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC, SequencesExt\nVARIABLE x\nOp(a) == {body}\nInit == x = {method}(<<>>, Op)\nNext == UNCHANGED x\n====\n"
        );
        let (spec, cfg) =
            crate::support::write_spec(dir.path(), "M", &tla, "INIT Init\nNEXT Next\n");
        let (code, v) = crate::support::check(&spec, &cfg, "interp", &[]);
        if code == Some(75) {
            assert_eq!(v["stopped_bfs"]["generated"], 0);
            assert_eq!(v["stopped_bfs"]["distinct"], 0);
            assert!(v["trace"].is_null());
        }
        crate::support::assert_report(method, code, v, &want);
        if matches!(want, Tlc::Passed(_)) {
            for backend in crate::support::BACKENDS {
                let (code, v) = crate::support::check(&spec, &cfg, backend, &[]);
                if method == "RemoveFirstMatch" && forces_compiled(backend) {
                    assert_declined(method, code, &v, Decline::Generation(JAVA));
                } else {
                    crate::support::assert_report(method, code, v, &want);
                }
            }
        }
    }
    // a later element the test cannot evaluate is never tested. The generator evaluates
    // these operators and an INSTANCE's folds through their definitions as written, so only
    // the runs tier 0 answers are TLC's here
    for module in ["JavaSelectStops", "JavaFoldInstance"] {
        for backend in ["interp", "auto"] {
            assert_tlc(module, backend, &Tlc::Passed((1, 2, 1)));
        }
        assert_tlc_adapter(
            module,
            0,
            &["Model checking completed. No error has been found."],
        );
    }
}

/// A changing sequence length must not require a constant Java argument
#[test]
fn fold_left_reads_the_state_sequence() {
    let dir = tempfile::tempdir().unwrap();
    let trace = [
        json!({"q":[]}),
        json!({"q":[0]}),
        json!({"q":[0,1]}),
        json!({"q":[0,1,2]}),
    ];
    crate::support::check_all_modes(
        dir.path(),
        "Fold",
        r"---- MODULE Fold ----
EXTENDS Naturals, Sequences, SequencesExt
VARIABLE q
Init == q = <<>>
Next == /\ Len(q) < 3
        /\ q' = Append(q, Len(q))
Inv == FoldLeft(LAMBDA a, b : a + b, 0, q) < 3
====
",
        BAG_CFG,
        |at, code, v| {
            crate::support::assert_report(at, code, v.clone(), &Tlc::Violated("Inv", &trace));
            let counts = [&v["compiled_bfs"], &v["stopped_bfs"], &v["stats"]]
                .into_iter()
                .find(|s| s.is_object())
                .unwrap();
            for field in ["generated", "distinct", "depth"] {
                assert_eq!(counts[field], 4, "{at}: {v}");
            }
        },
    );
}

/// The Java methods call toTuple even when the operator only reads indices
#[test]
fn sequence_folds_reject_non_prefix_domains() {
    let dir = tempfile::tempdir().unwrap();
    for (op, args) in [
        ("FoldLeft", "0, F"),
        ("FoldRight", "F, 0"),
        ("FoldLeftDomain", "0, F"),
        ("FoldRightDomain", "F, 0"),
    ] {
        let spec = format!(
            r"---- MODULE M ----
EXTENDS Naturals, Sequences, SequencesExt
VARIABLE x
Init == x = 3
Next == UNCHANGED x
F == [i \in {{2, x}} |-> i]
Inv == {op}(LAMBDA a, b : a + b, {args}) = 5
====
"
        );
        crate::support::check_all_modes(dir.path(), "M", &spec, BAG_CFG, |at, code, v| {
            assert_eq!(code, Some(75), "{op} {at}: {v}");
            let counts = [&v["compiled_bfs"], &v["stopped_bfs"], &v["stats"]]
                .into_iter()
                .find(|s| s.is_object())
                .unwrap();
            assert_eq!(counts["generated"], 1, "{op} {at}: {v}");
            assert_eq!(counts["distinct"], 1, "{op} {at}: {v}");
        });
    }
}
