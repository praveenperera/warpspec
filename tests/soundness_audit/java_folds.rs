//! The CommunityModules operators that take an operator and that TLC overrides in Java
//! (TLC 2026.11.28): FoldSet, FoldFunction, FoldFunctionOnSet, FoldSeq, FoldLeft, FoldRight,
//! FoldLeftDomain, FoldRightDomain, Quantify, SelectInSeq and its kin and RemoveFirstMatch.
//! Each method evaluates its arguments, then calls the operator on each element with values,
//! in its own order, and stops where it stops; TLC does so through an INSTANCE too.
//! `MapThenFoldSet` has no method, so TLC evaluates its definition, whose operator arguments
//! are passed by name. Tier 0 once ran MapThenFoldSet natively, choosing every element first
//! and mapping them in reverse, and evaluated the overridden folds through their
//! definitions, so a register write ran out of TLC's order and a check passed that TLC fails

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run, assert_tlc, assert_tlc_adapter};

#[test]
fn map_then_fold_set_maps_each_element_as_its_definition_does() {
    // Map(1) then Map(2) leaves register 0 at 2, so Inv fails on x = 0; --compact and
    // --spill check a register-writing model out of TLC's order, so they refuse it
    let init = [json!({ "x": 0 })];
    assert_every_run(
        "MapOrder",
        &[],
        &Expect {
            tier0: Tlc::Violated("Inv", &init),
            compiled: Tlc::Violated("Inv", &init),
            compact: Tlc::Stopped("runner"),
        },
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
