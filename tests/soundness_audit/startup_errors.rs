//! The cfg errors TLC stops with before the search (exit 151): a PROPERTY, CONSTRAINT or
//! ACTION_CONSTRAINT that is the constant FALSE (as a definition or a cfg value), whether or not
//! Init has a state, and a `<-` replacement by an operator of another arity, whether or not the
//! replaced name is used and for a constant too, scoped to a module or not (TLC 2026.11.28)

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted, assert_tlc};

#[test]
fn every_backend_stops_where_tlc_does_before_the_search() {
    let arity = |what: &str| {
        format!("The configuration file substitutes for {what} of different number of arguments.")
    };
    let false_prop = "The property of Prop is equal to FALSE".to_string();
    let cases = [
        ("PropFalse", false_prop.clone()),
        ("PropFalseEmpty", false_prop),
        ("ArityOverride", arity("F with G")),
        ("ArityUnused", arity("F with G")),
        ("ArityConst", arity("C with G")),
        // a module-scoped replacement is checked whether or not the spec reads it, the last
        // entry for the name winning, and one of a Java method's body too
        ("ScopedArity", arity("F with G")),
        ("ScopedJavaArity", arity("Len with G")),
    ];
    for (module, message) in &cases {
        for backend in ["auto", "interp", "jit"] {
            assert_tlc(module, backend, &Tlc::Config(message));
        }
    }
}

#[test]
fn constant_constraints_match_tlc_on_every_run() {
    let false_con = Tlc::Config("The constraint of C is equal to FALSE");
    let false_act = Tlc::Config("The action constraint of C is equal to FALSE");
    for (module, want) in [
        ("ConstraintFalse", false_con),
        ("ConstraintValFalse", false_con),
        ("ActionConstraintFalse", false_act),
        ("ActionConstraintValFalse", false_act),
        ("ConstraintValTrue", Tlc::Passed((1, 2, 1))),
    ] {
        assert_every_run(module, &[], &Expect::everywhere(want));
        assert_promoted(module, &want);
    }
    assert_every_run(
        "StateConstraintInt",
        &[],
        &Expect::everywhere(Tlc::InitEvaluation),
    );
    assert_promoted("StateConstraintInt", &Tlc::InitEvaluation);
    let step = [json!({"x": 0}), json!({"x": 0})];
    let act_int = Tlc::Successor(75, "next_evaluation", &step);
    assert_every_run("ActionConstraintInt", &[], &Expect::everywhere(act_int));
    assert_promoted("ActionConstraintInt", &act_int);
}

#[test]
fn the_spec_is_read_before_a_cfg_valued_or_undefined_property() {
    // TLC reads the SPECIFICATION's constant conjuncts before the PROPERTY's value, and
    // before it looks a PROPERTY up; the generator reads them first too, so every run stops
    // with TLC's cfg error
    let want = Tlc::Config("The spec is trivially false because FALSE is false.");
    for module in ["StartupCfgOrder", "StartupCfgUndefined"] {
        assert_every_run(module, &[], &Expect::everywhere(want));
        assert_promoted(module, &want);
    }
}

#[test]
fn a_constant_definition_prints_through_the_operators_it_calls() {
    // `First == Echo("first")` prints through `Echo(s) == PrintT(s)`: TLC evaluates the
    // constant definitions in order before the search, whether Init uses them or not
    let prints = json!(["\"first\"", "\"second\""]);
    for module in ["IndirectPrint", "IndirectPrintReached"] {
        for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
            let v = assert_tlc(module, backend, &Tlc::Passed((1, 2, 1)));
            assert_eq!(v["prints"], prints, "{module} under {backend}: {v}");
        }
    }
}
