//! The cfg errors TLC stops with before the search (exit 151): a PROPERTY, CONSTRAINT or
//! ACTION_CONSTRAINT that is the constant FALSE (as a definition or a cfg value), whether or not
//! Init has a state, and a `<-` replacement by an operator of another arity, whether or not the
//! replaced name is used and for a constant too (TLC 2026.11.28)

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
        &Expect {
            tier0: Tlc::InitEvaluation,
            compiled: Tlc::Refused,
            compact: Tlc::Refused,
        },
    );
    assert_promoted("StateConstraintInt", &Tlc::InitEvaluation);
    let step = [json!({"x": 0}), json!({"x": 0})];
    let act_int = Tlc::Successor(75, "next_evaluation", &step);
    assert_every_run(
        "ActionConstraintInt",
        &[],
        &Expect {
            tier0: act_int,
            compiled: Tlc::Refused,
            compact: Tlc::Refused,
        },
    );
    assert_promoted("ActionConstraintInt", &act_int);
}
