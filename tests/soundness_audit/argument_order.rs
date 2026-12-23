//! The operands of an operator TLC evaluates eagerly: TLC evaluates every one, left to right,
//! before it checks their kinds, so a failed `Assert` in a later operand wins over an earlier
//! operand of the wrong kind (exit 14). Where the kinds are the only error, TLC's exit comes
//! from how the operator is written: `Integers`' Java methods take integers, so a cast fails
//! as a runtime error (exit 75), `<` raises an `EvalException` (exit 255), and applying a
//! non-function stops before its argument is evaluated (exit 75) (TLC 2026.11.28)

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted};

#[test]
fn every_eager_operand_is_evaluated_before_tlc_checks_its_kind() {
    let init = [json!({"x": 0})];
    // the compiled sequence operators evaluate the later Assert before the type check
    let assert = Tlc::Successor(14, "assert", &init);
    for spec in ["ArgOrderAppend", "ArgOrderSubSeq"] {
        assert_every_run(spec, &[], &Expect::everywhere(assert));
        assert_promoted(spec, &assert);
    }
    let tier0 = |want| Expect {
        tier0: want,
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
    };
    let raised = Tlc::Successor(75, "next_evaluation", &init);
    let module = Tlc::Successor(255, "next_evaluation", &init);
    for (spec, want) in [
        ("ArgOrderPlus", assert),
        ("ArgOrderMinus", assert),
        ("ArgOrderCastPlus", raised),
        ("EquivNotBool", raised),
    ] {
        assert_every_run(spec, &[], &Expect::everywhere(want));
        assert_promoted(spec, &want);
    }
    for (spec, want) in [
        ("ArgOrderEquiv", assert),
        ("ArgOrderCastLt", module),
        ("ArgOrderApp", raised),
    ] {
        assert_every_run(spec, &[], &tier0(want));
        assert_promoted(spec, &want);
    }
}
