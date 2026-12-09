//! Record-set membership and finiteness follow TLC's field-interning order (`UniqueString` token
//! rank), not alphabetical order (TLC 2026.11.28). Comparing `[b |-> "x", a |-> 1] \notin
//! [a : {2}, b : {1}]` raises exit 76 when `b` is interned before `a` and passes when an earlier
//! definition interns `a` first; `IsFiniteSet([b : 1, a : {}])` likewise raises exit 76 when `b`
//! is interned first and passes when `a` is interned first

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted};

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
