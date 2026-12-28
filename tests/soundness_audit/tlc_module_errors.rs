//! The TLC module's own errors computing a successor (TLC 2026.11.28). `TLCGet` of a register
//! no `TLCSet` set, of a negative one, or of an argument that is no integer or string, fails
//! in TLC's `TLCGetEval` override, which TLC reports as a runtime exception (exit 75), not a
//! standard-module exception (exit 255);
//! `Assert` holds only on TRUE, so any other first argument, a non-Boolean one included,
//! fails it (exit 14), after both arguments are evaluated. Tier 0 once exited 255 for the
//! register and 75 for `Assert(1, "bad")`, and the compiled tiers refused the latter

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted};

#[test]
fn an_unset_register_fails_in_the_step_and_its_replay() {
    let first = [json!({"x": 0})];
    assert_every_run(
        "GetUnset",
        &[],
        &Expect::everywhere(Tlc::Successor(75, "next_evaluation", &first)),
    );
}

#[test]
fn register_reads_and_asserts_exit_as_tlc_exits() {
    let first = [json!({"x": 0})];
    assert_every_run(
        "BadAssert",
        &[],
        &Expect::everywhere(Tlc::Successor(14, "assert", &first)),
    );
    // the compiler declines these register keys before the check
    let invalid_key = Expect {
        tier0: Tlc::Successor(75, "next_evaluation", &first),
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
    };
    for module in ["GetNegative", "GetBool", "GetSet"] {
        assert_every_run(module, &[], &invalid_key);
    }
    // Assert's message is evaluated even where the assertion holds
    let division = Tlc::Successor(255, "next_evaluation", &first);
    assert_every_run("AssertMsgFirst", &[], &Expect::everywhere(division));
    // TLCSet evaluates both arguments left-to-right before validating the register key
    let rhs_assert = Tlc::Successor(14, "assert", &first);
    for module in ["SetBadArgsNext", "SetStrArgsNext"] {
        assert_every_run(module, &[], &Expect::everywhere(rhs_assert));
        assert_promoted(module, &rhs_assert);
    }
    assert_every_run("SetDivArgsNext", &[], &Expect::everywhere(division));
    assert_promoted("SetDivArgsNext", &division);
}
