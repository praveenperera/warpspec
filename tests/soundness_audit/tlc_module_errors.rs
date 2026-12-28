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
    // the generator folds a negative register or a message's division by zero while it
    // compiles, and refuses the spec; tier 0 raises TLC's error where TLC does
    let folded = |exit| Expect {
        tier0: Tlc::Successor(exit, "next_evaluation", &first),
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
    };
    // a Boolean argument and a runtime set are TLC's error too, which tier 0 raised as
    // unsupported, so a cold check fell back to the generator's refusal
    for module in ["GetNegative", "GetBool", "GetSet"] {
        assert_every_run(module, &[], &folded(75));
    }
    // Assert's message is evaluated even where the assertion holds
    assert_every_run("AssertMsgFirst", &[], &folded(255));
    // TLCSet evaluates both arguments left-to-right before validating the register key
    let rhs_assert = Tlc::Successor(14, "assert", &first);
    for module in ["SetBadArgsNext", "SetStrArgsNext"] {
        assert_every_run(module, &[], &Expect::everywhere(rhs_assert));
        assert_promoted(module, &rhs_assert);
    }
    assert_every_run("SetDivArgsNext", &[], &folded(255));
    assert_promoted(
        "SetDivArgsNext",
        &Tlc::Successor(255, "next_evaluation", &first),
    );
}
