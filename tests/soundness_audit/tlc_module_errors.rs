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

#[test]
fn only_get_wraps_argument_failures() {
    use crate::evaluation_order::{Answer, assert_answer};
    use crate::gen_error_class::check_every_mode;

    let dir = tempfile::tempdir().unwrap();
    let trace = [json!({"x":"0"})];
    for (name, guard, exit) in [
        ("GetDiv", r"TLCGet(1 \div 0) = 1", 75),
        ("SetGetDiv", r"TLCSet(-1, TLCGet(1 \div 0))", 75),
        ("SetDiv", r"TLCSet(-1, 1 \div 0)", 255),
        ("GetAssert", r#"TLCGet(Assert(FALSE, "bad")) = 1"#, 75),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x /\\ {guard}\n====\n"
        );
        let answer = Answer::error(exit, "next_evaluation", (1, 1, 1), &trace);
        check_every_mode(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\n",
            |at, code, v| {
                assert_answer(at, code, v, &answer);
            },
        );
    }
}
