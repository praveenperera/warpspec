//! When and at which level TLC evaluates a check: the CONSTRAINT runs on every state Init
//! gives, a repeat too, before the repeat is dropped, so its `TLCSet` runs each time; and a
//! step's `[][A]_v` PROPERTY and ACTION_CONSTRAINT read `TLCGet("level")` as the level of the
//! state the step leaves, where an invariant and a CONSTRAINT read the new state's
//! (TLC 2026.11.28)

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn the_constraint_runs_on_a_repeated_initial_state() {
    // TLC: exit 12, 3 generated, 2 distinct, Safe at x = 1
    let step = [json!({ "x": 0 }), json!({ "x": 1 })];
    let want = Expect {
        // the compiled model checks a CONSTRAINT that sets a register only on exact storage
        compact: Tlc::Stopped("runner"),
        ..Expect::everywhere(Tlc::Violated("Safe", &step))
    };
    assert_every_run("DupInitSwallow", &[], &want);
}

#[test]
fn next_tests_its_later_branches_once_every_variable_is_assigned() {
    // once x' is assigned TLC evaluates Next's TLCSet disjunction as a Boolean, so only the
    // first runs, and the register is 2, not 3, at the first x = 2 (TLC: exit 12 on
    // 0 -> 1 -> 2; under -nowarning it walks both, exit 0, 5 generated, 3 distinct)
    let climb = [json!({ "x": 0 }), json!({ "x": 1 }), json!({ "x": 2 })];
    let want = Expect {
        // --compact and --spill check a register writer's invariants out of TLC's order
        compact: Tlc::Stopped("runner"),
        ..Expect::everywhere(Tlc::Violated("Inv", &climb))
    };
    assert_every_run("AfterAssigned", &[], &want);
}

#[test]
fn a_view_reads_the_level_of_the_successor_it_fingerprints() {
    // a VIEW of x and the level, capped at 3, over a Next that stutters keeps levels 1, 2 and
    // 3 apart (TLC: exit 0, 4 generated, 3 distinct), which the generator refuses
    let want = Expect {
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
        ..Expect::everywhere(Tlc::Passed((3, 4, 3)))
    };
    assert_every_run("FiniteViewLevel", &[], &want);
}

#[test]
fn a_step_reads_the_level_of_the_state_it_leaves() {
    // `[][x' = TLCGet("level")]_x` fails on 0 -> 2, taken at level 1 (TLC: exit 13), which
    // the generator refuses
    let jump = [json!({ "x": 0 }), json!({ "x": 2 })];
    let want = Expect {
        tier0: Tlc::ActionViolated("Safe", &jump),
        ..Expect::everywhere(Tlc::Refused)
    };
    assert_every_run("ActionLevelMiss", &[], &want);
    // `ACTION_CONSTRAINT TLCGet("level") = 1` keeps 0 -> 1, and x = 2, which it prunes,
    // still fails its invariant (TLC: exit 12)
    let climb = [json!({ "x": 0 }), json!({ "x": 1 }), json!({ "x": 2 })];
    let want = Expect::everywhere(Tlc::Violated("Safe", &climb));
    assert_every_run("ActionConstraintLevel", &[], &want);
}
