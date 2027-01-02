//! When and at which level TLC evaluates a check: the CONSTRAINT runs on every state Init
//! gives, a repeat too, before the repeat is dropped, so its `TLCSet` runs each time; and a
//! step's `[][A]_v` PROPERTY and ACTION_CONSTRAINT read `TLCGet("level")` as the level of the
//! state the step leaves, where an invariant and a CONSTRAINT read the new state's
//! (TLC 2026.11.28). No compiled search fixes the order the registers and the level are read
//! in, so one asked for by name declines

use serde_json::json;

use crate::gen_error_class::{Answer, Decline, assert_every_run_declined};
use crate::support::{Expect, Run, Tlc, assert_every_run, assert_report, for_each_fixture_run};

#[test]
fn the_constraint_runs_on_a_repeated_initial_state() {
    // TLC: exit 12, 3 generated, 2 distinct, Safe at x = 1
    let step = [json!({ "x": 0 }), json!({ "x": 1 })];
    let want = Tlc::Violated("Safe", &step);
    let answer = Answer::new(12, (2, 3, 2)).trace(&["x = 0", "x = 1"]);
    let why = Decline::Effects;
    assert_every_run_declined("DupInitSwallow", &[], why, want, &answer);
}

#[test]
fn next_tests_its_later_branches_once_every_variable_is_assigned() {
    // once x' is assigned TLC evaluates Next's TLCSet disjunction as a Boolean, so only the
    // first runs, and the register is 2, not 3, at the first x = 2 (TLC: exit 12 on
    // 0 -> 1 -> 2; under -nowarning it walks both, exit 0, 5 generated, 3 distinct)
    let climb = [json!({ "x": 0 }), json!({ "x": 1 }), json!({ "x": 2 })];
    let want = Tlc::Violated("Inv", &climb);
    let answer = Answer::new(12, (3, 3, 3)).trace(&["x = 0", "x = 1", "x = 2"]);
    let why = Decline::Effects;
    assert_every_run_declined("AfterAssigned", &[], why, want, &answer);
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
    let want = Tlc::Violated("Safe", &climb);
    let answer = Answer::new(12, (2, 3, 2)).trace(&["x = 0", "x = 1", "x = 2"]);
    let why = crate::evaluation_order::Decline::Generation(r#"the named TLC register "level""#);
    let module = "ActionConstraintLevel";
    for_each_fixture_run(module, &[], |run, code, v| {
        let at = format!("{module} {run:?}");
        match run {
            Run::Interp | Run::AutoCold | Run::AutoWarm => {
                answer.assert(&at, code, &v);
                assert_report(&at, code, v, &want);
            }
            Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
                crate::evaluation_order::assert_declined(&at, code, &v, why);
            }
        }
    });
    let dir = tempfile::tempdir().unwrap();
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for mode in &crate::support::modes(dir.path(), module)[1..] {
            let mut args = vec!["--cpu-backend".into(), backend.into()];
            args.extend_from_slice(mode);
            let (code, v) = crate::support::check_fixture_with(module, &args);
            crate::evaluation_order::assert_declined(module, code, &v, why);
        }
    }
}
