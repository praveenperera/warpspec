//! A quantifier over a set enumeration written in place, whose members are of kinds TLC cannot
//! compare: TLC sorts the set before it ranges over it and stops (exit 75 on an initial state,
//! 76 on a later one), so no compiled tier may pass it, cold, warm, promoted, or under
//! `--compact` and `--spill` (TLC 2026.11.28); `tier0.rs` checks one cache warm again and
//! again. No order sorts such a set, so a compiled search asked for by name declines it

use serde_json::json;

use crate::evaluation_order::{Decline::RuntimeSort, assert_declined};
use crate::gen_error_class::{Answer, Decline, assert_every_run_declined};
use crate::support::{
    Run, Tlc, arg, assert_promoted, assert_report, check_fixture_env, for_each_fixture_run,
};

fn assert_runtime_sort(module: &str, want: Tlc, answer: &Answer) {
    for_each_fixture_run(module, &[], |run, code, v| {
        let at = format!("{module} {run:?}");
        match run {
            Run::Interp | Run::AutoCold | Run::AutoWarm => {
                answer.assert(&at, code, &v);
                assert_report(&at, code, v, &want);
            }
            Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
                assert_declined(&at, code, &v, RuntimeSort);
            }
        }
    });
    let dir = tempfile::tempdir().unwrap();
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for mode in &crate::support::modes(dir.path(), module)[1..] {
            let mut args = vec!["--cpu-backend".into(), backend.into()];
            args.extend_from_slice(mode);
            let (code, v) = crate::support::check_fixture_with(module, &args);
            assert_declined(module, code, &v, RuntimeSort);
        }
    }
}

#[test]
fn a_mixed_kind_set_enumeration_stops_every_compiled_run_as_tlc_does() {
    let why = Decline::MixedSet;
    let first = Answer::new(75, (1, 1, 1)).trace(&["s = \"a\", x = 0"]);
    for module in ["SortFalsePass", "SortFalsePassExists"] {
        assert_every_run_declined(module, &[], why, Tlc::Evaluation, &first);
        assert_promoted(module, &Tlc::Evaluation);
    }
    assert_runtime_sort("SortDisagrees", Tlc::Evaluation, &first);
    assert_promoted("SortDisagrees", &Tlc::Evaluation);
    let late = [json!({"x": 0, "s": "a"}), json!({"x": 1, "s": "a"})];
    let want = Tlc::InvReplay(76, &late, (2, 0));
    let second = Answer::new(76, (2, 2, 2)).trace(&["s = \"a\", x = 0", "s = \"a\", x = 1"]);
    assert_runtime_sort("SortFalsePassLate", want, &second);
    // only the default exact search can hand the runtime comparison to the interpreter
    let spill = tempfile::tempdir().expect("a spill directory");
    let spill = spill.path().join("spill");
    let storages: [&[&str]; 3] = [
        &[],
        &["--compact", "1024"],
        &["--compact", "1024", "--spill", arg(&spill)],
    ];
    for storage in storages {
        let mut args: Vec<String> = ["--no-cache", "--cpu-backend", "auto"]
            .map(String::from)
            .into();
        args.extend(storage.iter().map(|s| s.to_string()));
        let (code, v) = check_fixture_env(
            "SortFalsePassLate",
            &args,
            &[("WARPSPEC_TIER0_MAX_STATES", "0")],
        );
        let at = format!("SortFalsePassLate promoted {storage:?}");
        if !storage.is_empty() {
            assert_declined(&at, code, &v, RuntimeSort);
            continue;
        }
        second.assert(&at, code, &v);
        assert_report(&at, code, v, &want);
    }
}
