//! A quantifier over a set enumeration written in place, whose members are of kinds TLC cannot
//! compare: TLC sorts the set before it ranges over it and stops (exit 75 on an initial state,
//! 76 on a later one), so no compiled tier may pass it, cold, warm, promoted, or under
//! `--compact` and `--spill` (TLC 2026.11.28); `tier0.rs` checks one cache warm again and
//! again. A compiled search reaches the same failing comparison and gives TLC's error

use serde_json::json;

use crate::gen_error_class::Answer;
use crate::support::{
    Run, Tlc, arg, assert_promoted, assert_report, check_fixture_env, for_each_fixture_run,
};

fn assert_stops(module: &str, want: &Tlc, answer: &Answer) {
    for_each_fixture_run(module, &[], |run, code, v| {
        let at = format!("{module} {run:?}");
        let backend = if matches!(run, Run::Interp) {
            "interp"
        } else {
            "auto"
        };
        answer.assert_on(backend, &at, code, &v);
        assert_report(&at, code, v, want);
    });
    assert_promoted(module, want);
}

#[test]
fn a_mixed_kind_set_enumeration_stops_every_compiled_run_as_tlc_does() {
    let first = Answer::new(75, (1, 1, 1)).trace(&["s = \"a\", x = 0"]);
    for module in ["SortFalsePass", "SortFalsePassExists", "SortDisagrees"] {
        assert_stops(module, &Tlc::Evaluation, &first);
    }
    let late = [json!({"x": 0, "s": "a"}), json!({"x": 1, "s": "a"})];
    let want = Tlc::InvReplay(76, &late, (2, 0));
    let second = Answer::new(76, (2, 2, 2)).trace(&["s = \"a\", x = 0", "s = \"a\", x = 1"]);
    assert_stops("SortFalsePassLate", &want, &second);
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
        second.assert_on("auto", &at, code, &v);
        assert_report(&at, code, v, &want);
    }
}
