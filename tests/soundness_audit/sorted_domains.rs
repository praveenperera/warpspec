//! A quantifier over a set enumeration written in place, whose members are of kinds TLC cannot
//! compare: TLC sorts the set before it ranges over it and stops (exit 75 on an initial state,
//! 76 on a later one), so no compiled tier may pass it, cold, warm, promoted, or under
//! `--compact` and `--spill` (TLC 2026.11.28); `tier0.rs` checks one cache warm again and again

use serde_json::json;

use crate::support::{
    Expect, Tlc, arg, assert_every_run, assert_promoted, assert_report, check_fixture_env,
};

#[test]
fn a_mixed_kind_set_enumeration_stops_every_compiled_run_as_tlc_does() {
    // tier 0 declines to rank the sort error, so every run gives the compiled tier's answer
    let declined = |want| Expect {
        tier0: Tlc::Refused,
        compiled: want,
        compact: want,
    };
    for module in ["SortFalsePass", "SortFalsePassExists", "SortDisagrees"] {
        assert_every_run(module, &[], &declined(Tlc::Evaluation));
        assert_promoted(module, &Tlc::Evaluation);
    }
    let late = [json!({"x": 0, "s": "a"}), json!({"x": 1, "s": "a"})];
    assert_every_run(
        "SortFalsePassLate",
        &[],
        &declined(Tlc::InvEvaluation(&late)),
    );
    // promoted before tier 0 searches, under each storage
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
        assert_report(
            &format!("SortFalsePassLate promoted {storage:?}"),
            code,
            v,
            &Tlc::InvEvaluation(&late),
        );
    }
}
