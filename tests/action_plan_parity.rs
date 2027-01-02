//! Cross-backend TLC parity for action plans: promoted `[]P` with LET captures,
//! LET-captured actions, and multi-slot actions with duplicate labels.

#[path = "support/harness.rs"]
mod harness;

use std::fs;
use std::process::Command;

use serde_json::{Value, json};

struct Case<'a> {
    name: &'a str,
    tla: &'a str,
    cfg: &'a str,
    invariant: &'a str,
    generated: u64,
    distinct: u64,
    depth: u64,
    trace_x: &'a [&'a str],
}

fn check(case: &Case<'_>, backend: &str, expected_backend: &str) -> Vec<Value> {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join(format!("{}.tla", case.name));
    let conf = dir.path().join(format!("{}.cfg", case.name));
    fs::write(&spec, case.tla).unwrap();
    fs::write(&conf, case.cfg).unwrap();

    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args([
            "check",
            &format!("{}.tla", case.name),
            &format!("{}.cfg", case.name),
            "--cpu",
            "--cpu-backend",
            backend,
            "--no-deadlock",
            "--json",
        ])
        // tier 0 can answer these small models before `auto` has compiled them
        .env("WARPSPEC_TIER0", "off")
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .env_remove("WARPSPEC_CUDA_BACKEND")
        .output()
        .expect("run warpspec");

    let name = case.name;
    let report: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "{name} ({backend}) invalid json ({e}): stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    assert_eq!(out.status.code(), Some(12), "{name} ({backend}): {report}");
    assert_eq!(report["exit_code"], 12, "{name} ({backend}): {report}");
    assert_eq!(
        report["result"], "violation",
        "{name} ({backend}): {report}"
    );
    assert_eq!(
        report["cpu_backend"], expected_backend,
        "{name} ({backend}): {report}"
    );
    assert_eq!(
        report["violation"]["property"], case.invariant,
        "{name} ({backend}): {report}"
    );
    // a failure stops the search, so the report has the counts there and no final statistics
    assert!(report["stats"].is_null(), "{name} ({backend}): {report}");
    let (stopped, absent) = match expected_backend {
        "interp" => ("stopped_bfs", "compiled_bfs"),
        _ => ("compiled_bfs", "stopped_bfs"),
    };
    assert!(report[absent].is_null(), "{name} ({backend}): {report}");
    let counts = &report[stopped];
    assert_eq!(
        (&counts["generated"], &counts["distinct"], &counts["depth"]),
        (
            &json!(case.generated),
            &json!(case.distinct),
            &json!(case.depth)
        ),
        "{name} ({backend}): {report}"
    );
    let trace = report["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("{name} ({backend}) missing trace: {report}"));
    let got_x: Vec<Value> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
    let want_x: Vec<Value> = case.trace_x.iter().map(|v| json!(v)).collect();
    assert_eq!(got_x, want_x, "{name} ({backend}): {report}");
    trace.iter().map(|s| s["action"].clone()).collect()
}

fn check_all_backends(case: &Case<'_>) {
    let want_actions = check(case, "interp", "interp");
    for (req, actual) in harness::active_rows(
        [("jit", "jit"), ("rustc", "rustc"), ("auto", "jit")],
        |row| row.0,
    ) {
        let got_actions = check(case, req, actual);
        assert_eq!(
            got_actions, want_actions,
            "{} ({req}) action labels differ from interp",
            case.name
        );
    }
}

#[test]
fn promoted_property_with_let_capture_matches_tlc_across_backends() {
    let case = Case {
        name: "PropLet",
        tla: "\
---- MODULE PropLet ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 3 /\\ x' = x + 1
PropLet == LET k == 1 IN [](x <= k)
====
",
        cfg: "INIT Init\nNEXT Next\nPROPERTY PropLet\n",
        invariant: "PropLet",
        generated: 3,
        distinct: 3,
        depth: 3,
        trace_x: &["0", "1", "2"],
    };
    check_all_backends(&case);
}

#[test]
fn let_captured_actions_match_tlc_across_backends() {
    let case = Case {
        name: "LetActions",
        tla: "\
---- MODULE LetActions ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == LET step == 2 IN (x < 4 /\\ x' = x + step) \\/ (x = 4 /\\ x' = 0)
Safe == x < 4
====
",
        cfg: "INIT Init\nNEXT Next\nINVARIANT Safe\n",
        invariant: "Safe",
        generated: 3,
        distinct: 3,
        depth: 3,
        trace_x: &["0", "2", "4"],
    };
    check_all_backends(&case);
}

#[test]
fn duplicate_action_labels_match_tlc_across_backends() {
    let case = Case {
        name: "DupLabels",
        tla: "\
---- MODULE DupLabels ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Step(n) == x = n /\\ x' = n + 1
Next == \\E n \\in 0..2 : Step(n)
Safe == x <= 2
====
",
        cfg: "INIT Init\nNEXT Next\nINVARIANT Safe\n",
        invariant: "Safe",
        generated: 4,
        distinct: 4,
        depth: 4,
        trace_x: &["0", "1", "2", "3"],
    };
    check_all_backends(&case);
}
