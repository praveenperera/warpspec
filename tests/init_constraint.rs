//! A continued search must check a constraint before inserting the state that raised
#[path = "support/harness.rs"]
mod harness;

use harness::{continued_counts, json, run};

fn continued(spec: &str, mut check: impl FnMut(i32, &serde_json::Value)) {
    let dir = tempfile::tempdir().unwrap();
    let spill = dir.path().to_str().unwrap();
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        for storage in [&[][..], &["--compact", "64"], &["--spill", spill]] {
            // the interpreter has no compact or spill table
            if backend == "interp" && !storage.is_empty() {
                continue;
            }
            let args = [
                &[
                    "check",
                    spec,
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--continue",
                    "--json",
                ][..],
                storage,
            ]
            .concat();
            let output = run(&args);
            let report = json(&output);
            if backend != "auto" {
                assert_eq!(report["cpu_backend"], backend, "{args:?}: {report}");
            }
            check(output.status.code().unwrap(), &report);
        }
    }
}

#[test]
fn initial_constraint_keeps_the_earlier_violation() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("InitScan.tla");
    std::fs::write(
        &spec,
        r#"---- MODULE InitScan ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
Inv == x # 0
Pass == x <= 1
C == IF x = 1 THEN Assert(FALSE, "C-ERR") ELSE TRUE
Split == /\ x <= 1
         /\ C
====
"#,
    )
    .unwrap();
    for constraints in ["C", "Pass Split"] {
        std::fs::write(
            spec.with_extension("cfg"),
            format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT {constraints}\n"),
        )
        .unwrap();
        continued(spec.to_str().unwrap(), |exit, report| {
            assert_eq!(exit, 75, "{report}");
            assert_eq!(report["error"]["kind"], "init_evaluation");
            assert_eq!(continued_counts(report), (1, 2, 1));
            assert_eq!(harness::continued_stop(report)["queue"], 1);
            let failures = report["violations"].as_array().unwrap();
            assert_eq!(failures.len(), 2);
            assert_eq!(failures[0]["kind"], "invariant");
            assert_eq!(failures[0]["name"], "Inv");
            assert_eq!(failures[0]["states"], 1);
            assert_eq!(failures[0]["trace"].as_array().unwrap().len(), 1);
            assert_eq!(failures[0]["trace"][0]["vars"]["x"], 0);
            assert_eq!(failures[1]["kind"], "init_evaluation");
            assert!(failures[1]["trace"].is_null());
        });
    }
}

#[test]
fn a_violation_can_be_the_only_route_to_deadlock() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Expand.tla");
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for invariant in ["x # 2", "x < 2"] {
        std::fs::write(
            &spec,
            format!(
                r"---- MODULE Expand ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x < 2 /\ x' = x + 1
        \/ x = 2 /\ x' = x + 32
Inv == {invariant}
====
"
            ),
        )
        .unwrap();
        continued(spec.to_str().unwrap(), |exit, report| {
            assert_eq!(exit, 11, "{report}");
            assert_eq!(report["result"], "deadlock");
            assert_eq!(continued_counts(report), (4, 4, 4));
            assert_eq!(report["invariants_before_stop"], serde_json::json!(["Inv"]));
            let path = report["trace"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| s["vars"]["x"].as_u64().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(path, [0, 1, 2, 34]);
        });
    }
}
