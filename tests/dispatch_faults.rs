//! Failed tools, unsupported startup operations and genuine specification errors
use serde_json::Value;
use std::{fs, process::Command};

fn check(source: &str, config: &str, backend: &str, exit: i32) -> Value {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("M.tla"),
        format!("---- MODULE M ----\nVARIABLE x\nInit == x = 0\n{source}\n====\n"),
    )
    .unwrap();
    fs::write(dir.path().join("M.cfg"), config).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args([
            "check",
            "M.tla",
            "--cpu",
            "--json",
            "--cpu-backend",
            backend,
            "--cache-dir",
            "cache",
        ])
        .env("CARGO", dir.path().join("missing-cargo"))
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(exit), "{out:?}");
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["exit_code"], exit, "{report}");
    for key in ["stats", "trace", "lasso_trace", "violation", "simulation"] {
        assert!(report[key].is_null(), "{report}");
    }
    report
}

#[test]
fn a_failed_runner_build_is_not_a_refusal() {
    let v = check("Next == UNCHANGED x", "INIT Init NEXT Next", "rustc", 1);
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "runner", "{v}");
    assert_eq!(v["error"]["reason"], "fault", "{v}");
    assert_eq!(v["cpu_backend"], "rustc", "{v}");
}

#[test]
fn startup_refuses_jvm_crashes_but_keeps_boolean_errors() {
    for backend in ["auto", "interp", "jit", "rustc"] {
        for (source, cfg) in [
            (r"Next == x \/ x' = 1", "INIT Init NEXT Next"),
            (
                "vars == <<x>>\nOverride == vars\nNext == UNCHANGED x\nSpec == Init /\\ [][Next]_vars",
                "SPECIFICATION Spec CONSTANT vars <- Override",
            ),
        ] {
            let v = check(source, cfg, backend, 1);
            assert_eq!(v["result"], "stopped", "{v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{v}");
            assert!(
                !v["error"]["message"]
                    .as_str()
                    .unwrap()
                    .contains("java.lang."),
                "{v}"
            );
        }
        let v = check(r"Next == 3 \/ x' = 1", "INIT Init NEXT Next", backend, 255);
        assert_eq!(v["error"]["kind"], "spec_evaluation", "{v}");
        assert_eq!(
            v["error"]["message"],
            "The next state relation is not a boolean expression"
        );
    }
}
