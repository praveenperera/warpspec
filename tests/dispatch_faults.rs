#![cfg(unix)]
//! Failed tools, unsupported startup operations and genuine specification errors
#[path = "support/harness.rs"]
mod harness;
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::{fs, process::Command};

/// The cargo a check finds for the rustc runner
enum Cargo {
    Missing,
    Fails,
}

impl Cargo {
    fn install(&self, dir: &Path) -> PathBuf {
        match self {
            Self::Missing => dir.join("cargo"),
            Self::Fails => failing_program(dir),
        }
    }
}

#[cfg(unix)]
fn failing_program(dir: &Path) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;

    let program = dir.join("cargo");
    fs::write(&program, "#!/bin/sh\nexit 101\n").unwrap();
    fs::set_permissions(&program, fs::Permissions::from_mode(0o755)).unwrap();
    program
}

#[cfg(windows)]
fn failing_program(dir: &Path) -> PathBuf {
    let program = dir.join("cargo.cmd");
    fs::write(&program, "@exit /b 101\r\n").unwrap();
    program
}

fn check(source: &str, config: &str, backend: &str, exit: i32) -> Value {
    check_with_cargo(Cargo::Missing, source, config, backend, exit)
}

fn check_with_cargo(cargo: Cargo, source: &str, config: &str, backend: &str, exit: i32) -> Value {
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
        .env("CARGO", cargo.install(dir.path()))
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
    let (source, cfg) = ("Next == UNCHANGED x", "INIT Init NEXT Next");
    let missing = check(source, cfg, "rustc", 1);
    assert_eq!(missing["result"], "stopped", "{missing}");
    assert_eq!(missing["error"]["kind"], "build", "{missing}");
    assert!(missing["error"]["reason"].is_null(), "{missing}");
    assert!(missing["error"]["hint"].is_string(), "{missing}");

    let failed = check_with_cargo(Cargo::Fails, source, cfg, "rustc", 1);
    assert_eq!(failed["result"], "stopped", "{failed}");
    assert_eq!(failed["error"]["kind"], "runner", "{failed}");
    assert_eq!(failed["error"]["reason"], "fault", "{failed}");
    assert_eq!(failed["cpu_backend"], "rustc", "{failed}");
}

#[test]
fn startup_refuses_jvm_crashes_but_keeps_boolean_errors() {
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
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

#[test]
fn view_replay_checks_concrete_closure_even_without_trace_output() {
    let dir = tempfile::tempdir().unwrap();
    let model = r"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x < 2 THEN x + 1 ELSE x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
V == x % 2
P == <>[](x = 2)
====
";
    let config = "SPECIFICATION Spec\nVIEW V\nPROPERTY P\n";
    let run = |source: &str, cfg: &str, extra: &[&str], exit| {
        fs::write(dir.path().join("M.tla"), source).unwrap();
        fs::write(dir.path().join("M.cfg"), cfg).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args(["check", "M.tla", "--cpu", "--json"])
            .args(extra)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(exit), "{out:?}");
        let v: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(v["exit_code"], exit, "{v}");
        if exit == 1 {
            assert_eq!(v["result"], "stopped", "{v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{v}");
            for field in ["stats", "trace", "lasso_trace", "violation", "simulation"] {
                assert!(v[field].is_null(), "{v}");
            }
        }
        v
    };
    for extra in [&[][..], &["--no-trace"]] {
        run(model, config, extra, 1);
        if extra.is_empty() {
            let tlc = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .current_dir(dir.path())
                .args(["tlc", "M"])
                .output()
                .unwrap();
            assert_eq!(tlc.status.code(), Some(1), "{tlc:?}");
            for bytes in [tlc.stdout, tlc.stderr] {
                assert!(!String::from_utf8_lossy(&bytes).contains("Back to state"));
            }
        }
        let ring = model.replace("IF x < 2 THEN x + 1 ELSE x", "(x + 1) % 2");
        let v = run(&ring, config, extra, 13);
        assert_eq!(v["violation"]["property"], "P");
        assert_eq!(
            v["violation"]["lasso"],
            serde_json::json!({"stem":0,"cycle":2})
        );
        let trace = &v["lasso_trace"];
        if extra.is_empty() {
            assert_eq!(trace["cycle"][0]["vars"]["x"], 0);
            assert_eq!(trace["cycle"][1]["vars"]["x"], 1);
            assert_eq!(
                trace["back_to"],
                serde_json::json!({"state":1,"action":"Next"})
            );
        } else {
            assert!(trace.is_null());
        }
    }
    let empty = model
        .replace("EXTENDS Naturals", "EXTENDS Naturals, TLC")
        .replace("V == x % 2", "V == x\nSym == Permutations({})");
    let cfg = format!("{config}SYMMETRY Sym\n");
    let active = empty
        .replace("VARIABLE x", "CONSTANTS a,b\nVARIABLE x")
        .replace("Permutations({})", "Permutations({a,b})");
    let active_cfg = format!("{cfg}CONSTANTS a = a b = b\n");
    run(&active, &active_cfg, &[], 1);
    for v in [
        run(&empty, &cfg, &[], 0),
        run(&active, &active_cfg, &["--skip-liveness"], 0),
    ] {
        assert_eq!(v["result"], "ok");
        assert_eq!(v["stats"]["distinct"], 3);
        assert_eq!(v["stats"]["generated"], 4);
    }
}

#[test]
fn merged_view_predicates_cannot_prove_or_disprove_a_property() {
    for name in ["ViewAtomsBranch", "ViewPass"] {
        for backend in crate::harness::active_rows(
            [
                &[][..],
                &["--cpu-backend", "interp"],
                &["--cpu-backend", "jit"],
                &["--cpu-backend", "rustc"],
            ],
            |flags| crate::harness::selected(flags),
        ) {
            for mode in [&[][..], &["--no-trace"]] {
                let cache = tempfile::tempdir().unwrap();
                let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                    .args([
                        "check",
                        &format!("specs/regress/{name}.tla"),
                        "--cpu",
                        "--json",
                        "--cache-dir",
                    ])
                    .arg(cache.path())
                    .args(backend)
                    .args(mode)
                    .output()
                    .unwrap();
                assert_eq!(out.status.code(), Some(1), "{out:?}");
                let v: Value = serde_json::from_slice(&out.stdout).unwrap();
                assert_eq!(v["result"], "stopped", "{v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{v}");
                for field in ["stats", "trace", "lasso_trace", "violation", "simulation"] {
                    assert!(v[field].is_null(), "{v}");
                }
            }
        }
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir("specs/regress")
            .args(["tlc", name])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        for bytes in [out.stdout, out.stderr] {
            let text = String::from_utf8_lossy(&bytes);
            assert!(
                !text.contains("Back to state") && !text.contains("No error has been found"),
                "{text}"
            );
        }
    }
}
