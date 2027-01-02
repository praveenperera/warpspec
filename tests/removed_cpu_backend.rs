//! `--cpu-backend rustc` and its spellings were removed in 0.5.0. Each still fails by name, before
//! anything runs: no other engine answers in its place

use serde_json::Value;
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const SPEC: &str = r#"---- MODULE Once ----
EXTENDS Naturals, TLC, Json
VARIABLE x
ASSUME PrintT("started") /\ JsonSerialize("started.json", [a |-> 1])
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 2
====
"#;

/// Each name the removed backend went by
fn spellings() -> [&'static str; 4] {
    ["rustc", "rust", "RustC", "RUST"]
}

/// A directory holding a violated spec that prints and writes at startup, and a log that
/// conforms to it
fn model() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let write = |name: &str, text: &str| fs::write(dir.path().join(name), text).unwrap();
    write("Once.tla", SPEC);
    write(
        "Once.cfg",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    write("log.jsonl", "{\"x\": 0}\n{\"x\": 1}\n");
    dir
}

fn warpspec(dir: &Path, args: &[&str], env: Option<&str>) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir)
        .args(args)
        .env("WARPSPEC_CACHE_DIR", "cache")
        .env("WARPSPEC_NO_GPU", "1")
        .env_remove("WARPSPEC_CPU_BACKEND");
    if let Some(value) = env {
        cmd.env("WARPSPEC_CPU_BACKEND", value);
    }
    cmd.output().unwrap()
}

/// Asserts `out` is a usage failure that says `removed` and gives no part of an answer, and that
/// the spec never started
fn assert_refused(dir: &Path, out: &Output, removed: &str, at: &str) {
    let text = |bytes: &[u8]| String::from_utf8(bytes.to_vec()).unwrap();
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    let said = format!("{stdout}{stderr}");
    assert_eq!(out.status.code(), Some(1), "{at}: {said}");
    let message = format!("{removed} was removed in 0.5.0; use jit, interp or auto");
    assert!(said.contains(&message), "{at}: {said}");
    for answer in ["started", "states generated", "is violated", "conforms"] {
        assert!(!said.contains(answer), "{at}: {said}");
    }
    let mut left: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    left.sort();
    assert_eq!(left, ["Once.cfg", "Once.tla", "log.jsonl"], "{at}");
    if let Ok(report) = serde_json::from_str::<Value>(&stdout) {
        for key in [
            "stats",
            "violation",
            "trace",
            "lasso_trace",
            "simulation",
            "cpu_backend",
        ] {
            assert!(report.get(key).is_none_or(Value::is_null), "{at}: {report}");
        }
        assert!(
            report.get("verdict").is_none_or(|v| v == "error"),
            "{at}: {report}"
        );
    }
}

const CHECK: &[&str] = &["check", "Once.tla", "--dump-trace-json", "trace.json"];
const TLC: &[&str] = &["tlc", "-dumpTrace", "json", "trace.json", "Once.tla"];
const CONFORM: &[&str] = &["conform", "Once.tla", "Once.cfg", "log.jsonl"];

#[test]
fn every_spelling_of_the_flag_is_refused_by_name_in_every_command() {
    let dir = model();
    for spelling in spellings() {
        for command in [CHECK, TLC, CONFORM] {
            let refused = |args: &[&str], at: &str| {
                let out = warpspec(dir.path(), args, None);
                let removed = format!("--cpu-backend {spelling}");
                assert_refused(dir.path(), &out, &removed, &format!("{at} {args:?}"));
                out
            };
            let args = [&command[..1], &["--cpu-backend", spelling], &command[1..]].concat();
            refused(&args, "text");
            if command[0] == "tlc" {
                continue;
            }
            let joined = format!("--cpu-backend={spelling}");
            let out = refused(&[command, &[&joined, "--json"]].concat(), "json");
            let report: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(report["error"]["kind"], "usage", "{report}");
            if command[0] == "check" {
                assert_eq!(report["result"], "stopped", "{report}");
                assert_eq!(report["exit_code"], 1, "{report}");
            }
        }
    }
}

#[test]
fn every_spelling_of_the_variable_is_refused_by_name_in_every_command() {
    let dir = model();
    for spelling in spellings() {
        for command in [CHECK, TLC, CONFORM] {
            let out = warpspec(dir.path(), command, Some(spelling));
            let removed = format!("WARPSPEC_CPU_BACKEND={spelling}");
            assert_refused(dir.path(), &out, &removed, &format!("{command:?}"));
        }
        let json = [CHECK, &["--json"]].concat();
        let out = warpspec(dir.path(), &json, Some(spelling));
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(report["result"], "stopped", "{report}");
        assert_eq!(report["error"]["kind"], "usage", "{report}");
    }
}

/// The same commands run with each engine the refusal names, and help lists those alone
#[test]
fn the_named_replacements_answer_and_help_lists_no_other() {
    let dir = model();
    // matching a log may not change the host
    let quiet = SPEC.replace("ASSUME PrintT", "Unused(n) == PrintT");
    fs::write(dir.path().join("Once.tla"), quiet).unwrap();
    for backend in ["jit", "interp", "auto"] {
        for (command, code, answer) in [
            (CHECK, 12, "Invariant Inv is violated"),
            (TLC, 12, "Invariant Inv is violated"),
            (CONFORM, 0, "conforms"),
        ] {
            let out = warpspec(dir.path(), command, Some(backend));
            let text = String::from_utf8(out.stdout).unwrap();
            assert_eq!(
                out.status.code(),
                Some(code),
                "{backend} {command:?}: {text}"
            );
            assert!(text.contains(answer), "{backend} {command:?}: {text}");
        }
    }
    for command in ["check", "conform", "tlc"] {
        let out = warpspec(dir.path(), &[command, "--help"], None);
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(text.contains("--cpu-backend"), "{text}");
        assert!(!text.contains("rustc"), "{command}: {text}");
    }
}
