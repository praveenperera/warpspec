#[path = "cache_doctor/doctor.rs"]
mod doctor;
#[path = "cache_doctor/status.rs"]
mod status;
#[path = "support/cache.rs"]
mod support;

use serde_json::Value;
use std::{fs, process::Command};

#[test]
fn detects_corrupt_images_and_blank_directories() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("M.tla"),
        "---- MODULE M ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\n====\n",
    )
    .unwrap();
    fs::write(root.join("M.cfg"), "INIT Init NEXT Next\n").unwrap();
    let run = |args: &[&str], cache: &str| {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .env("WARPSPEC_CACHE_DIR", cache)
            .env("XDG_CACHE_HOME", root.join("xdg"))
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env("PATH", "")
            .args(args)
            .output()
            .unwrap()
    };
    for args in [
        &["cache", "status", "--json"][..],
        &["doctor", "--json"],
        &["check", "M.tla", "M.cfg", "--cpu-backend", "jit", "--json"],
        &["gen", "M.tla", "M.cfg", "M.rs"],
    ] {
        let result = run(args, "   ");
        assert_eq!(result.status.code(), Some(1));
        if args[0] == "check" {
            let report: Value = serde_json::from_slice(&result.stdout).unwrap();
            assert_eq!(report["error"]["kind"], "usage");
        }
        let empty = run(args, "");
        assert_eq!(empty.status.code(), Some(0), "{empty:?}");
        if args[0] == "check" {
            let report: Value = serde_json::from_slice(&empty.stdout).unwrap();
            assert_eq!(report["stats"]["distinct"], 2);
            assert_eq!(report["stats"]["generated"], 3);
            assert!(root.join("xdg/warpspec/v1/code").is_dir());
        }
    }
    // Windows strips trailing spaces from a looked up path, so read the names instead
    let blank = fs::read_dir(root)
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .find(|name| name.to_str().is_some_and(|name| name.trim().is_empty()));
    assert_eq!(blank, None);
    // there it would resolve to the root itself
    assert!(!root.join("v1").exists());
    let doctor = || run(&["doctor", "--json"], "cache");
    let ok = doctor();
    assert_eq!(ok.status.code(), Some(0), "{ok:?}");
    let report: Value = serde_json::from_slice(&ok.stdout).unwrap();
<<<<<<< HEAD
    assert_eq!(report["runtime"]["embedded"], true);
||||||| 3e86a7b80
    assert_eq!(report["runtime"]["available"], true);
=======
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    assert_eq!(report["ok"], true);
<<<<<<< HEAD
    assert_eq!(report["cpu"]["cranelift"]["ok"], true);
    assert_eq!(report["rust"]["available"], false);
    assert_eq!(report["rust"]["cargo"], Value::Null);
    assert_eq!(report["rust"]["rustc"], Value::Null);
||||||| 3e86a7b80
    assert_eq!(report["jit"]["available"], true);
    assert_eq!(report["rust"]["optional"], true);
    assert_eq!(report["rust"]["available"], false);
    assert_eq!(report["rust"]["cargo"], Value::Null);
    assert_eq!(report["rust"]["rustc"], Value::Null);
=======
    assert_eq!(report["jit"]["available"], true);
    for removed in ["rust", "runtime"] {
        assert!(report.get(removed).is_none(), "{report}");
    }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    assert!(!root.join("cache").exists());
    let code = dir.path().join("cache/v1/code");
    fs::create_dir_all(&code).unwrap();
    fs::write(
        code.join(format!("{}.wscode", "a".repeat(64))),
        support::image(),
    )
    .unwrap();
    let bad = doctor();
    assert_eq!(bad.status.code(), Some(1));
    let report: Value = serde_json::from_slice(&bad.stdout).unwrap();
    assert_eq!(report["cache"]["corrupt"].as_array().unwrap().len(), 1);
    assert!(!root.join("cache/v1/cache.lock").exists());
    assert!(!root.join("cache/runner").exists());
}

#[test]
fn foreign_target_is_skipped_without_modifying_the_image() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("M.tla"),
        "---- MODULE M ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\n====\n",
    )
    .unwrap();
    fs::write(root.join("M.cfg"), "INIT Init NEXT Next\n").unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env("WARPSPEC_CACHE_DIR", root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env("PATH", "")
            .args(args)
            .output()
            .unwrap()
    };
    let generated = run(&["gen", "M.tla", "M.cfg", "model.rs", "--target", "wscode"]);
    assert_eq!(generated.status.code(), Some(0), "{generated:?}");
    let path = fs::read_dir(root.join("v1").join("code"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let mut bytes = fs::read(&path).unwrap();
    let target = warpspec_cranelift::target_id().unwrap();
    let offset = bytes
        .windows(target.len())
        .position(|w| w == target.as_bytes())
        .unwrap();
    bytes[offset] = b'X';
    fs::write(&path, &bytes).unwrap();
    let doctor = run(&["doctor", "--json"]);
    assert_eq!(doctor.status.code(), Some(0), "{doctor:?}");
    let report: Value = serde_json::from_slice(&doctor.stdout).unwrap();
    assert_eq!(report["cache"]["other_target"], serde_json::json!([path]));
    assert_eq!(report["cache"]["corrupt"], serde_json::json!([]));
    assert_eq!(fs::read(path).unwrap(), bytes);
}

#[test]
fn status_counts_legacy_builds_without_claiming_them() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let runner = root.join("runner");
    fs::create_dir_all(runner.join("target")).unwrap();
    fs::write(runner.join("target/.warpspec-runner.lock"), []).unwrap();
    fs::write(runner.join("target/build"), b"legacy").unwrap();
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["cache", "--json", "--cache-dir"])
            .arg(root)
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let status = run(&["status"]);
    assert_eq!(status["total_bytes"], 6);
    assert_eq!(status["managed_bytes"], 0);
    let [entry] = status["entry_list"].as_array().unwrap().as_slice() else {
        panic!("{status}");
    };
    // nothing in it says who made it
    assert_eq!(entry["area"], "other");
    assert_eq!(entry["path"], runner.to_str().unwrap());
    assert_eq!(entry["bytes"], 6);
    assert_eq!(run(&["clean", "--all"])["removed_count"], 0);
    assert_eq!(fs::read(runner.join("target/build")).unwrap(), b"legacy");
}
