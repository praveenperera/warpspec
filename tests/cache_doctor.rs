use serde_json::Value;
use std::{fs, process::Command};

#[test]
fn detects_corrupt_images_and_blank_directories() {
    let dir = tempfile::tempdir().unwrap();
    let run = |args: &[&str], cache: &str| {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .env("WARPSPEC_CACHE_DIR", cache)
            .args(args)
            .output()
            .unwrap()
    };
    for args in [
        &["cache", "status"][..],
        &["doctor"],
        &["check", "M.tla", "M.cfg"],
        &["gen", "M.tla", "M.cfg", "M.rs"],
    ] {
        let result = run(args, "   ");
        assert!(!result.status.success());
        assert!(
            String::from_utf8_lossy(&result.stderr).contains("WARPSPEC_CACHE_DIR"),
            "{result:?}"
        );
    }
    assert!(!dir.path().join("   ").exists());
    let doctor = || run(&["doctor", "--json"], "cache");
    let ok = doctor();
    assert_eq!(ok.status.code(), Some(0), "{ok:?}");
    let report: Value = serde_json::from_slice(&ok.stdout).unwrap();
    assert_eq!(report["runtime"]["available"], true);
    let code = dir.path().join("cache/v1/code");
    fs::create_dir_all(&code).unwrap();
    fs::write(code.join(format!("{}.wscode", "a".repeat(64))), "broken").unwrap();
    let bad = doctor();
    assert_eq!(bad.status.code(), Some(1));
    let report: Value = serde_json::from_slice(&bad.stdout).unwrap();
    assert_eq!(report["cache"]["corrupt"].as_array().unwrap().len(), 1);
}
