use serde_json::Value;
use std::{fs, process::Command};

#[test]
fn rebuilds_corruption_and_keys_imports_flags_and_checks() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("M.tla"),"---- MODULE M ----\nEXTENDS Naturals, Lib\nVARIABLE x\nInit == x = Start\nNext == x' = (x + 1) % 2\nGood == x = 0\n====\n").unwrap();
    fs::write(
        root.join("Lib.tla"),
        "---- MODULE Lib ----\nStart == 0\n====\n",
    )
    .unwrap();
    fs::write(root.join("M.cfg"), "INIT Init NEXT Next\n").unwrap();
    let check = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env("WARPSPEC_CACHE_DIR", root.join("cache"))
            .args(["check", "M.tla", "M.cfg", "--cpu-backend", "jit", "--json"])
            .args(args)
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };
    let entries = || {
        fs::read_dir(root.join("cache/v1/code"))
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect::<Vec<_>>()
    };
    let (exit, first) = check(&[]);
    assert_eq!(exit, Some(0), "{first}");
    assert_eq!(first["stats"]["distinct"], 2, "{first}");
    let files = entries();
    assert_eq!(files.len(), 1);
    let good = fs::read(&files[0]).unwrap();
    fs::write(&files[0], "damaged").unwrap();
    assert_eq!(check(&[]).0, Some(0));
    assert_eq!(fs::read(&files[0]).unwrap(), good);
    assert_eq!(entries(), files);
    assert_eq!(check(&["--tlc-ints"]).0, Some(0));
    assert_eq!(entries().len(), 2);
    fs::write(
        root.join("Lib.tla"),
        "---- MODULE Lib ----\nStart == 0 (* same value *)\n====\n",
    )
    .unwrap();
    assert_eq!(check(&[]).0, Some(0));
    assert_eq!(entries().len(), 3);
    fs::write(root.join("M.cfg"), "INIT Init NEXT Next INVARIANT Good\n").unwrap();
    let (exit, result) = check(&[]);
    assert_eq!(exit, Some(12), "{result}");
    assert_eq!(result["stats"]["generated"], 2);
    assert_eq!(result["trace"][1]["vars"]["x"], 1);
    assert_eq!(entries().len(), 4);
    assert_eq!(check(&["--no-cache"]).0, exit);
    assert_eq!(entries().len(), 4);
}

#[test]
fn warm_use_preserves_the_image_and_zero_budget_bypasses_it() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("Ring.tla"),"---- MODULE Ring ----\nEXTENDS Naturals, TLC\nASSUME PrintT(123)\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 5\n====\n").unwrap();
    fs::write(root.join("Ring.cfg"), "INIT Init NEXT Next\n").unwrap();
    let run = |budget: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .args([
                "check",
                "Ring.tla",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--json",
                "--cache-dir",
                "cache",
            ])
            .env("WARPSPEC_CODE_CACHE_MAX", budget)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["stats"]["distinct"], 5);
        assert_eq!(report["stats"]["generated"], 6);
        assert_eq!(report["prints"], serde_json::json!(["123"]));
    };
    run("0");
    assert!(!root.join("cache/v1/code").exists());
    run("128M");
    let path = fs::read_dir(root.join("cache/v1/code"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let modified = || fs::metadata(&path).unwrap().modified().unwrap();
    let before = modified();
    run("128M");
    assert_eq!(modified(), before);
    fs::File::open(&path)
        .unwrap()
        .set_modified(std::time::SystemTime::UNIX_EPOCH)
        .unwrap();
    run("128M");
    assert!(modified() >= before);
}
