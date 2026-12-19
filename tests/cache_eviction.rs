use serde_json::Value;
use std::{
    fs,
    process::Command,
    time::{Duration, SystemTime},
};

#[test]
fn age_size_and_scope_preserve_unmanaged_files() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let run = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["cache", "--cache-dir"])
            .arg(root)
            .arg("--json")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        serde_json::from_slice::<Value>(&output.stdout).unwrap()
    };
    let code = root.join("v1/code");
    fs::create_dir_all(&code).unwrap();
    let old = code.join(format!("{}.wscode", "a".repeat(64)));
    let new = code.join(format!("{}.wscode", "b".repeat(64)));
    let foreign = code.join("notes");
    for file in [&old, &new, &foreign] {
        fs::write(file, "1234").unwrap()
    }
    fs::File::open(&old)
        .unwrap()
        .set_modified(SystemTime::now() - Duration::from_secs(172800))
        .unwrap();
    assert_eq!(run(&["status"])["total_bytes"], 8);
    assert_eq!(
        run(&["prune", "--max-age", "1", "--dry-run"])["removed_entries"],
        1
    );
    assert!(old.exists());
    assert_eq!(run(&["prune", "--max-bytes", "4"])["removed_bytes"], 4);
    assert!(!old.exists() && new.exists());
    assert_eq!(run(&["clean", "--models"])["removed_entries"], 0);
    assert_eq!(run(&["clean", "--code"])["removed_entries"], 1);
    assert!(!new.exists() && foreign.exists());
}

#[test]
fn areas_require_ownership_and_clean_respects_the_layout_lock() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let name = "a".repeat(20);
    let model = root.join("v1/models").join(&name);
    let foreign = root.join("v1/models").join("b".repeat(20));
    let target = root.join("v1/targets").join("c".repeat(16));
    let legacy = root.join("models").join(&name);
    let nvrtc = root.join("nvrtc/12.9.86-linux-x86_64");
    for p in [&model, &target, &legacy, &foreign, &nvrtc] {
        fs::create_dir_all(p).unwrap();
    }
    for p in [&model, &legacy] {
        fs::write(
            p.join(".warpspec-model"),
            format!("warpspec-model\n{name}\n"),
        )
        .unwrap()
    }
    fs::write(
        target.join(".warpspec-target"),
        format!("warpspec-host-target\n{}\n", "c".repeat(16)),
    )
    .unwrap();
    fs::write(
        nvrtc.join(".warpspec-nvrtc"),
        "warpspec-tree-v1\nnvrtc 12.9.86-linux-x86_64\n",
    )
    .unwrap();
    let clean = |scope: &str| {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["cache", "clean", scope, "--cache-dir"])
            .arg(root)
            .output()
            .unwrap()
            .status
            .code()
    };
    let lock = fs::File::create(root.join("v1/cache.lock")).unwrap();
    lock.lock().unwrap();
    assert_eq!(clean("--all"), Some(1));
    drop(lock);
    assert_eq!(clean("--old"), Some(0));
    assert!(!legacy.exists() && model.exists());
    assert_eq!(clean("--target"), Some(0));
    assert!(!target.exists() && model.exists());
    assert_eq!(clean("--models"), Some(0));
    assert!(!model.exists() && nvrtc.exists());
    assert_eq!(clean("--all"), Some(0));
    assert!(!nvrtc.exists() && foreign.exists());
}
