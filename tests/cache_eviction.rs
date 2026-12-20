use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    fs,
    process::Command,
    time::{Duration, SystemTime},
};
use warpspec_cuda::compile::{CUBIN_CACHE_MAGIC, PTX_CACHE_HEADER};

#[test]
fn cuda_code_is_counted_pruned_and_cleaned_only_with_ownership_headers() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let key = "a".repeat(64);
    let other = "b".repeat(64);
    let body = format!("// warpspec {key}\n.version 8.0\n");
    let tag = Sha256::new()
        .chain_update(&key)
        .chain_update(&body)
        .finalize();
    let ptx = format!("{PTX_CACHE_HEADER}{body}\n// warpspec-sha256 {tag:x}\n");
    let image = b"\x7fELFbinary";
    let tag = Sha256::new()
        .chain_update(&key)
        .chain_update(image)
        .finalize();
    let cubin = [CUBIN_CACHE_MAGIC, image, &tag[..]].concat();
    let mut owned = Vec::new();
    let mut foreign = Vec::new();
    for area in ["v1/ptx", "v1/cuda"] {
        let path = root.join(area);
        fs::create_dir_all(&path).unwrap();
        for (ext, bytes, plain) in [
            ("ptx", ptx.as_bytes(), body.as_bytes()),
            ("cubin", cubin.as_slice(), image.as_slice()),
        ] {
            let file = path.join(format!("{key}.{ext}"));
            fs::write(&file, bytes).unwrap();
            owned.push(file);
            for (name, content) in [
                (format!("{other}.{ext}"), plain),
                (format!("notes.{ext}"), bytes),
                (format!("{key}.{ext}.partial"), bytes),
            ] {
                let file = path.join(name);
                fs::write(&file, content).unwrap();
                foreign.push(file);
            }
        }
    }
    let run = |args: &[&str], cap: u64| {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["cache", "--json", "--cache-dir"])
            .arg(root)
            .args(args)
            .env("WARPSPEC_CACHE_MAX", cap.to_string())
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let bytes = (ptx.len() + cubin.len()) as u64;
    let status = run(&["status"], bytes);
    assert_eq!(status["total_bytes"], bytes * 2);
    let entries = status["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 4);
    for file in &owned {
        assert!(entries.iter().any(|e| e["path"] == file.to_str().unwrap()
            && e["area"] == "code"
            && e["old"] == false));
    }
    for file in &owned[..2] {
        fs::File::options()
            .write(true)
            .open(file)
            .unwrap()
            .set_modified(SystemTime::now() - Duration::from_secs(3600))
            .unwrap();
    }
    assert_eq!(run(&["clean", "--nvrtc"], bytes)["removed_entries"], 0);
    assert_eq!(run(&["clean", "--dry-run"], bytes)["removed_entries"], 4);
    assert_eq!(run(&["prune"], bytes)["removed_bytes"], bytes);
    assert!(owned[..2].iter().all(|p| !p.exists()));
    assert!(owned[2..].iter().all(|p| p.exists()));
    assert_eq!(run(&["clean", "--code"], bytes)["removed_entries"], 2);
    assert_eq!(run(&["status"], bytes)["total_bytes"], 0);
    assert!(owned.iter().all(|p| !p.exists()));
    assert!(foreign.iter().all(|p| p.exists()));

    // 20-hex liveness/pre-upgrade files and pre-v1 ptx/cuda directories are also owned and cleaned
    let short_key = "c".repeat(20);
    let short_ptx = format!("{PTX_CACHE_HEADER}.version 8.0\n");
    let short_cubin = [CUBIN_CACHE_MAGIC, image].concat();
    let mut legacy_owned = Vec::new();
    for (area, old) in [
        ("v1/ptx", false),
        ("v1/cuda", false),
        ("ptx", true),
        ("cuda", true),
    ] {
        let path = root.join(area);
        fs::create_dir_all(&path).unwrap();
        let ptx_file = path.join(format!("{short_key}.ptx"));
        let cubin_file = path.join(format!("{short_key}.cubin"));
        fs::write(&ptx_file, &short_ptx).unwrap();
        fs::write(&cubin_file, &short_cubin).unwrap();
        legacy_owned.push((ptx_file, old));
        legacy_owned.push((cubin_file, old));
    }
    let status = run(&["status"], u64::MAX);
    let entries = status["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 8);
    for (file, old) in &legacy_owned {
        assert!(entries.iter().any(|e| e["path"] == file.to_str().unwrap()
            && e["area"] == "code"
            && e["old"] == *old));
    }
    assert_eq!(run(&["clean", "--old"], u64::MAX)["removed_entries"], 4);
    assert!(
        legacy_owned
            .iter()
            .filter(|(_, old)| *old)
            .all(|(p, _)| !p.exists())
    );
    assert!(
        legacy_owned
            .iter()
            .filter(|(_, old)| !*old)
            .all(|(p, _)| p.exists())
    );
    assert_eq!(run(&["clean", "--code"], u64::MAX)["removed_entries"], 4);
    assert!(legacy_owned.iter().all(|(p, _)| !p.exists()));
    assert!(foreign.iter().all(|p| p.exists()));
}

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

#[test]
fn prune_all_includes_old_and_nvrtc_and_obeys_shared_locks() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let nvrtc = root.join("nvrtc/12.9.86-linux-x86_64");
    fs::create_dir_all(&nvrtc).unwrap();
    fs::write(
        nvrtc.join(".warpspec-nvrtc"),
        "warpspec-tree-v1\nnvrtc 12.9.86-linux-x86_64\n",
    )
    .unwrap();
    for area in ["v1/code", "code"] {
        fs::create_dir_all(root.join(area)).unwrap();
        fs::write(
            root.join(area).join(format!("{}.wscode", "a".repeat(64))),
            "entry",
        )
        .unwrap();
    }
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "cache",
                "prune",
                "--max-bytes",
                "0",
                "--json",
                "--cache-dir",
            ])
            .arg(root)
            .args(args)
            .output()
            .unwrap()
    };
    let lock = fs::File::create(root.join("v1/cache.lock")).unwrap();
    lock.lock_shared().unwrap();
    assert_eq!(run(&["--all"]).status.code(), Some(1));
    let count = |args: &[&str]| {
        let output = run(args);
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        serde_json::from_slice::<Value>(&output.stdout).unwrap()["removed_entries"]
            .as_u64()
            .unwrap()
    };
    assert_eq!(count(&["--dry-run"]), 1);
    assert_eq!(count(&["--all", "--dry-run"]), 3);
    drop(lock);
    assert_eq!(count(&["--all"]), 3);
    assert_eq!(count(&["--all", "--dry-run"]), 0);
    assert!(!nvrtc.exists());
}

#[cfg(unix)]
#[test]
fn symlinked_areas_never_contribute_entries_or_lose_files() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().join("cache");
    let outside = dir.path().join("outside");
    fs::create_dir_all(root.join("v1")).unwrap();
    fs::create_dir_all(&outside).unwrap();
    let entry = outside.join(format!("{}.wscode", "c".repeat(64)));
    fs::write(&entry, "foreign").unwrap();
    for area in ["v1/code", "code", "v1/cuda", "v1/ptx"] {
        std::os::unix::fs::symlink(&outside, root.join(area)).unwrap();
    }
    let kernel = outside.join(format!("{}.cubin", "d".repeat(64)));
    fs::write(&kernel, b"WSCUBIN1\x7fELF").unwrap();
    for args in [
        &["status"][..],
        &["clean", "--all"],
        &["prune", "--all", "--max-bytes", "0"],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["cache", "--json", "--cache-dir"])
            .arg(&root)
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(
            report[if args[0] == "status" {
                "total_bytes"
            } else {
                "removed_entries"
            }],
            0
        );
        assert_eq!(fs::read(&entry).unwrap(), b"foreign");
        assert_eq!(fs::read(&kernel).unwrap(), b"WSCUBIN1\x7fELF");
    }
}
