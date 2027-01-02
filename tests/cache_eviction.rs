#[path = "support/harness.rs"]
mod harness;
#[path = "cache_eviction/limit.rs"]
mod limit;
#[path = "cache_eviction/older.rs"]
mod older;
#[path = "cache_eviction/ownership.rs"]
mod ownership;
#[path = "support/cache.rs"]
mod support;

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
    time::{Duration, SystemTime},
};
use warpspec_cuda::compile::{CUBIN_CACHE_MAGIC, PTX_CACHE_HEADER};

const LOCK: &str = "skills/warpspec/examples/Lock.tla";

/// The exit code and JSON report of a CPU check of `spec` with `args`, caching under `cache`
fn check_cached(spec: &str, cache: &Path, args: &[&str]) -> (Option<i32>, Value) {
    let out = harness::warpspec(&["check", spec, "--cpu", "--json", "--threads", "1"])
        .args(args)
        .arg("--cache-dir")
        .arg(cache)
        .output()
        .unwrap();
    (out.status.code(), harness::json(&out))
}

/// A cache limit of 0 keeps nothing, so a rustc check builds its runner in a directory of
/// its own and leaves neither the shared build area nor a runner entry under the cache
#[test]
fn a_zero_cache_limit_keeps_no_rustc_build_or_runner() {
    for (flag, env) in [(true, false), (false, true)] {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("cache");
        let mut cmd = harness::warpspec(&[
            "check",
            LOCK,
            "--cpu",
            "--cpu-backend",
            "rustc",
            "--json",
            "--threads",
            "1",
        ]);
        cmd.arg("--cache-dir").arg(&cache);
        if flag {
            cmd.args(["--cache-max", "0"]);
        }
        if env {
            cmd.env("WARPSPEC_CACHE_MAX", "0");
        }
        let out = cmd.output().unwrap();
        let v = harness::json(&out);
        assert_eq!(out.status.code(), Some(0), "flag {flag}: {v}");
        assert_eq!(v["cpu_backend"], "rustc", "{v}");
        assert_eq!(v["stats"]["distinct"], 20, "{v}");
        assert!(v["cache"].is_null(), "{v}");
        for area in ["v1/targets", "v1/models"] {
            assert!(
                !cache.join(area).exists(),
                "flag {flag}: {area} was written"
            );
        }
    }
}

/// A cache limit of 0 keeps no JIT code either: no image is written, so every check compiles
/// its own, and none names an entry a later check could read
#[test]
fn a_zero_cache_limit_keeps_no_jit_code() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    for attempt in 0..2 {
        let (code, v) = check_cached(LOCK, &cache, &["--cpu-backend", "jit", "--cache-max", "0"]);
        assert_eq!(code, Some(0), "{attempt}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{v}");
        assert_eq!(v["stats"]["distinct"], 20, "{v}");
        assert_eq!(v["stats"]["generated"], 49, "{v}");
        assert!(v["cache"].is_null(), "{attempt}: {v}");
        assert!(!cache.join("v1/code").exists(), "{attempt}");
    }
}

/// Two cold rustc checks of one model race for its cache entry: one builds and stamps the
/// runner, the other waits on the build and runs that runner rather than replace it. A runner
/// whose bytes its stamp does not name is built again rather than run
#[test]
fn racing_cold_rustc_checks_share_one_runner_and_a_damaged_one_is_rebuilt() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    let spawn = || {
        harness::warpspec(&[
            "check",
            LOCK,
            "--cpu",
            "--cpu-backend",
            "rustc",
            "--json",
            "--threads",
            "1",
        ])
        .arg("--cache-dir")
        .arg(&cache)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap()
    };
    let racers = [spawn(), spawn()];
    let reports: Vec<Value> = racers
        .into_iter()
        .map(|child| {
            let out = child.wait_with_output().unwrap();
            let v = harness::json(&out);
            assert_eq!(out.status.code(), Some(0), "{v}");
            assert_eq!(v["cpu_backend"], "rustc", "{v}");
            assert_eq!(v["stats"]["distinct"], 20, "{v}");
            assert_eq!(v["stats"]["generated"], 49, "{v}");
            v
        })
        .collect();
    let mut hits: Vec<bool> = reports
        .iter()
        .map(|v| v["cache"]["hit"].as_bool().expect("a cache entry"))
        .collect();
    hits.sort();
    assert_eq!(hits, [false, true], "{reports:?}");
    assert_eq!(reports[0]["cache"]["key"], reports[1]["cache"]["key"]);
    assert_eq!(reports[0]["cache"]["dir"], reports[1]["cache"]["dir"]);
    let entry = Path::new(reports[0]["cache"]["dir"].as_str().unwrap());
    assert_eq!(
        fs::read_to_string(entry.join(".warpspec-model")).unwrap(),
        format!(
            "warpspec-model\n{}\n",
            reports[0]["cache"]["key"].as_str().unwrap()
        )
    );
    let stamp = fs::read_to_string(entry.join(".warpspec-runner")).unwrap();
    assert!(stamp.starts_with("warpspec-runner\n"), "{stamp}");
    let (code, warm) = check_cached(LOCK, &cache, &["--cpu-backend", "rustc"]);
    assert_eq!(code, Some(0), "{warm}");
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(warm["cache"]["dir"], reports[0]["cache"]["dir"]);
    assert_eq!(
        fs::read_to_string(entry.join(".warpspec-runner")).unwrap(),
        stamp
    );
    let exe = entry.join(format!("runner{}", std::env::consts::EXE_SUFFIX));
    let bytes = fs::read(&exe).unwrap();
    fs::write(&exe, &bytes[..bytes.len() / 2]).unwrap();
    let (code, rebuilt) = check_cached(LOCK, &cache, &["--cpu-backend", "rustc"]);
    assert_eq!(code, Some(0), "{rebuilt}");
    assert_eq!(rebuilt["cache"]["hit"], false, "{rebuilt}");
    assert_eq!(rebuilt["stats"]["distinct"], 20, "{rebuilt}");
    // linkers that timestamp their output give the new runner other bytes, so the check that its
    // stamp names them is a later check taking it from the cache
    let (code, kept) = check_cached(LOCK, &cache, &["--cpu-backend", "rustc"]);
    assert_eq!(code, Some(0), "{kept}");
    assert_eq!(kept["cache"]["hit"], true, "{kept}");
    assert_eq!(kept["cache"]["dir"], reports[0]["cache"]["dir"]);
    assert_eq!(kept["stats"]["distinct"], 20, "{kept}");
}

/// Only an answer names the cache entry its code came from: a check stopped after the JIT
/// ran its search, cold or from the cache, reports none
#[test]
fn a_stop_after_the_jit_ran_reports_no_cache_entry() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Seeded.tla");
    fs::write(
        &spec,
        r#"---- MODULE Seeded ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Post == TLCGet("config").seed >= 0
====
"#,
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let spec = spec.to_str().unwrap();
    let cache = dir.path().join("cache");
    for attempt in 0..2 {
        let (code, stopped) = check_cached(spec, &cache, &["--cpu-backend", "jit"]);
        assert_eq!(code, Some(1), "{attempt}: {stopped}");
        assert_eq!(stopped["result"], "stopped", "{stopped}");
        assert_eq!(stopped["error"]["reason"], "unsupported", "{stopped}");
        assert_eq!(stopped["cpu_backend"], "jit", "{stopped}");
        assert!(stopped["cache"].is_null(), "{attempt}: {stopped}");
        // the JIT wrote its code on the first run and read it on the second
        let images = fs::read_dir(cache.join("v1/code")).unwrap().count();
        assert_eq!(images, 1, "{attempt}");
    }
    // an answer from that cache names its entry
    let (code, ok) = check_cached(LOCK, &cache, &["--cpu-backend", "jit"]);
    assert_eq!(code, Some(0), "{ok}");
    assert_eq!(ok["cache"]["hit"], false, "{ok}");
    let (code, ok) = check_cached(LOCK, &cache, &["--cpu-backend", "jit"]);
    assert_eq!(code, Some(0), "{ok}");
    assert_eq!(ok["cache"]["hit"], true, "{ok}");
}

/// Cleanup leaves a runner some check still runs, whatever selects it, and removes the unused
/// one beside it. Once the check lets go, the same command removes the runner it kept
#[test]
fn a_leased_runner_outlives_cleanup_and_its_unleased_neighbor_does_not() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let entry = |digit: &str| {
        let name = digit.repeat(64);
        let dir = root.join("v1/models").join(&name);
        fs::create_dir_all(&dir).unwrap();
        fs::write(
            dir.join(".warpspec-model"),
            format!("warpspec-model\n{name}\n"),
        )
        .unwrap();
        fs::write(dir.join("runner"), "program").unwrap();
        dir
    };
    let run = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["cache", "--json", "--cache-dir"])
            .arg(root)
            .args(args)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let report = serde_json::from_slice::<Value>(&output.stdout).unwrap();
        (
            report["removed_count"].as_u64().unwrap(),
            report["leased_count"].as_u64().unwrap(),
        )
    };
    let leased = entry("a");
    let lease = fs::File::create(leased.join(".warpspec-lease")).unwrap();
    lease.lock_shared().unwrap();
    for command in [
        &["clean", "--models"][..],
        &["clean", "--all"],
        &["prune", "--max-bytes", "0"],
        &["prune", "--max-age", "0"],
    ] {
        let unleased = entry("b");
        assert_eq!(run(command), (1, 1), "{command:?}");
        assert!(!unleased.exists(), "{command:?}");
        assert_eq!(
            fs::read_to_string(leased.join("runner")).unwrap(),
            "program",
            "{command:?}"
        );
    }
    drop(lease);
    assert_eq!(run(&["prune", "--max-bytes", "0"]), (1, 0));
    assert!(!leased.exists());
}

/// A file a killed check had staged is never read as an entry, and cleanup removes it. A
/// staged name that is not one of warpspec's stays
#[test]
fn an_abandoned_staged_image_is_never_used_and_is_reclaimed() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let code = root.join("v1/code");
    let images = || {
        fs::read_dir(&code)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .filter(|name| name.ends_with(".wscode"))
            .collect::<Vec<_>>()
    };
    let (exit, cold) = check_cached(LOCK, root, &["--cpu-backend", "jit"]);
    assert_eq!(exit, Some(0), "{cold}");
    let image = match images().as_slice() {
        [image] => image.clone(),
        other => panic!("{other:?}"),
    };
    let staged = code.join(format!("{image}.partial-1-0"));
    let foreign = code.join("notes.partial-1-0");
    fs::rename(code.join(&image), &staged).unwrap();
    fs::write(&foreign, "mine").unwrap();

    let (exit, again) = check_cached(LOCK, root, &["--cpu-backend", "jit"]);
    assert_eq!(exit, Some(0), "{again}");
    assert_eq!(again["cache"]["hit"], false, "{again}");
    assert_eq!(again["stats"]["distinct"], 20, "{again}");
    assert_eq!(images(), [image]);

    let out = harness::warpspec(&["cache", "prune", "--max-bytes", "1G", "--json"])
        .arg("--cache-dir")
        .arg(root)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(!staged.exists());
    assert_eq!(fs::read_to_string(&foreign).unwrap(), "mine");
    let (exit, warm) = check_cached(LOCK, root, &["--cpu-backend", "jit"]);
    assert_eq!(exit, Some(0), "{warm}");
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
}

/// The file a `cache status` entry names. Compared as a path, since Windows takes either separator
fn entry_path(entry: &Value) -> &Path {
    Path::new(entry["path"].as_str().expect("a path"))
}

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
    let kernels = |status: &Value| {
        let mut entries = status["entry_list"].as_array().unwrap().clone();
        entries.retain(|e| e["area"] == "kernels");
        entries
    };
    let bytes = (ptx.len() + cubin.len()) as u64;
    let status = run(&["status"], bytes);
    assert_eq!(status["managed_bytes"], bytes * 2);
    let entries = kernels(&status);
    assert_eq!(entries.len(), 4);
    for file in &owned {
        assert!(entries.iter().any(|e| entry_path(e) == file.as_path()
            && e["bytes"] == fs::metadata(file).unwrap().len()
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
    assert_eq!(run(&["clean", "--nvrtc"], bytes)["removed_count"], 0);
    assert_eq!(run(&["clean", "--dry-run"], bytes)["removed_count"], 4);
    assert_eq!(run(&["prune"], bytes)["freed_bytes"], bytes);
    assert!(owned[..2].iter().all(|p| !p.exists()));
    assert!(owned[2..].iter().all(|p| p.exists()));
    assert_eq!(run(&["clean", "--code"], bytes)["removed_count"], 2);
    assert_eq!(run(&["status"], bytes)["managed_bytes"], 0);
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
    let entries = kernels(&status);
    assert_eq!(entries.len(), 8);
    for (file, old) in &legacy_owned {
        assert!(entries.iter().any(|e| entry_path(e) == file.as_path()
            && e["bytes"] == fs::metadata(file).unwrap().len()
            && e["old"] == *old));
    }
    assert_eq!(run(&["clean", "--old"], u64::MAX)["removed_count"], 4);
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
    assert_eq!(run(&["clean", "--code"], u64::MAX)["removed_count"], 4);
    assert!(legacy_owned.iter().all(|(p, _)| !p.exists()));
    assert!(foreign.iter().all(|p| p.exists()));
}

#[test]
fn age_size_and_scope_preserve_unmanaged_files() {
    let cache = support::Cache::new();
    let named = |digit: &str| format!("v1/code/{}.wscode", digit.repeat(64));
    let old = cache.put(&named("a"), support::image());
    let new = cache.put(&named("b"), support::image());
    let size = support::image().len();
    // the name of an image does not make one, nor does its place
    let foreign = [
        cache.put(&named("c"), "1234"),
        cache.put("v1/code/notes", "1234"),
    ];
    let day = Duration::from_secs(86_400);
    support::age(&old, 2 * day);
    support::age(&foreign[0], 2 * day);
    let run = |args: &[&str]| cache.ok(args);
    assert_eq!(run(&["status"])["managed_bytes"], 2 * size);
    assert_eq!(run(&["status"])["total_bytes"], 2 * size + 8);
    assert_eq!(
        run(&["prune", "--max-age", "1", "--dry-run"])["removed_count"],
        1
    );
    assert!(old.exists());
    assert_eq!(
        run(&["prune", "--max-bytes", &size.to_string()])["freed_bytes"],
        size
    );
    assert!(!old.exists() && new.exists());
    assert_eq!(run(&["clean", "--models"])["removed_count"], 0);
    assert_eq!(run(&["clean", "--code"])["removed_count"], 1);
    assert!(!new.exists());
    for file in foreign {
        assert_eq!(fs::read(file).unwrap(), b"1234");
    }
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
            support::image(),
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
        serde_json::from_slice::<Value>(&output.stdout).unwrap()["removed_count"]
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
    fs::write(&entry, support::image()).unwrap();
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
                "managed_bytes"
            } else {
                "removed_count"
            }],
            0
        );
        assert_eq!(fs::read(&entry).unwrap(), support::image());
        assert_eq!(fs::read(&kernel).unwrap(), b"WSCUBIN1\x7fELF");
    }
}

#[test]
fn the_default_automatic_limit_leaves_shared_builds_out_of_the_image_budget() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let name = support::build_hash();
    let target = root.join("v1/targets").join(&name);
    fs::create_dir_all(&target).unwrap();
    let marker = format!("warpspec-host-target\n{name}\n");
    fs::write(target.join(".warpspec-target"), &marker).unwrap();
    let deps = target.join("target/release/deps");
    fs::create_dir_all(&deps).unwrap();
    fs::File::create(deps.join("libserde-1a2b.rlib"))
        .unwrap()
        .set_len(129 << 20)
        .unwrap();
    for hit in [false, true] {
        let (exit, report) = check_cached(LOCK, root, &["--cpu-backend", "jit"]);
        assert_eq!(exit, Some(0), "{report}");
        assert_eq!(report["stats"]["distinct"], 20);
        assert_eq!(report["stats"]["generated"], 49);
        assert_eq!(report["cache"]["hit"], hit);
    }
    let cache = |args: &[&str]| {
        let out = harness::warpspec(&["cache", "--json", "--cache-dir"])
            .arg(root)
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        harness::json(&out)
    };
    let status = cache(&["status"]);
    let bytes = (129 << 20) + marker.len();
    assert!(
        status["entry_list"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["area"] == "build" && e["bytes"] == bytes && e["old"] == false)
    );
    assert_eq!(
        cache(&["prune", "--target", "--max-bytes", "0"])["freed_bytes"],
        bytes
    );
    assert!(!target.exists());
}

/// A code-cache limit strictly between the `.wscode` image size `S` and `S + M` (`.wscode` plus
/// `.wsmeta`) drops optional `.wsmeta` while preserving the `.wscode` image so the next check
/// still gets a native image hit instead of wiping both files
#[test]
fn tight_code_cache_limit_drops_wsmeta_and_preserves_wscode() {
    let dir = tempfile::tempdir().unwrap();
    let probe_cache = dir.path().join("probe");
    let (code, probe) = check_cached(LOCK, &probe_cache, &["--cpu-backend", "jit"]);
    assert_eq!(code, Some(0), "{probe}");
    let key = probe["cache"]["key"].as_str().expect("cache key");
    let wscode_size = fs::metadata(probe_cache.join(format!("v1/code/{key}.wscode")))
        .expect("wscode written")
        .len();
    let wsmeta_size = fs::metadata(probe_cache.join(format!("v1/meta/{key}.wsmeta")))
        .expect("wsmeta written")
        .len();
    assert!(wscode_size > 0 && wsmeta_size > 1);
    let tight_limit = wscode_size + wsmeta_size / 2;
    assert!(tight_limit >= wscode_size && tight_limit < wscode_size + wsmeta_size);

    let tight_cache = dir.path().join("tight");
    let run_tight = || {
        let out = harness::warpspec(&[
            "check",
            LOCK,
            "--cpu",
            "--cpu-backend",
            "jit",
            "--json",
            "--threads",
            "1",
        ])
        .arg("--cache-dir")
        .arg(&tight_cache)
        .env("WARPSPEC_CODE_CACHE_MAX", tight_limit.to_string())
        .output()
        .unwrap();
        (out.status.code(), harness::json(&out))
    };

    let (cold_code, cold) = run_tight();
    assert_eq!(cold_code, Some(0), "{cold}");
    assert_eq!(cold["cache"]["hit"], false, "{cold}");
    assert!(
        tight_cache.join(format!("v1/code/{key}.wscode")).is_file(),
        "tight budget must preserve .wscode"
    );
    assert!(
        !tight_cache.join(format!("v1/meta/{key}.wsmeta")).exists(),
        "tight budget must drop optional .wsmeta to fit under limit"
    );

    let (warm_code, warm) = run_tight();
    assert_eq!(warm_code, Some(0), "{warm}");
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert!(
        tight_cache.join(format!("v1/code/{key}.wscode")).is_file(),
        ".wscode must still survive after warm reuse under tight budget"
    );
    assert!(
        !tight_cache.join(format!("v1/meta/{key}.wsmeta")).exists(),
        "optional .wsmeta stays dropped under tight budget"
    );
}

/// When the total cache budget is near its limit, stale older model entries are evicted before
/// a freshly written `.wscode`/`.wsmeta` pair so both the fresh image and its metadata survive
#[test]
fn stale_models_evict_before_fresh_wscode_and_wsmeta_pair() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // seed an older stamped model directory in v1/models/
    let old_key = "f".repeat(64);
    let old_model = root.join("v1/models").join(&old_key);
    fs::create_dir_all(&old_model).unwrap();
    let marker = format!("warpspec-model\n{old_key}\n");
    fs::write(old_model.join(".warpspec-model"), &marker).unwrap();
    let payload_path = old_model.join("runner");
    fs::write(&payload_path, vec![0u8; 256 * 1024]).unwrap();
    let stale_time = SystemTime::now() - Duration::from_secs(3600);
    let times = fs::FileTimes::new().set_modified(stale_time);
    for path in [old_model.join(".warpspec-model"), payload_path] {
        fs::File::options()
            .write(true)
            .open(&path)
            .unwrap()
            .set_times(times)
            .unwrap();
    }

    // run a JIT check with a total budget larger than the fresh pair but smaller than
    // old_model + fresh pair
    let out = harness::warpspec(&[
        "check",
        LOCK,
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
        "--threads",
        "1",
    ])
    .arg("--cache-dir")
    .arg(root)
    .args(["--cache-max", "200K"])
    .output()
    .unwrap();
    assert_eq!(out.status.code(), Some(0), "{}", harness::stdout(&out));
    let report = harness::json(&out);
    let key = report["cache"]["key"].as_str().expect("cache key");
    assert!(!old_model.exists(), "stale old model must be evicted first");
    assert!(
        root.join(format!("v1/code/{key}.wscode")).is_file(),
        "fresh .wscode must survive"
    );
    assert!(
        root.join(format!("v1/meta/{key}.wsmeta")).is_file(),
        "fresh .wsmeta must survive when evicting stale models brings total within budget"
    );
}

/// Optional `.wswarm` entries are cleaned up when orphaned or when their paired `.wscode` is
/// evicted under cache pruning
#[test]
fn warm_startup_entry_evicts_when_orphaned_and_with_paired_code() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");

    let (code, report) = check_cached(LOCK, &cache, &["--cpu-backend", "jit"]);
    assert_eq!(code, Some(0), "{report}");
    let key = report["cache"]["key"].as_str().expect("cache key");
    let code_path = cache.join(format!("v1/code/{key}.wscode"));
    assert!(code_path.is_file(), "expected .wscode entry");
    let warm_dir = cache.join("v1/warm");
    let warms: Vec<_> = fs::read_dir(&warm_dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(warms.len(), 1, "expected one .wswarm entry: {warms:?}");

    // Seed an orphan .wswarm pointing to a missing .wscode key; pruning removes it while keeping
    // the live pair
    let orphan = warm_dir.join(format!("{}.wswarm", "0".repeat(64)));
    let mut header = Vec::with_capacity(136);
    header.extend_from_slice(b"WSWARM\0\n");
    header.extend_from_slice(&"0".repeat(64).into_bytes());
    header.extend_from_slice(&"a".repeat(64).into_bytes());
    fs::write(&orphan, &header).unwrap();
    let pair_bytes = fs::metadata(&code_path).unwrap().len()
        + fs::metadata(cache.join(format!("v1/meta/{key}.wsmeta")))
            .unwrap()
            .len()
        + fs::metadata(&warms[0]).unwrap().len();
    let prune = harness::warpspec(&[
        "cache",
        "prune",
        "--cache-dir",
        cache.to_str().unwrap(),
        "--max-bytes",
        &pair_bytes.to_string(),
    ])
    .output()
    .unwrap();
    assert!(prune.status.success(), "{prune:?}");
    assert!(!orphan.exists(), "orphan .wswarm must evict first");
    assert!(code_path.is_file(), "paired .wscode must survive");

    // Pruning to 1 byte evicts both .wscode and its paired .wswarm
    let wipe = harness::warpspec(&[
        "cache",
        "prune",
        "--cache-dir",
        cache.to_str().unwrap(),
        "--max-bytes",
        "1",
    ])
    .output()
    .unwrap();
    assert!(wipe.status.success(), "{wipe:?}");
    assert!(!code_path.exists(), "pruned .wscode must be removed");
    assert!(
        !warms[0].exists(),
        "paired .wswarm must be evicted alongside .wscode"
    );
}

/// `WARPSPEC_CODE_CACHE_MAX` counts and trims `.wswarm` files alongside `.wscode` and `.wsmeta`,
/// evicting orphan `.wswarm` files first and keeping total code-area bytes within the budget
#[test]
fn code_cache_limit_bounds_warm_startup_entries_and_cleans_orphans() {
    let dir = tempfile::tempdir().unwrap();
    let probe_cache = dir.path().join("probe");
    let (code, probe) = check_cached(LOCK, &probe_cache, &["--cpu-backend", "jit"]);
    assert_eq!(code, Some(0), "{probe}");
    let key = probe["cache"]["key"].as_str().expect("cache key");
    let wscode_size = fs::metadata(probe_cache.join(format!("v1/code/{key}.wscode")))
        .expect("wscode written")
        .len();
    let wsmeta_size = fs::metadata(probe_cache.join(format!("v1/meta/{key}.wsmeta")))
        .expect("wsmeta written")
        .len();
    let warm_entry = fs::read_dir(probe_cache.join("v1/warm"))
        .unwrap()
        .next()
        .expect("wswarm written")
        .unwrap()
        .path();
    let wswarm_size = fs::metadata(&warm_entry).unwrap().len();
    assert!(wscode_size > 0 && wsmeta_size > 0 && wswarm_size > 0);

    // Budget fits .wscode + .wsmeta but NOT .wswarm: automatic trim under WARPSPEC_CODE_CACHE_MAX
    // must drop the orphan and optional .wswarm while preserving .wscode and .wsmeta
    let budget = wscode_size + wsmeta_size + wswarm_size / 2;
    let bounded_cache = dir.path().join("bounded");
    let warm_dir = bounded_cache.join("v1/warm");
    fs::create_dir_all(&warm_dir).unwrap();
    let orphan = warm_dir.join(format!("{}.wswarm", "0".repeat(64)));
    let mut header = Vec::with_capacity(136);
    header.extend_from_slice(b"WSWARM\0\n");
    header.extend_from_slice(&"0".repeat(64).into_bytes());
    header.extend_from_slice(&"b".repeat(64).into_bytes());
    fs::write(&orphan, &header).unwrap();

    let out = harness::warpspec(&[
        "check",
        LOCK,
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
        "--threads",
        "1",
    ])
    .arg("--cache-dir")
    .arg(&bounded_cache)
    .env("WARPSPEC_CODE_CACHE_MAX", budget.to_string())
    .output()
    .unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");

    assert!(
        !orphan.exists(),
        "WARPSPEC_CODE_CACHE_MAX trim must evict orphan .wswarm"
    );
    assert!(
        bounded_cache
            .join(format!("v1/code/{key}.wscode"))
            .is_file(),
        "live .wscode must survive within budget"
    );
    assert!(
        bounded_cache
            .join(format!("v1/meta/{key}.wsmeta"))
            .is_file(),
        "live .wsmeta must survive when budget covers .wscode + .wsmeta"
    );
    let remaining_warm: Vec<_> = fs::read_dir(&warm_dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert!(
        remaining_warm.is_empty(),
        "WARPSPEC_CODE_CACHE_MAX trim must evict .wswarm to stay within budget: {remaining_warm:?}"
    );
}
