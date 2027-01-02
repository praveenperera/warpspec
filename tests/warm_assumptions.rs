use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::{Duration, SystemTime},
};

const SETTLED_MAGIC: &[u8] = b"WSSETT\0\n";

fn write_spec(dir: &Path, name: &str, tla: &str, cfg: &str) -> (PathBuf, PathBuf) {
    let tla_path = dir.join(format!("{name}.tla"));
    let cfg_path = dir.join(format!("{name}.cfg"));
    fs::write(&tla_path, tla).unwrap();
    fs::write(&cfg_path, cfg).unwrap();
    (tla_path, cfg_path)
}

fn warpspec_cmd(root: &Path, cache: Option<&Path>, args: &[&str], env: &[(&str, &str)]) -> Command {
    let bin = std::env::var_os("WARPSPEC_TEST_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_BIN_EXE_warpspec")));
    let mut cmd = Command::new(bin);
    cmd.current_dir(root)
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("XDG_CACHE_HOME")
        .env("CUDA_VISIBLE_DEVICES", "")
        .env("WARPSPEC_NO_GPU", "1");
    if let Some(dir) = cache {
        match args.first().copied() {
            Some("check") => {
                cmd.arg("check")
                    .arg("--cache-dir")
                    .arg(dir)
                    .args(&args[1..]);
            }
            Some("cache") if args.len() >= 2 => {
                cmd.args(&args[..2])
                    .arg("--cache-dir")
                    .arg(dir)
                    .args(&args[2..]);
            }
            _ => {
                cmd.env("WARPSPEC_CACHE_DIR", dir).args(args);
            }
        }
    } else {
        cmd.args(args);
    }
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd
}

fn run_json(
    root: &Path,
    cache: Option<&Path>,
    args: &[&str],
    env: &[(&str, &str)],
) -> (i32, Value) {
    let mut cmd = warpspec_cmd(root, cache, args, env);
    let output = cmd.output().unwrap();
    let code = output.status.code().expect("process exit code");
    let json: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON ({e})\ncode={code}\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    (code, json)
}

fn run_raw(root: &Path, cache: Option<&Path>, args: &[&str], env: &[(&str, &str)]) -> Output {
    let mut cmd = warpspec_cmd(root, cache, args, env);
    cmd.output().unwrap()
}

fn warm_entries(cache: &Path) -> Vec<PathBuf> {
    let dir = cache.join("v1/warm");
    let Ok(rd) = fs::read_dir(&dir) else {
        return Vec::new();
    };
    let mut files: Vec<PathBuf> = rd
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("wswarm"))
        .collect();
    files.sort();
    files
}

fn without_timings(mut value: Value) -> Value {
    if let Some(obj) = value.as_object_mut() {
        obj.remove("timings");
    }
    value
}

fn backdate(path: &Path, secs_ago: u64) -> SystemTime {
    let target = SystemTime::now() - Duration::from_secs(secs_ago);
    let file = fs::OpenOptions::new().write(true).open(path).unwrap();
    file.set_modified(target).unwrap();
    fs::metadata(path).unwrap().modified().unwrap()
}

#[test]
fn pure_assume_only_hits_warm_cache_with_identical_json_report() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");
    let spec = "---- MODULE PureAssume ----\nEXTENDS Naturals, FiniteSets\nASSUME Cardinality({s \\in SUBSET (1..10) : Cardinality(s) = 5}) = 252\n====\n";
    let (tla, cfg) = write_spec(tmp.path(), "PureAssume", spec, "");

    let (code1, json1) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code1, 0, "first run must pass: {json1}");
    assert_eq!(json1["result"], "ok");
    assert_eq!(json1["stats"]["generated"], 0);
    assert_eq!(json1["stats"]["distinct"], 0);
    assert_eq!(json1["stats"]["depth"], 0);

    let entries = warm_entries(&cache);
    assert_eq!(
        entries.len(),
        1,
        "pure ASSUME-only check must write one warm entry"
    );
    let head = fs::read(&entries[0]).unwrap();
    assert!(
        head.starts_with(SETTLED_MAGIC),
        "warm entry must use settled frame header"
    );

    let old_mtime = backdate(&entries[0], 7200);

    let (code2, json2) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code2, 0, "warm run must pass: {json2}");
    assert_eq!(
        without_timings(json1.clone()),
        without_timings(json2.clone()),
        "warm JSON report must match cold report apart from timings"
    );
    assert_eq!(warm_entries(&cache).len(), 1);

    let new_mtime = fs::metadata(&entries[0]).unwrap().modified().unwrap();
    assert!(
        new_mtime > old_mtime,
        "warm cache hit must touch stale warm entry"
    );
    let t1 = json1["timings"]["total_s"].as_f64().unwrap();
    let t2 = json2["timings"]["total_s"].as_f64().unwrap();
    assert!(
        t2 < t1,
        "warm run ({t2:.4}s) should be faster than cold evaluation ({t1:.4}s)"
    );
}

#[test]
fn pure_assume_only_tlc_subcommand_hits_warm_cache() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");
    let spec = "---- MODULE PureTlc ----\nEXTENDS Naturals\nASSUME 2 + 2 = 4\n====\n";
    let (tla, cfg) = write_spec(tmp.path(), "PureTlc", spec, "");

    let out1 = run_raw(
        tmp.path(),
        Some(&cache),
        &[
            "tlc",
            "-config",
            cfg.to_str().unwrap(),
            tla.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(out1.status.code(), Some(0));
    let entries = warm_entries(&cache);
    assert_eq!(entries.len(), 1);
    let old_mtime = backdate(&entries[0], 7200);

    let out2 = run_raw(
        tmp.path(),
        Some(&cache),
        &[
            "tlc",
            "-config",
            cfg.to_str().unwrap(),
            tla.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(out2.status.code(), Some(0));
    assert_eq!(
        fs::metadata(&entries[0]).unwrap().modified().unwrap() > old_mtime,
        true,
        "warpspec tlc second run must hit warm cache"
    );
}

#[test]
fn changed_root_module_recomputes() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");
    let (tla, cfg) = write_spec(
        tmp.path(),
        "RootEdit",
        "---- MODULE RootEdit ----\nEXTENDS Naturals\nASSUME 1 + 1 = 2\n====\n",
        "",
    );

    let (code1, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code1, 0);
    assert_eq!(warm_entries(&cache).len(), 1);

    fs::write(
        &tla,
        "---- MODULE RootEdit ----\nEXTENDS Naturals\nASSUME 1 + 1 = 3\n====\n",
    )
    .unwrap();

    let (code2, json2) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code2, 10, "edited failing ASSUME must recompute: {json2}");
    assert_eq!(json2["result"], "error");
}

#[test]
fn changed_extended_module_recomputes() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");
    let helper = tmp.path().join("HelperExt.tla");
    fs::write(&helper, "---- MODULE HelperExt ----\nVal == 1\n====\n").unwrap();
    let (tla, cfg) = write_spec(
        tmp.path(),
        "MainExt",
        "---- MODULE MainExt ----\nEXTENDS HelperExt\nASSUME Val = 1\n====\n",
        "",
    );

    let (code1, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code1, 0);
    assert_eq!(warm_entries(&cache).len(), 1);

    fs::write(&helper, "---- MODULE HelperExt ----\nVal == 2\n====\n").unwrap();

    let (code2, json2) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        code2, 10,
        "edited EXTENDS module must invalidate cache: {json2}"
    );
    assert_eq!(json2["result"], "error");
}

#[test]
fn changed_instanced_module_recomputes() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");
    let helper = tmp.path().join("HelperInst.tla");
    fs::write(&helper, "---- MODULE HelperInst ----\nVal == 1\n====\n").unwrap();
    let (tla, cfg) = write_spec(
        tmp.path(),
        "MainInst",
        "---- MODULE MainInst ----\nI == INSTANCE HelperInst\nASSUME I!Val = 1\n====\n",
        "",
    );

    let (code1, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code1, 0);
    assert_eq!(warm_entries(&cache).len(), 1);

    fs::write(&helper, "---- MODULE HelperInst ----\nVal == 2\n====\n").unwrap();

    let (code2, json2) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        code2, 10,
        "edited INSTANCE module must invalidate cache: {json2}"
    );
    assert_eq!(json2["result"], "error");
}

#[test]
fn appearing_shadow_module_recomputes() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");
    let (tla, cfg) = write_spec(
        tmp.path(),
        "ShadowCheck",
        "---- MODULE ShadowCheck ----\nEXTENDS Naturals\nASSUME 1 + 1 = 2\n====\n",
        "",
    );

    let (code1, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code1, 0);
    assert_eq!(warm_entries(&cache).len(), 1);

    fs::write(
        tmp.path().join("Naturals.tla"),
        "---- MODULE Naturals ----\nLOCAL X == 1\n====\n",
    )
    .unwrap();

    let (code2, json2) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        code2, 150,
        "appearing local standard-module shadow must invalidate cache and fail parsing like TLC: {json2}"
    );
    assert_eq!(json2["result"], "stopped");
}

#[test]
fn changed_cfg_recomputes() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");
    let (tla, cfg) = write_spec(
        tmp.path(),
        "CfgEdit",
        "---- MODULE CfgEdit ----\nCONSTANT N\nASSUME N = 1\n====\n",
        "CONSTANT N = 1\n",
    );

    let (code1, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code1, 0);
    assert_eq!(warm_entries(&cache).len(), 1);

    fs::write(&cfg, "CONSTANT N = 2\n").unwrap();

    let (code2, json2) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code2, 10, "edited cfg must invalidate cache: {json2}");
    assert_eq!(json2["result"], "error");
}

#[test]
fn tampered_or_other_version_frame_recomputes() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");
    let (tla, cfg) = write_spec(
        tmp.path(),
        "FrameCheck",
        "---- MODULE FrameCheck ----\nASSUME TRUE\n====\n",
        "",
    );

    let (code1, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code1, 0);
    let entries = warm_entries(&cache);
    assert_eq!(entries.len(), 1);

    // Flip the format version byte in the frame header.
    let mut bytes = fs::read(&entries[0]).unwrap();
    bytes[8] ^= 0xff;
    fs::write(&entries[0], &bytes).unwrap();

    let (code2, json2) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        code2, 0,
        "corrupt/other-version entry must recompute: {json2}"
    );
    let refreshed = fs::read(&entries[0]).unwrap();
    assert_eq!(&refreshed[..8], SETTLED_MAGIC);
    assert_eq!(refreshed[8..12], 1u32.to_le_bytes());
}

#[test]
fn changed_backend_never_reuses_entry() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");
    let (tla, cfg) = write_spec(
        tmp.path(),
        "BackendCheck",
        "---- MODULE BackendCheck ----\nASSUME TRUE\n====\n",
        "",
    );

    let (code_interp, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            "interp",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code_interp, 0);
    assert_eq!(warm_entries(&cache).len(), 1);

    // Explicit --gpu with WARPSPEC_NO_GPU=1 must never reuse the CPU cache entry.
    let (code_gpu, json_gpu) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            "--gpu",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        code_gpu, 1,
        "--gpu must not reuse CPU settled cache: {json_gpu}"
    );
    assert_eq!(json_gpu["result"], "stopped");

    // Different CPU backend (--cpu-backend jit) must key separately.
    let (code_jit, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            "--cpu",
            "--cpu-backend",
            "jit",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(code_jit, 0);
    assert_eq!(
        warm_entries(&cache).len(),
        2,
        "distinct CPU backends must keep separate settled keys"
    );
}

#[test]
fn changed_options_recompute() {
    // 1. --tlc-ints changes 32-bit overflow verdict (TLC exit 10 vs 64-bit exit 0)
    {
        let tmp = tempfile::tempdir().unwrap();
        let cache = tmp.path().join("cache");
        let (tla, cfg) = write_spec(
            tmp.path(),
            "OptInts",
            "---- MODULE OptInts ----\nEXTENDS Integers\nASSUME 2147483647 + 1 > 0\n====\n",
            "",
        );
        let (c1, _) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c1, 0);
        assert_eq!(warm_entries(&cache).len(), 1);

        let (c2, j2) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                "--tlc-ints",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c2, 10, "--tlc-ints must recompute and fail: {j2}");
    }

    // 2. --max-set-size changes verdict (default exit 0 vs --max-set-size 10 exit 10)
    {
        let tmp = tempfile::tempdir().unwrap();
        let cache = tmp.path().join("cache");
        let (tla, cfg) = write_spec(
            tmp.path(),
            "OptMaxSet",
            "---- MODULE OptMaxSet ----\nEXTENDS Naturals, FiniteSets\nASSUME Cardinality({s \\in SUBSET (1..4) : s /= {}}) = 15\n====\n",
            "",
        );
        let (c1, _) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c1, 0);
        assert_eq!(warm_entries(&cache).len(), 1);

        let (c2, j2) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                "--max-set-size",
                "10",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c2, 10, "--max-set-size 10 must recompute and fail: {j2}");
    }

    // 3. --dfid changes verdict (BFS exit 0 vs --dfid 5 exit 10 on TLCGet("generated"))
    {
        let tmp = tempfile::tempdir().unwrap();
        let cache = tmp.path().join("cache");
        let (tla, cfg) = write_spec(
            tmp.path(),
            "OptDfid",
            "---- MODULE OptDfid ----\nEXTENDS TLC\nASSUME TLCGet(\"generated\") = 0\n====\n",
            "",
        );
        let (c1, _) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c1, 0);
        assert_eq!(warm_entries(&cache).len(), 1);

        let (c2, j2) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                "--dfid",
                "5",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c2, 10, "--dfid 5 must recompute and fail: {j2}");
    }

    // 4. -D value is in the key: same -D hits cache, different -D recomputes and fails
    {
        let tmp = tempfile::tempdir().unwrap();
        let cache = tmp.path().join("cache");
        let (tla, cfg) = write_spec(
            tmp.path(),
            "OptProp",
            "---- MODULE OptProp ----\nEXTENDS TLC\nASSUME TLCGet(\"-Dws.flag\") = \"ok\"\n====\n",
            "",
        );
        let out1 = run_raw(
            tmp.path(),
            Some(&cache),
            &[
                "java",
                "-Dws.flag=ok",
                "tlc2.TLC",
                "-config",
                cfg.to_str().unwrap(),
                tla.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(out1.status.code(), Some(0));
        let entries = warm_entries(&cache);
        assert_eq!(entries.len(), 1);
        let old_mtime = backdate(&entries[0], 7200);

        let out2 = run_raw(
            tmp.path(),
            Some(&cache),
            &[
                "java",
                "-Dws.flag=ok",
                "tlc2.TLC",
                "-config",
                cfg.to_str().unwrap(),
                tla.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(out2.status.code(), Some(0));
        assert!(
            fs::metadata(&entries[0]).unwrap().modified().unwrap() > old_mtime,
            "same -D value must hit cache"
        );

        let out3 = run_raw(
            tmp.path(),
            Some(&cache),
            &[
                "java",
                "-Dws.flag=bad",
                "tlc2.TLC",
                "-config",
                cfg.to_str().unwrap(),
                tla.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(
            out3.status.code(),
            Some(10),
            "changed -D value must miss cache and fail"
        );
    }
}

#[test]
fn no_cache_reads_and_writes_none_and_cache_dir_is_followed() {
    let tmp = tempfile::tempdir().unwrap();
    let cache_a = tmp.path().join("cache-a");
    let cache_b = tmp.path().join("cache-b");
    let (tla, cfg) = write_spec(
        tmp.path(),
        "CacheFlags",
        "---- MODULE CacheFlags ----\nASSUME TRUE\n====\n",
        "",
    );

    // --no-cache writes nothing to cache_a
    let (c0, _) = run_json(
        tmp.path(),
        Some(&cache_a),
        &[
            "check",
            "--json",
            "--no-cache",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c0, 0);
    assert!(
        warm_entries(&cache_a).is_empty(),
        "--no-cache must write no entry"
    );

    // Normal run populates cache_a, not cache_b
    let (c1, _) = run_json(
        tmp.path(),
        Some(&cache_a),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c1, 0);
    let entries_a = warm_entries(&cache_a);
    assert_eq!(entries_a.len(), 1);
    assert!(warm_entries(&cache_b).is_empty());

    // Backdate cache_a's entry; --no-cache must NOT read or touch it
    let old_mtime = backdate(&entries_a[0], 7200);
    let (c2, _) = run_json(
        tmp.path(),
        Some(&cache_a),
        &[
            "check",
            "--json",
            "--no-cache",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c2, 0);
    assert_eq!(
        fs::metadata(&entries_a[0]).unwrap().modified().unwrap(),
        old_mtime,
        "--no-cache must not read or touch existing cache entry"
    );

    // --cache-dir cache_b writes to cache_b without touching cache_a
    let (c3, _) = run_json(
        tmp.path(),
        Some(&cache_b),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c3, 0);
    assert_eq!(warm_entries(&cache_b).len(), 1);
    assert_eq!(
        fs::metadata(&entries_a[0]).unwrap().modified().unwrap(),
        old_mtime,
        "running against cache_b must not touch cache_a"
    );

    // Standalone settled entry is accounted for cleanly by cache status and cache clean
    let status_out = run_raw(tmp.path(), Some(&cache_a), &["cache", "status"], &[]);
    assert_eq!(status_out.status.code(), Some(0));
    let clean_out = run_raw(tmp.path(), Some(&cache_a), &["cache", "clean"], &[]);
    assert_eq!(clean_out.status.code(), Some(0));
    assert!(warm_entries(&cache_a).is_empty());
}

#[test]
fn failed_and_erroring_assumptions_are_not_cached() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");

    let (fail_tla, fail_cfg) = write_spec(
        tmp.path(),
        "FailAssume",
        "---- MODULE FailAssume ----\nASSUME 1 = 2\n====\n",
        "",
    );
    let (c1, j1) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            fail_tla.to_str().unwrap(),
            fail_cfg.to_str().unwrap(),
        ],
        &[],
    );
    let (c2, j2) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            fail_tla.to_str().unwrap(),
            fail_cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c1, 10);
    assert_eq!(c2, 10);
    assert_eq!(without_timings(j1), without_timings(j2));
    assert!(
        warm_entries(&cache).is_empty(),
        "failed ASSUME must not be cached"
    );

    let (err_tla, err_cfg) = write_spec(
        tmp.path(),
        "ErrorAssume",
        "---- MODULE ErrorAssume ----\nEXTENDS Integers\nASSUME (1 \\div 0) = 0\n====\n",
        "",
    );
    let (e1, ej1) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            err_tla.to_str().unwrap(),
            err_cfg.to_str().unwrap(),
        ],
        &[],
    );
    let (e2, ej2) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            err_tla.to_str().unwrap(),
            err_cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(e1, 10);
    assert_eq!(e2, 10);
    assert_eq!(without_timings(ej1), without_timings(ej2));
    assert!(
        warm_entries(&cache).is_empty(),
        "erroring ASSUME must not be cached"
    );
}

#[test]
fn prints_recompute_every_run() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");
    let (tla, cfg) = write_spec(
        tmp.path(),
        "AssumePrint",
        "---- MODULE AssumePrint ----\nEXTENDS TLC\nASSUME PrintT(\"hello\")\n====\n",
        "",
    );

    let (c1, j1) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c1, 0);
    assert_eq!(j1["prints"], serde_json::json!(["\"hello\""]));
    assert!(
        warm_entries(&cache).is_empty(),
        "ASSUME with PrintT must not be cached"
    );

    let (c2, j2) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c2, 0);
    assert_eq!(j2["prints"], serde_json::json!(["\"hello\""]));
    assert!(warm_entries(&cache).is_empty());
}

#[test]
fn tlc_set_recomputes() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");

    let (tla1, cfg1) = write_spec(
        tmp.path(),
        "AssumeTlcSet",
        "---- MODULE AssumeTlcSet ----\nEXTENDS TLC\nASSUME TLCSet(0, 42) /\\ TLCGet(0) = 42\n====\n",
        "",
    );
    let (c1, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla1.to_str().unwrap(),
            cfg1.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c1, 0);
    assert!(
        warm_entries(&cache).is_empty(),
        "TLCSet(num, val) must not be cached"
    );

    let (tla2, cfg2) = write_spec(
        tmp.path(),
        "AssumeTlcSetNamed",
        "---- MODULE AssumeTlcSetNamed ----\nEXTENDS TLC\nASSUME TLCSet(\"s:k\", 42) /\\ TLCGet(\"s:k\") = 42\n====\n",
        "",
    );
    let (c2, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            tla2.to_str().unwrap(),
            cfg2.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c2, 0);
    assert!(
        warm_entries(&cache).is_empty(),
        "TLCSet(named, val) must not be cached"
    );
}

#[test]
fn file_write_io_exec_and_file_read_recompute() {
    // 1. JsonSerialize file write executes on every run
    {
        let tmp = tempfile::tempdir().unwrap();
        let cache = tmp.path().join("cache");
        let out_file = tmp.path().join("out.json");
        let spec = format!(
            "---- MODULE AssumeJsonWrite ----\nEXTENDS Json\nASSUME JsonSerialize(\"{}\", [a |-> 42])\n====\n",
            out_file.display()
        );
        let (tla, cfg) = write_spec(tmp.path(), "AssumeJsonWrite", &spec, "");

        let (c1, _) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c1, 0);
        assert!(out_file.is_file());
        assert!(
            warm_entries(&cache).is_empty(),
            "file write must not be cached"
        );

        fs::remove_file(&out_file).unwrap();
        let (c2, _) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c2, 0);
        assert!(out_file.is_file(), "second run must write the file again");
    }

    // 2. IOExec executes on every run
    {
        let tmp = tempfile::tempdir().unwrap();
        let cache = tmp.path().join("cache");
        let marker = tmp.path().join("exec.marker");
        let spec = format!(
            "---- MODULE AssumeIoExec ----\nEXTENDS IOUtils\nASSUME IOExec(<<\"sh\", \"-c\", \"printf x >> '{}'\">>).exitValue = 0\n====\n",
            marker.display()
        );
        let (tla, cfg) = write_spec(tmp.path(), "AssumeIoExec", &spec, "");

        let (c1, _) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c1, 0);
        assert_eq!(fs::read_to_string(&marker).unwrap(), "x");
        assert!(warm_entries(&cache).is_empty(), "IOExec must not be cached");

        let (c2, _) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c2, 0);
        assert_eq!(
            fs::read_to_string(&marker).unwrap(),
            "xx",
            "second run must execute IOExec again"
        );
    }

    // 3. JsonDeserialize file read sees changed file contents
    {
        let tmp = tempfile::tempdir().unwrap();
        let cache = tmp.path().join("cache");
        let in_file = tmp.path().join("in.json");
        fs::write(&in_file, "42").unwrap();
        let spec = format!(
            "---- MODULE AssumeJsonRead ----\nEXTENDS Json\nASSUME JsonDeserialize(\"{}\") = 42\n====\n",
            in_file.display()
        );
        let (tla, cfg) = write_spec(tmp.path(), "AssumeJsonRead", &spec, "");

        let (c1, _) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c1, 0);
        assert!(
            warm_entries(&cache).is_empty(),
            "file read must not be cached"
        );

        fs::write(&in_file, "99").unwrap();
        let (c2, _) = run_json(
            tmp.path(),
            Some(&cache),
            &[
                "check",
                "--json",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ],
            &[],
        );
        assert_eq!(c2, 10, "second run must re-read changed input file");
    }
}

#[test]
fn time_random_and_environment_reads_recompute() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");

    // 1. JavaTime
    let (time_tla, time_cfg) = write_spec(
        tmp.path(),
        "AssumeTime",
        "---- MODULE AssumeTime ----\nEXTENDS Naturals, TLC\nASSUME JavaTime >= 0\n====\n",
        "",
    );
    let (c_time, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            time_tla.to_str().unwrap(),
            time_cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c_time, 0);
    assert!(
        warm_entries(&cache).is_empty(),
        "JavaTime must not be cached"
    );

    // 2. RandomElement
    let (rand_tla, rand_cfg) = write_spec(
        tmp.path(),
        "AssumeRandom",
        "---- MODULE AssumeRandom ----\nEXTENDS TLC\nASSUME RandomElement({1, 2, 3}) \\in {1, 2, 3}\n====\n",
        "",
    );
    let (c_rand, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            rand_tla.to_str().unwrap(),
            rand_cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c_rand, 0);
    assert!(
        warm_entries(&cache).is_empty(),
        "RandomElement must not be cached"
    );

    // 3. RandomSubset
    let (sub_tla, sub_cfg) = write_spec(
        tmp.path(),
        "AssumeRandomSubset",
        "---- MODULE AssumeRandomSubset ----\nEXTENDS Randomization\nASSUME RandomSubset(1, {1, 2, 3}) \\subseteq {1, 2, 3}\n====\n",
        "",
    );
    let (c_sub, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            sub_tla.to_str().unwrap(),
            sub_cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c_sub, 0);
    assert!(
        warm_entries(&cache).is_empty(),
        "RandomSubset must not be cached"
    );

    // 4. IOEnv sees changed environment variable
    let (env_tla, env_cfg) = write_spec(
        tmp.path(),
        "AssumeEnv",
        "---- MODULE AssumeEnv ----\nEXTENDS IOUtils\nASSUME (\"WS_TEST_ENV\" \\in DOMAIN IOEnv) /\\ IOEnv.WS_TEST_ENV = \"yes\"\n====\n",
        "",
    );
    let (c_env1, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            env_tla.to_str().unwrap(),
            env_cfg.to_str().unwrap(),
        ],
        &[("WS_TEST_ENV", "yes")],
    );
    assert_eq!(c_env1, 0);
    assert!(
        warm_entries(&cache).is_empty(),
        "IOEnv read must not be cached"
    );

    let (c_env2, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            env_tla.to_str().unwrap(),
            env_cfg.to_str().unwrap(),
        ],
        &[("WS_TEST_ENV", "no")],
    );
    assert_eq!(
        c_env2, 10,
        "changed environment variable must recompute and fail"
    );
}

#[test]
fn run_mode_and_worker_count_reads_recompute() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = tmp.path().join("cache");

    // 1. TLCGet("config").mode
    let (mode_tla, mode_cfg) = write_spec(
        tmp.path(),
        "AssumeMode",
        "---- MODULE AssumeMode ----\nEXTENDS TLC\nASSUME TLCGet(\"config\").mode = \"bfs\"\n====\n",
        "",
    );
    let (c_mode, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            mode_tla.to_str().unwrap(),
            mode_cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c_mode, 0);
    assert!(
        warm_entries(&cache).is_empty(),
        "TLCGet(\"config\").mode read must not be cached"
    );

    // 2. TLCGet("config").worker sees changed --threads
    let (w_tla, w_cfg) = write_spec(
        tmp.path(),
        "AssumeWorker",
        "---- MODULE AssumeWorker ----\nEXTENDS TLC\nASSUME TLCGet(\"config\").worker = 1\n====\n",
        "",
    );
    let (c_w1, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            "--threads",
            "1",
            w_tla.to_str().unwrap(),
            w_cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(c_w1, 0);
    assert!(
        warm_entries(&cache).is_empty(),
        "TLCGet(\"config\").worker read must not be cached"
    );

    let (c_w2, _) = run_json(
        tmp.path(),
        Some(&cache),
        &[
            "check",
            "--json",
            "--threads",
            "2",
            w_tla.to_str().unwrap(),
            w_cfg.to_str().unwrap(),
        ],
        &[],
    );
    assert_eq!(
        c_w2, 10,
        "changed --threads must recompute and fail when ASSUME reads config.worker"
    );
}
