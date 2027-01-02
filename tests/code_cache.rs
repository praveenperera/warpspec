use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::{Duration, SystemTime},
};
use warpspec_cranelift::wscode::Artifact;

/// Flips every byte of a file the cache wrote past the 8 that say it did. Without those it would
/// be somebody else's, which no check replaces
fn damage(path: &std::path::Path) {
    let mut bytes = fs::read(path).unwrap();
    assert!(bytes.len() > 8);
    bytes[8..].iter_mut().for_each(|byte| *byte = !*byte);
    fs::write(path, bytes).unwrap();
}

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
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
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
    damage(&files[0]);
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
    assert_eq!(result["compiled_bfs"]["generated"], 2);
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
    let run = |budget: &str, total: &str, args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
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
            .env("WARPSPEC_CACHE_MAX", total)
            .args(args)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["stats"]["distinct"], 5);
        assert_eq!(report["stats"]["generated"], 6);
        assert_eq!(report["prints"], serde_json::json!(["123"]));
        report["cache"].clone()
    };
    for (code, total, args) in [
        ("0", "128M", &[][..]),
        ("128M", "0", &[]),
        ("128M", "128M", &["--cache-max", "0"]),
    ] {
        assert!(run(code, total, args).is_null());
        assert!(!root.join("cache/v1/code").exists());
    }
    assert_eq!(run("128M", "128M", &[])["hit"], false);
    let path = fs::read_dir(root.join("cache/v1/code"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let modified = || fs::metadata(&path).unwrap().modified().unwrap();
    let before = modified();
    assert!(run("128M", "0", &[]).is_null());
    assert!(run("128M", "128M", &["--cache-max", "0"]).is_null());
    assert_eq!(run("128M", "128M", &[])["hit"], true);
    assert_eq!(modified(), before);
    fs::File::options()
        .write(true)
        .open(&path)
        .unwrap()
        .set_modified(std::time::SystemTime::UNIX_EPOCH)
        .unwrap();
    assert_eq!(run("128M", "128M", &[])["hit"], true);
    assert!(modified() >= before);
}

/// Runners rustc built, and the directories and sources they were built from, which releases
/// before 0.5.0 left in a user's cache: `cache status` counts them, `cache clean` names them, and
/// a check that writes to the cache trims them under the default limit, before any image
#[test]
fn what_removed_rustc_runners_left_is_counted_and_evicted() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let spec = |name: &str| {
        let text = format!(
            "---- MODULE {name} ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\n====\n"
        );
        fs::write(root.join(format!("{name}.tla")), text).unwrap();
        fs::write(root.join(format!("{name}.cfg")), "INIT Init NEXT Next\n").unwrap();
    };
    spec("M");
    spec("N");
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env("WARPSPEC_CACHE_DIR", "unused")
            .args(args)
            .args(["--cache-dir", "selected", "--json"])
            .output()
            .unwrap();
        let json: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(0), "{json}");
        json
    };
<<<<<<< HEAD
    let bypass = run(&["check", "M.tla", "--cpu-backend", "rustc", "--no-cache"]);
    assert_eq!(bypass["cpu_backend"], "rustc");
    assert_eq!(bypass["error"]["kind"], "build", "{bypass}");
    assert!(!root.join("selected").exists());
    let failed = run(&["check", "M.tla", "--cpu-backend", "rustc"]);
    assert_eq!(failed["error"]["kind"], "build", "{failed}");
    let status = run(&["cache", "status"]);
    let entries = status["entry_list"].as_array().unwrap().iter();
    let entries: Vec<_> = entries.filter(|entry| entry["area"] != "locks").collect();
    assert_eq!(entries.len(), 1, "{status}");
    assert_eq!(entries[0]["area"], "build", "{status}");
    assert_eq!(entries[0]["old"], false, "{status}");
    assert!(!root.join("selected/v1/models").exists());
    assert_eq!(run(&["cache", "clean", "--models"])["removed_count"], 0);
    assert_eq!(run(&["cache", "clean", "--target"])["removed_count"], 1);
    assert_eq!(run(&["cache", "status"])["total_bytes"], 0);
||||||| 3e86a7b80
    let bypass = run(&["check", "M.tla", "--cpu-backend", "rustc", "--no-cache"]);
    assert_eq!(bypass["cpu_backend"], "rustc");
    assert_eq!(bypass["error"]["kind"], "build", "{bypass}");
    assert!(!root.join("selected").exists());
    let failed = run(&["check", "M.tla", "--cpu-backend", "rustc"]);
    assert_eq!(failed["error"]["kind"], "build", "{failed}");
    let status = run(&["cache", "status"]);
    let entries = status["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 1, "{status}");
    assert_eq!(entries[0]["area"], "target", "{status}");
    assert_eq!(entries[0]["old"], false, "{status}");
    assert!(!root.join("selected/v1/models").exists());
    assert_eq!(run(&["cache", "clean", "--models"])["removed_entries"], 0);
    assert_eq!(run(&["cache", "clean", "--target"])["removed_entries"], 1);
    assert_eq!(run(&["cache", "status"])["total_bytes"], 0);
=======
    let check = |spec: &str| run(&["check", spec, "--cpu", "--cpu-backend", "jit"]);
    let (runner, hash) = ("a".repeat(20), "b".repeat(16));
    let cache = root.join("selected");
    let old = [
        (
            format!("v1/models/{runner}"),
            ".warpspec-model",
            format!("warpspec-model\n{runner}\n"),
        ),
        (
            format!("v1/targets/{hash}"),
            ".warpspec-target",
            format!("warpspec-host-target\n{hash}\n"),
        ),
        (
            format!("v1/runtime/{hash}"),
            ".complete",
            format!("warpspec-tree-v1\nruntime {hash}\n"),
        ),
    ];
    let leave = |target_bytes: u64| {
        for ((entry, marker, text), bytes) in old.iter().zip([1000, target_bytes, 1000]) {
            let entry = cache.join(entry);
            fs::create_dir_all(&entry).unwrap();
            fs::write(entry.join(marker), text).unwrap();
            fs::File::create(entry.join("held"))
                .unwrap()
                .set_len(bytes)
                .unwrap();
        }
    };
    let left = || old.each_ref().map(|(entry, ..)| cache.join(entry).exists());
    let areas = || {
        let status = run(&["cache", "status"]);
        let entries = status["entries"].as_array().unwrap().clone();
        let mut areas: Vec<_> = entries
            .iter()
            .filter(|e| e["area"] != "code")
            .map(|e| e["area"].as_str().unwrap().to_owned())
            .collect();
        areas.sort();
        areas
    };

    leave(1000);
    assert_eq!(areas(), ["models", "target", "target"]);
    // within the limit they stay until asked for
    assert_eq!(check("M.tla")["cache"]["hit"], false);
    assert_eq!(left(), [true; 3]);
    assert_eq!(run(&["cache", "clean", "--models"])["removed_entries"], 1);
    assert_eq!(left(), [false, true, true]);
    assert_eq!(run(&["cache", "clean", "--target"])["removed_entries"], 2);
    assert_eq!(left(), [false; 3]);

    // past it they go, and the older image stays
    leave(129 << 20);
    assert_eq!(check("N.tla")["cache"]["hit"], false);
    assert!(!left()[1]);
    assert_eq!(check("M.tla")["cache"]["hit"], true);
    assert_eq!(check("N.tla")["cache"]["hit"], true);
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
}

#[test]
fn format_14_module_digest_rejects_stale_wscode_with_identical_metadata() {
    use warpspec_gen::pipeline::{self, CompileOptions, CompileRequest, CompileTarget};
    use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    let tla = root.join("M.tla");
    let cfg = root.join("M.cfg");
    let passing = "\
---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 2) % 10
Inv == x # 5
====
";
    let violating = "\
---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 5) % 10
Inv == x # 5
====
";
    fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();

    let compile_module = |body: &str| {
        fs::write(&tla, body).unwrap();
        startup(
            &tla,
            &cfg,
            RunConfig::recorded(Options::default(), Default::default()),
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected ready run");
                };
                let snap = ready.snapshot().unwrap().clone();
                let input = snap
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Denied,
                    )))
                    .unwrap();
                let package = pipeline::compile(&input, CompileOptions::default()).unwrap();
                let module = package.lir().expect("verdict LIR");
                Ok((
                    module.meta.clone(),
                    module.intern.clone(),
                    warpspec_lir::wire::module_digest(module.module()).unwrap(),
                ))
            },
        )
        .unwrap()
    };

    // confirm the two specs share identical state metadata, layout, names, initial states and
    // actions, differing only in their compiled function bodies (module_digest)
    let (meta_pass, intern_pass, digest_pass) = compile_module(passing);
    let (meta_fail, intern_fail, digest_fail) = compile_module(violating);
    assert_eq!(meta_pass, meta_fail);
    assert_eq!(intern_pass, intern_fail);
    assert_ne!(digest_pass, digest_fail);

    let check = |body: &str| {
        fs::write(&tla, body).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args(["check", "M.tla", "M.cfg", "--cpu-backend", "jit", "--json"])
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };

    let (exit, first) = check(passing);
    assert_eq!(exit, Some(0), "{first}");
    assert_eq!(first["result"], "ok", "{first}");
    assert_eq!(first["stats"]["distinct"], 5, "{first}");
    assert_eq!(first["cache"]["hit"], false, "{first}");
    let key_pass = first["cache"]["key"].as_str().unwrap().to_owned();
    let bytes_pass = fs::read(cache.join(format!("v1/code/{key_pass}.wscode"))).unwrap();
    // SAFETY: decoded from the `.wscode` image this same binary just wrote
    let artifact_pass = unsafe { Artifact::decode(&bytes_pass, key_pass.as_bytes()) }.unwrap();

    let (exit, second) = check(violating);
    assert_eq!(exit, Some(12), "{second}");
    assert_eq!(second["result"], "violation", "{second}");
    assert_eq!(second["violation"]["property"], "Inv", "{second}");
    assert_eq!(second["cache"]["hit"], false, "{second}");
    let key_fail = second["cache"]["key"].as_str().unwrap().to_owned();
    assert_ne!(key_pass, key_fail);

    // place the passing spec's compiled artifact under the violating spec's cache key with a
    // valid frame, key, target and checksum so only Format 14's module_digest distinguishes it
    let forged = artifact_pass.encode(key_fail.as_bytes()).unwrap();
    // SAFETY: re-encoded from the artifact this same binary just decoded
    assert!(unsafe { Artifact::decode(&forged, key_fail.as_bytes()) }.is_ok());
    fs::write(cache.join(format!("v1/code/{key_fail}.wscode")), &forged).unwrap();

    // Keyed::cached() must refuse the stale image on module_digest mismatch and report the
    // violation instead of returning the cached passing model's verdict
    let (exit, rechecked) = check(violating);
    assert_eq!(exit, Some(12), "{rechecked}");
    assert_eq!(rechecked["result"], "violation", "{rechecked}");
    assert_eq!(rechecked["violation"]["property"], "Inv", "{rechecked}");
    assert_eq!(rechecked["cache"]["hit"], false, "{rechecked}");
    assert_eq!(rechecked["trace"][1]["vars"]["x"], 5, "{rechecked}");

    // the rebuilt violating image is now cached and hits cleanly
    let (exit, warm) = check(violating);
    assert_eq!(exit, Some(12), "{warm}");
    assert_eq!(warm["result"], "violation", "{warm}");
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
}

#[test]
fn gen_wscode_warms_jit_cache_for_subsequent_check() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    let out_wscode = root.join("M.wscode");
    fs::write(
        root.join("M.tla"),
        "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 5\n====\n",
    )
    .unwrap();
    fs::write(root.join("M.cfg"), "INIT Init\nNEXT Next\n").unwrap();

    let gen_out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(root)
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("XDG_CACHE_HOME")
        .args(["gen", "M.tla", "M.cfg", "/dev/null", "--cache-dir"])
        .arg(&cache)
        .arg("--emit-wscode")
        .arg(&out_wscode)
        .output()
        .unwrap();
    assert!(
        gen_out.status.success(),
        "gen failed: {}",
        String::from_utf8_lossy(&gen_out.stderr)
    );
    assert!(out_wscode.is_file());

    let check = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(root)
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("XDG_CACHE_HOME")
        .args([
            "check",
            "M.tla",
            "M.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--json",
            "--cache-dir",
        ])
        .arg(&cache)
        .output()
        .unwrap();
    assert_eq!(check.status.code(), Some(0), "{check:?}");
    let report: Value = serde_json::from_slice(&check.stdout).unwrap();
    assert_eq!(report["result"], "ok", "{report}");
    assert_eq!(report["stats"]["distinct"], 5, "{report}");
    assert_eq!(
        report["cache"]["hit"], true,
        "gen --target wscode must populate the same cache key that check --cpu-backend jit looks up: {report}"
    );
}

#[test]
fn warm_jit_skips_compile_preserves_metadata_and_produces_exact_violation_trace() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    let spec = root.join("Counter.tla");
    let cfg = root.join("Counter.cfg");
    fs::write(
        &spec,
        "\
---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 10 /\\ x' = x + 1
Small == x < 4
====
",
    )
    .unwrap();
    fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Small\n").unwrap();

    let run = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args([
                "check",
                "Counter.tla",
                "Counter.cfg",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--json",
            ])
            .args(args)
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };

    // cold run compiles and reports the invariant violation with exact trace
    let (code_cold, cold) = run(&[]);
    assert_eq!(code_cold, Some(12), "{cold}");
    assert_eq!(cold["result"], "violation", "{cold}");
    assert_eq!(cold["cache"]["hit"], false, "{cold}");
    assert!(
        cold["timings"]["generate_s"].as_f64().unwrap() > 0.0,
        "{cold}"
    );
    assert_eq!(cold["trace"].as_array().unwrap().len(), 5, "{cold}");
    assert_eq!(cold["trace"][4]["vars"]["x"], 4, "{cold}");

    // warm run skips pipeline::compile (generate_s == 0.0) and lazily compiles the trace
    let (code_warm, warm) = run(&[]);
    assert_eq!(code_warm, Some(12), "{warm}");
    assert_eq!(warm["result"], "violation", "{warm}");
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(
        warm["timings"]["generate_s"].as_f64().unwrap(),
        0.0,
        "{warm}"
    );
    assert_eq!(warm["model"], cold["model"], "{warm}");
    assert_eq!(warm["stats"], cold["stats"], "{warm}");
    assert_eq!(warm["violation"], cold["violation"], "{warm}");
    assert_eq!(warm["trace"], cold["trace"], "{warm}");

    // corrupting the metadata file cleanly falls back to recompiling without error
    let key = warm["cache"]["key"].as_str().unwrap();
    let meta_path = cache.join(format!("v1/meta/{key}.wsmeta"));
    assert!(meta_path.is_file());
    damage(&meta_path);
    let (code_recover, recover) = run(&[]);
    assert_eq!(code_recover, Some(12), "{recover}");
    assert_eq!(recover["trace"], cold["trace"], "{recover}");
    assert_eq!(recover["model"], cold["model"], "{recover}");

    // next warm run hits the freshly rewritten metadata again
    let (code_warm2, warm2) = run(&[]);
    assert_eq!(code_warm2, Some(12), "{warm2}");
    assert_eq!(warm2["cache"]["hit"], true, "{warm2}");
    assert_eq!(
        warm2["timings"]["generate_s"].as_f64().unwrap(),
        0.0,
        "{warm2}"
    );
    assert_eq!(warm2["trace"], cold["trace"], "{warm2}");

    // doctor stays healthy with v1/meta present
    let doctor = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["doctor", "--json", "--cache-dir"])
        .arg(&cache)
        .output()
        .unwrap();
    assert!(doctor.status.success(), "{doctor:?}");
    let doc_json: Value = serde_json::from_slice(&doctor.stdout).unwrap();
    assert_eq!(doc_json["ok"], true, "{doc_json}");
}

#[test]
fn auto_compact_encoding_limit_stops_with_encoding_overflow_not_unsupported() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let spec = root.join("Overflow.tla");
    let cfg = root.join("Overflow.cfg");
    fs::write(
        &spec,
        "\
---- MODULE Overflow ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
====
",
    )
    .unwrap();
    fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(root)
        .env("WARPSPEC_TIER0", "off")
        .args([
            "check",
            "Overflow.tla",
            "Overflow.cfg",
            "--cpu",
            "--cpu-backend",
            "auto",
            "--compact",
            "64",
            "--int-bits",
            "4",
            "--no-auto-widen",
            "--no-cache",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let json: Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
    assert_eq!(json["result"], "stopped", "{json}");
    assert_eq!(
        json["error"]["kind"], "encoding_overflow",
        "encoding limit under auto + --compact must report encoding_overflow, not unsupported: {json}"
    );
    assert!(json["error"]["reason"].is_null(), "{json}");
}

#[test]
fn warm_jit_skips_compile_for_liveness_and_interned_arena_models() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");

    // 1. Liveness violation producing a lasso trace on a warm cache hit
    let live_spec = root.join("LiveFail.tla");
    let live_cfg = root.join("LiveFail.cfg");
    fs::write(
        &live_spec,
        "\
---- MODULE LiveFail ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
AlwaysSmall == <>(x = 5)
====
",
    )
    .unwrap();
    fs::write(&live_cfg, "SPECIFICATION Spec\nPROPERTY AlwaysSmall\n").unwrap();

    let run = |tla: &str, cfg: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args(["check", tla, cfg, "--cpu", "--cpu-backend", "jit", "--json"])
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };

    let assert_same_counts = |warm: &Value, cold: &Value| {
        for field in [
            "generated",
            "distinct",
            "depth",
            "queue",
            "init",
            "init_generated",
            "widest_level",
        ] {
            assert_eq!(
                warm["stats"][field], cold["stats"][field],
                "{field}: {warm}"
            );
        }
    };

    let (code_cold, cold_live) = run("LiveFail.tla", "LiveFail.cfg");
    assert_eq!(code_cold, Some(13), "{cold_live}");
    assert_eq!(cold_live["cache"]["hit"], false, "{cold_live}");
    assert!(!cold_live["lasso_trace"].is_null(), "{cold_live}");

    let (code_warm, warm_live) = run("LiveFail.tla", "LiveFail.cfg");
    assert_eq!(code_warm, Some(13), "{warm_live}");
    assert_eq!(warm_live["cache"]["hit"], true, "{warm_live}");
    assert_eq!(
        warm_live["timings"]["generate_s"].as_f64().unwrap(),
        0.0,
        "{warm_live}"
    );
    assert_eq!(warm_live["model"], cold_live["model"], "{warm_live}");
    assert_same_counts(&warm_live, &cold_live);
    assert_eq!(
        warm_live["lasso_trace"], cold_live["lasso_trace"],
        "{warm_live}"
    );

    // 2. Interned-value arena model with a violation trace on a warm cache hit
    let dyn_spec = root.join("DynArena.tla");
    let dyn_cfg = root.join("DynArena.cfg");
    fs::write(
        &dyn_spec,
        "\
---- MODULE DynArena ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [tag |-> \"num\", v |-> 0]
Next == \\/ (x.tag = \"num\" /\\ x' = [tag |-> \"seq\", v |-> <<1, 2>>])
        \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"set\", v |-> {1, 2}])
        \\/ (x.tag = \"set\" /\\ x' = [tag |-> \"num\", v |-> 0])
NoSet == x.tag # \"set\"
====
",
    )
    .unwrap();
    fs::write(&dyn_cfg, "INIT Init\nNEXT Next\nINVARIANT NoSet\n").unwrap();

    let (code_cold, cold_dyn) = run("DynArena.tla", "DynArena.cfg");
    assert_eq!(code_cold, Some(12), "{cold_dyn}");
    assert_eq!(cold_dyn["cache"]["hit"], false, "{cold_dyn}");

    let (code_warm, warm_dyn) = run("DynArena.tla", "DynArena.cfg");
    assert_eq!(code_warm, Some(12), "{warm_dyn}");
    assert_eq!(warm_dyn["cache"]["hit"], true, "{warm_dyn}");
    assert_eq!(
        warm_dyn["timings"]["generate_s"].as_f64().unwrap(),
        0.0,
        "{warm_dyn}"
    );
    assert_eq!(warm_dyn["model"], cold_dyn["model"], "{warm_dyn}");
    assert_same_counts(&warm_dyn, &cold_dyn);
    assert_eq!(warm_dyn["trace"], cold_dyn["trace"], "{warm_dyn}");
}

#[test]
fn input_key_invalidates_when_startup_action_domain_changes_with_identical_sources() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    let spec = root.join("DynDomain.tla");
    let cfg = root.join("DynDomain.cfg");
    let data = root.join("steps.ndjson");

    // Next's \E domain reads an external NDJSON file at startup (only inside Next's split
    // action scope, not in any cfg constant or memoized top-level definition)
    fs::write(
        &spec,
        "\
---- MODULE DynDomain ----
EXTENDS Naturals, Json, Sequences
VARIABLE x
Init == x = 0
Next == \\E i \\in 1..Len(ndJsonDeserialize(\"steps.ndjson\")) : x' = (x + 2 * i) % 6
====
",
    )
    .unwrap();
    fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();

    let run = || {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args([
                "check",
                "DynDomain.tla",
                "DynDomain.cfg",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--json",
            ])
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };

    // 1 line -> i \in {1} -> steps of +2 mod 6 -> 3 distinct states {0, 2, 4}
    fs::write(&data, "1\n").unwrap();
    let (code1, run1) = run();
    assert_eq!(code1, Some(0), "{run1}");
    assert_eq!(run1["cache"]["hit"], false, "{run1}");
    assert_eq!(run1["stats"]["distinct"], 3, "{run1}");

    // 2 lines (same .tla and .cfg!) -> i \in {1, 2} -> steps of +2 or +4 mod 6 (same 3 states,
    // double generated transitions: 6 vs 3); cache MUST miss with a new key
    fs::write(&data, "1\n2\n").unwrap();
    let (code2, run2) = run();
    assert_eq!(code2, Some(0), "{run2}");
    assert_eq!(run2["cache"]["hit"], false, "{run2}");
    assert_ne!(run2["cache"]["key"], run1["cache"]["key"], "{run2}");
    assert_eq!(run2["stats"]["distinct"], 3, "{run2}");
    assert_eq!(run2["stats"]["generated"], 7, "{run2}");
    assert_eq!(run1["stats"]["generated"], 4, "{run1}");

    // third run with the same 2-line file hits the warm cache and skips compile
    let (code3, run3) = run();
    assert_eq!(code3, Some(0), "{run3}");
    assert_eq!(run3["cache"]["hit"], true, "{run3}");
    assert_eq!(run3["cache"]["key"], run2["cache"]["key"], "{run3}");
    assert_eq!(
        run3["timings"]["generate_s"].as_f64().unwrap(),
        0.0,
        "{run3}"
    );
    assert_eq!(run3["stats"]["generated"], 7, "{run3}");
}

#[test]
fn raised_max_temps_warm_entry_does_not_bypass_tighter_requested_limit() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    let spec = root.join("BudgetWarm.tla");
    let cfg = root.join("BudgetWarm.cfg");
    fs::write(
        &spec,
        "\
---- MODULE BudgetWarm ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 5
Inv == x < 10
====
",
    )
    .unwrap();
    fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();

    // run 1 warms cache with --max-temps 0 (unbounded)
    let warm_out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(root)
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("XDG_CACHE_HOME")
        .env("WARPSPEC_CACHE_DIR", &cache)
        .args([
            "check",
            "BudgetWarm.tla",
            "BudgetWarm.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--max-temps",
            "0",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(warm_out.status.code(), Some(0), "{warm_out:?}");

    // run 2 requests --max-temps 1: must refuse the warm hit and stop with capacity limit
    let tight_out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(root)
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("XDG_CACHE_HOME")
        .env("WARPSPEC_CACHE_DIR", &cache)
        .args([
            "check",
            "BudgetWarm.tla",
            "BudgetWarm.cfg",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--max-temps",
            "1",
            "--json",
        ])
        .output()
        .unwrap();
    let tight: Value =
        serde_json::from_slice(&tight_out.stdout).unwrap_or_else(|_| panic!("{tight_out:?}"));
    assert_eq!(tight_out.status.code(), Some(1), "{tight}");
    assert_eq!(tight["result"], "stopped", "{tight}");
    assert_eq!(tight["error"]["kind"], "capacity", "{tight}");
}

#[test]
fn pre_startup_warm_fast_path_shares_across_threads_and_invalidates_shadows() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    fs::write(
        root.join("Helper.tla"),
        "---- MODULE Helper ----\nLimit == 4\n====\n",
    )
    .unwrap();
    fs::write(
        root.join("WarmPure.tla"),
        "\
---- MODULE WarmPure ----
EXTENDS Naturals, Helper
VARIABLE x
Init == x = 0
A == x < Limit /\\ x' = x + 1
B == x = Limit /\\ x' = 0
Next == A \\/ B
====
",
    )
    .unwrap();
    fs::write(root.join("WarmPure.cfg"), "INIT Init\nNEXT Next\n").unwrap();

    let run = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args([
                "check",
                "WarmPure.tla",
                "WarmPure.cfg",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--json",
            ])
            .args(args)
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };
    let warm_files = || {
        let dir = cache.join("v1/warm");
        if !dir.exists() {
            return Vec::new();
        }
        fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect::<Vec<_>>()
    };

    // Cold 8t BFS populates .wscode, .wsmeta, and .wswarm
    let (c1, r1) = run(&["--threads", "8"]);
    assert_eq!(c1, Some(0), "{r1}");
    assert_eq!(r1["stats"]["distinct"], 5, "{r1}");
    assert_eq!(r1["cache"]["hit"], false, "{r1}");
    let warms = warm_files();
    assert_eq!(warms.len(), 1, "expected one .wswarm entry: {warms:?}");

    // Warm 1t BFS shares the same cache entry across thread counts with zero compile time
    let (c2, r2) = run(&["--threads", "1"]);
    assert_eq!(c2, Some(0), "{r2}");
    assert_eq!(r2["stats"]["distinct"], 5, "{r2}");
    assert_eq!(r2["stats"]["generated"], r1["stats"]["generated"], "{r2}");
    assert_eq!(r2["cache"]["hit"], true, "{r2}");
    assert_eq!(r2["cache"]["key"], r1["cache"]["key"], "{r2}");
    assert_eq!(r2["timings"]["generate_s"].as_f64().unwrap(), 0.0, "{r2}");
    assert_eq!(r2["timings"]["build_s"].as_f64().unwrap(), 0.0, "{r2}");

    // Multi-action simulation also writes and hits .wswarm across thread counts
    let sim_args = [
        "--simulate",
        "--traces",
        "16",
        "--depth",
        "8",
        "--seed",
        "7",
    ];
    let (s1, sr1) = run(&[&sim_args[..], &["--threads", "4"]].concat());
    assert_eq!(s1, Some(0), "{sr1}");
    assert_eq!(sr1["simulation"]["traces_completed"], 16, "{sr1}");
    let (s2, sr2) = run(&[&sim_args[..], &["--threads", "1"]].concat());
    assert_eq!(s2, Some(0), "{sr2}");
    assert_eq!(sr2["simulation"]["traces_completed"], 16, "{sr2}");
    assert_eq!(sr2["cache"]["hit"], true, "{sr2}");
    assert_eq!(sr2["timings"]["generate_s"].as_f64().unwrap(), 0.0, "{sr2}");
    assert_eq!(sr2["timings"]["build_s"].as_f64().unwrap(), 0.0, "{sr2}");
    let (s_cold, sr_cold) = run(&[&sim_args[..], &["--threads", "1", "--no-cache"]].concat());
    assert_eq!(s_cold, Some(0), "{sr_cold}");
    assert_eq!(sr2["runner"], Value::Null, "warm simulate runner: {sr2}");
    assert_eq!(
        sr2["runner"], sr_cold["runner"],
        "warm vs cold simulate runner mismatch: {sr2} vs {sr_cold}"
    );

    // Corrupting .wswarm falls through cleanly and still answers accurately
    for path in warm_files() {
        damage(&path);
    }
    let (c3, r3) = run(&["--threads", "1"]);
    assert_eq!(c3, Some(0), "{r3}");
    assert_eq!(r3["stats"]["distinct"], 5, "{r3}");

    // Editing an imported module invalidates .wswarm and recomputes the new state count
    fs::write(
        root.join("Helper.tla"),
        "---- MODULE Helper ----\nLimit == 6\n====\n",
    )
    .unwrap();
    let (c4, r4) = run(&["--threads", "1"]);
    assert_eq!(c4, Some(0), "{r4}");
    assert_eq!(r4["stats"]["distinct"], 7, "{r4}");

    // Adding a local shadow of a built-in module must invalidate .wswarm and refuse the shadow
    fs::write(
        root.join("Naturals.tla"),
        "---- MODULE Naturals ----\n====\n",
    )
    .unwrap();
    let (c5, r5) = run(&["--threads", "1"]);
    assert_ne!(
        c5,
        Some(0),
        "shadowing Naturals.tla must invalidate .wswarm: {r5}"
    );
}

#[test]
fn startup_worker_observation_never_shares_warm_entry_across_threads() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    fs::write(
        root.join("WorkerObs.tla"),
        "\
---- MODULE WorkerObs ----
EXTENDS Naturals, TLC
ASSUME TLCSet(1, TLCGet(\"config\").worker)
VARIABLE x
Init == x \\in 0..TLCGet(1)
Next == x' = x
====
",
    )
    .unwrap();
    fs::write(
        root.join("WorkerObs.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let run = |threads: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args([
                "check",
                "WorkerObs.tla",
                "WorkerObs.cfg",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--threads",
                threads,
                "--json",
            ])
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };

    // --threads 1 explores {0, 1} (2 distinct states)
    let (c1, r1) = run("1");
    assert_eq!(c1, Some(0), "{r1}");
    assert_eq!(r1["stats"]["distinct"], 2, "{r1}");
    assert!(
        !cache.join("v1/warm").exists()
            || fs::read_dir(cache.join("v1/warm"))
                .unwrap()
                .next()
                .is_none(),
        "startup with TLCSet/TLCGet must not write .wswarm"
    );

    // --threads 2 must observe worker = 2 and explore {0, 1, 2} (3 distinct states)
    let (c2, r2) = run("2");
    assert_eq!(c2, Some(0), "{r2}");
    assert_eq!(r2["stats"]["distinct"], 3, "{r2}");
    assert_ne!(r2["cache"]["key"], r1["cache"]["key"], "{r2}");
}

#[test]
fn earlier_search_path_module_invalidates_warm_startup() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let lib = root.join("lib");
    let cache = root.join("cache");
    fs::create_dir_all(&lib).unwrap();
    fs::write(
        lib.join("Helper.tla"),
        "---- MODULE Helper ----\nLimit == 4\n====\n",
    )
    .unwrap();
    fs::write(
        root.join("Main.tla"),
        "\
---- MODULE Main ----
EXTENDS Naturals, Helper
VARIABLE x
Init == x = 0
Next == x < Limit /\\ x' = x + 1
Inv == x < 7
====
",
    )
    .unwrap();
    fs::write(
        root.join("Main.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let run = |extra: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args([
                "check",
                "Main.tla",
                "Main.cfg",
                "--lib",
                "lib",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--threads",
                "1",
                "--json",
            ])
            .args(extra)
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };

    // Cold run resolves lib/Helper.tla (Limit == 4 -> Inv holds) and writes .wswarm
    let (c1, r1) = run(&[]);
    assert_eq!(c1, Some(0), "{r1}");
    assert_eq!(r1["stats"]["distinct"], 5, "{r1}");
    assert_eq!(
        fs::read_dir(cache.join("v1/warm")).unwrap().count(),
        1,
        "expected .wswarm entry after passing run"
    );

    // Adding ./Helper.tla (higher priority than --lib lib) with Limit == 9 must invalidate
    // .wswarm and violate Inv (exit 12), matching --no-cache
    fs::write(
        root.join("Helper.tla"),
        "---- MODULE Helper ----\nLimit == 9\n====\n",
    )
    .unwrap();
    let (c_warm, r_warm) = run(&[]);
    let (c_cold, r_cold) = run(&["--no-cache"]);
    assert_eq!(c_cold, Some(12), "{r_cold}");
    assert_eq!(
        c_warm,
        Some(12),
        "higher-priority ./Helper.tla must invalidate .wswarm: {r_warm}"
    );
    assert_eq!(r_warm["result"], "violation", "{r_warm}");
}

#[test]
fn cfg_override_tlcget_worker_invalidates_warm_startup() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    fs::write(
        root.join("CfgWorker.tla"),
        "\
---- MODULE CfgWorker ----
EXTENDS Naturals
CONSTANT W(_)
ASSUME W(\"config\").worker = 1
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
====
",
    )
    .unwrap();
    fs::write(
        root.join("CfgWorker.cfg"),
        "CONSTANT W <- TLCGet\nINIT Init\nNEXT Next\n",
    )
    .unwrap();

    let run = |threads: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args([
                "check",
                "CfgWorker.tla",
                "CfgWorker.cfg",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--threads",
                threads,
                "--json",
            ])
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };

    // --threads 1 satisfies ASSUME W("config").worker = 1 and must not persist .wswarm
    let (c1, r1) = run("1");
    assert_eq!(c1, Some(0), "{r1}");
    assert!(
        !cache.join("v1/warm").exists()
            || fs::read_dir(cache.join("v1/warm"))
                .unwrap()
                .next()
                .is_none(),
        "startup observing TLCGet(\"config\").worker through cfg override must not write .wswarm"
    );

    // --threads 2 must fail the ASSUME (exit 10), never hitting a warm ok entry
    let (c2, r2) = run("2");
    assert_eq!(
        c2,
        Some(10),
        "cfg-overridden TLCGet(\"config\").worker must fail at --threads 2: {r2}"
    );
}

#[test]
fn warm_simulation_without_seed_preserves_seed_on_violation_fallthrough() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    // Depth 1 stays at x \in {1, 2} (Inv holds, populates .wswarm); depth 2 reaches x \in {3, 4}
    // (always violates Inv, forcing warm fallthrough with the exact resolved seed and choosing
    // the branch x = 1 vs x = 2 according to that seed)
    fs::write(
        root.join("SimSeed.tla"),
        "\
---- MODULE SimSeed ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step0A == x = 0 /\\ x' = 1
Step0B == x = 0 /\\ x' = 2
Step1 == x \\in {1, 2} /\\ x' = x + 2
Next == Step0A \\/ Step0B \\/ Step1
Inv == x < 3
====
",
    )
    .unwrap();
    fs::write(
        root.join("SimSeed.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let run = |extra: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args([
                "check",
                "SimSeed.tla",
                "SimSeed.cfg",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--threads",
                "1",
                "--simulate",
                "--traces",
                "1",
                "--json",
            ])
            .args(extra)
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };

    // Warm the .wswarm entry with a passing depth-1 walk
    let (c_warm, r_warm) = run(&["--depth", "1", "--seed", "1"]);
    assert_eq!(c_warm, Some(0), "{r_warm}");
    assert_eq!(
        fs::read_dir(cache.join("v1/warm")).unwrap().count(),
        1,
        "expected .wswarm entry after passing simulation"
    );

    // Run depth 2 without --seed: warm shortcut runs with a single resolved seed, hits the
    // violation, falls through with that exact seed, and reports a reproducible failing trace
    let (c_fail, r_fail) = run(&["--depth", "2"]);
    assert_eq!(c_fail, Some(12), "{r_fail}");
    assert_eq!(r_fail["result"], "violation", "{r_fail}");
    let seed = r_fail["simulation"]["seed"]
        .as_u64()
        .expect("reported simulation seed");
    let (c_replay, r_replay) = run(&["--depth", "2", "--seed", &seed.to_string(), "--no-cache"]);
    assert_eq!(c_replay, Some(12), "{r_replay}");
    assert_eq!(r_fail["trace"], r_replay["trace"], "{r_fail} vs {r_replay}");
    for field in [
        "seed",
        "traces",
        "depth",
        "traces_completed",
        "states_generated",
        "failing_trace",
        "init",
        "init_generated",
    ] {
        assert_eq!(
            r_fail["simulation"][field], r_replay["simulation"][field],
            "simulation.{field} mismatch: {r_fail} vs {r_replay}"
        );
    }
}

#[test]
fn tlc_trace_and_java_class_overrides_invalidate_warm_startup() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    fs::write(
        root.join("PureSpec.tla"),
        "\
---- MODULE PureSpec ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
====
",
    )
    .unwrap();
    fs::write(
        root.join("PureSpec.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let run = |extra: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args([
                "check",
                "PureSpec.tla",
                "PureSpec.cfg",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--threads",
                "1",
                "--json",
            ])
            .args(extra)
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };

    // Cold run populates .wswarm
    let (c0, r0) = run(&[]);
    assert_eq!(c0, Some(0), "{r0}");
    assert_eq!(fs::read_dir(cache.join("v1/warm")).unwrap().count(), 1);

    // (a) Adding _TLCTrace.tla beside the spec must invalidate .wswarm -> exit 1
    let tlc_trace = root.join("_TLCTrace.tla");
    fs::write(&tlc_trace, "---- MODULE _TLCTrace ----\nExtra == 1\n====\n").unwrap();
    let (cw, rw) = run(&[]);
    let (cc, rc) = run(&["--no-cache"]);
    assert_eq!(cc, Some(1), "{rc}");
    assert_eq!(cw, Some(1), "_TLCTrace.tla must invalidate .wswarm: {rw}");
    assert!(
        rw["error"]["message"]
            .as_str()
            .unwrap_or_default()
            .contains("shadows built-in _TLCTrace"),
        "{rw}"
    );
    fs::remove_file(&tlc_trace).unwrap();

    // (b) Adding TLCExt.tla (dependency of implicit _TLCTrace) must invalidate .wswarm -> exit 150
    let tlc_ext = root.join("TLCExt.tla");
    fs::write(&tlc_ext, "---- MODULE TLCExt ----\n====\n").unwrap();
    let (cw, rw) = run(&[]);
    let (cc, rc) = run(&["--no-cache"]);
    assert_eq!(cc, Some(150), "{rc}");
    assert_eq!(cw, Some(150), "TLCExt.tla must invalidate .wswarm: {rw}");
    fs::remove_file(&tlc_ext).unwrap();

    // (c1) Adding PureSpec.class beside the spec must invalidate .wswarm -> exit 1
    let mod_class = root.join("PureSpec.class");
    fs::write(&mod_class, b"\xca\xfe\xba\xbe").unwrap();
    let (cw, rw) = run(&[]);
    let (cc, rc) = run(&["--no-cache"]);
    assert_eq!(cc, Some(1), "{rc}");
    assert_eq!(cw, Some(1), "PureSpec.class must invalidate .wswarm: {rw}");
    assert!(
        rw["error"]["message"]
            .as_str()
            .unwrap_or_default()
            .contains("local Java module override"),
        "{rw}"
    );
    fs::remove_file(&mod_class).unwrap();

    // (c2) Adding tlc2/overrides/TLCOverrides.class must invalidate .wswarm -> exit 1
    let overrides_dir = root.join("tlc2/overrides");
    fs::create_dir_all(&overrides_dir).unwrap();
    let overrides_class = overrides_dir.join("TLCOverrides.class");
    fs::write(&overrides_class, b"\xca\xfe\xba\xbe").unwrap();
    let (cw, rw) = run(&[]);
    let (cc, rc) = run(&["--no-cache"]);
    assert_eq!(cc, Some(1), "{rc}");
    assert_eq!(
        cw,
        Some(1),
        "tlc2/overrides/TLCOverrides.class must invalidate .wswarm: {rw}"
    );
    assert!(
        rw["error"]["message"]
            .as_str()
            .unwrap_or_default()
            .contains("local Java module override"),
        "{rw}"
    );
}

#[test]
fn warm_startup_emits_live_progress_and_stops_directly_on_compact_capacity() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    // 5M states take an optimized warm search some 350 ms, though Windows wakes a timed wait
    // only at its next 15.6 ms tick, and overflow a tiny --compact table immediately
    fs::write(
        root.join("CountBig.tla"),
        "\
---- MODULE CountBig ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 5000000 /\\ x' = x + 1
====
",
    )
    .unwrap();
    fs::write(
        root.join("CountBig.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let cmd = |extra: &[&str]| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        c.current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args([
                "check",
                "CountBig.tla",
                "CountBig.cfg",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--threads",
                "1",
            ])
            .args(extra);
        c
    };

    // Cold run populates .wswarm
    let cold = cmd(&["--json"]).output().unwrap();
    assert_eq!(cold.status.code(), Some(0), "{cold:?}");
    assert_eq!(fs::read_dir(cache.join("v1/warm")).unwrap().count(), 1);

    // Warm text run with WARPSPEC_PROGRESS_INTERVAL emits live progress lines on stderr
    let warm_prog = cmd(&[])
        .env("WARPSPEC_PROGRESS_INTERVAL", "0.001")
        .output()
        .unwrap();
    assert_eq!(warm_prog.status.code(), Some(0), "{warm_prog:?}");
    let stderr = String::from_utf8_lossy(&warm_prog.stderr);
    assert!(
        stderr.lines().any(|l| l.starts_with("progress: ")),
        "expected live progress on stderr for warm run, got: {stderr:?}"
    );

    // Warm --compact 16 hits compact_set_full directly on the warm path (zero compile time)
    // and matches --no-cache JSON/exit code
    let warm_full = cmd(&["--compact", "16", "--json"]).output().unwrap();
    let cold_full = cmd(&["--compact", "16", "--no-cache", "--json"])
        .output()
        .unwrap();
    let wj: Value =
        serde_json::from_slice(&warm_full.stdout).unwrap_or_else(|_| panic!("{warm_full:?}"));
    let cj: Value =
        serde_json::from_slice(&cold_full.stdout).unwrap_or_else(|_| panic!("{cold_full:?}"));
    assert_eq!(warm_full.status.code(), Some(1), "{wj}");
    assert_eq!(cold_full.status.code(), Some(1), "{cj}");
    assert_eq!(wj["timings"]["generate_s"].as_f64().unwrap(), 0.0, "{wj}");
    assert_eq!(wj["timings"]["build_s"].as_f64().unwrap(), 0.0, "{wj}");
    assert!(
        cj["timings"]["build_s"].as_f64().unwrap() > 0.0,
        "expected cold run to compile: {cj}"
    );
    for field in [
        "result",
        "exit_code",
        "backend",
        "cpu_backend",
        "error",
        "cache",
        "runner",
        "stats",
        "model",
    ] {
        assert_eq!(
            wj[field], cj[field],
            "compact capacity stop mismatch on {field}: {wj} vs {cj}"
        );
    }
}

#[test]
fn interned_arena_bfs_persists_traced_and_reuses_warm_entry_only_with_traced() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    // Heterogeneous record values require the interned-value arena so BFS always expands row 0
    // via ordered_builds; persisting the lazily built traced image lets subsequent runs take the
    // warm fast path, while a .wscode image without traced falls through cleanly
    fs::write(
        root.join("ArenaBfs.tla"),
        "\
---- MODULE ArenaBfs ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [tag |-> \"num\", v |-> 0]
Next == \\/ (x.tag = \"num\" /\\ x' = [tag |-> \"seq\", v |-> <<1, 2>>])
        \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"set\", v |-> {1, 2}])
        \\/ (x.tag = \"set\" /\\ x' = [tag |-> \"num\", v |-> 0])
====
",
    )
    .unwrap();
    fs::write(
        root.join("ArenaBfs.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let run = || {
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .args([
                "check",
                "ArenaBfs.tla",
                "ArenaBfs.cfg",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--threads",
                "1",
                "--json",
            ])
            .output()
            .unwrap();
        let json: Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
        (output.status.code(), json)
    };

    // Cold run lazily compiles trace walks for row 0, persists them into .wscode, and writes .wswarm
    let (c1, r1) = run();
    assert_eq!(c1, Some(0), "{r1}");
    assert_eq!(r1["stats"]["distinct"], 3, "{r1}");
    assert_eq!(r1["stats"]["generated"], 4, "{r1}");
    assert_eq!(r1["cache"]["hit"], false, "{r1}");
    let key = r1["cache"]["key"].as_str().unwrap();
    let code_path = cache.join(format!("v1/code/{key}.wscode"));
    let bytes = fs::read(&code_path).unwrap();
    // SAFETY: decoded from the .wscode image this same binary just wrote
    let upgraded = unsafe { Artifact::decode(&bytes, key.as_bytes()) }.unwrap();
    assert!(
        upgraded.model.has_traced(),
        "cold interned-arena BFS must persist lazily built trace walks into .wscode"
    );
    assert_eq!(
        fs::read_dir(cache.join("v1/warm")).unwrap().count(),
        1,
        "upgraded interned-arena BFS should write a working .wswarm entry"
    );

    // Warm run hits .wswarm + upgraded .wscode with zero generate or build time
    let (c2, r2) = run();
    assert_eq!(c2, Some(0), "{r2}");
    assert_eq!(r2["stats"]["distinct"], 3, "{r2}");
    assert_eq!(r2["stats"]["generated"], 4, "{r2}");
    assert_eq!(r2["cache"]["hit"], true, "{r2}");
    assert_eq!(r2["cache"]["key"], r1["cache"]["key"], "{r2}");
    assert_eq!(r2["timings"]["generate_s"].as_f64().unwrap(), 0.0, "{r2}");
    assert_eq!(r2["timings"]["build_s"].as_f64().unwrap(), 0.0, "{r2}");

    // Replace .wscode with a traced-free image via `warpspec gen --emit-wscode` (while keeping
    // .wswarm on disk): warm BFS must fall through cleanly instead of running a doomed warm
    // search, then lazily re-persist traced into .wscode
    fs::remove_file(&code_path).unwrap();
    fs::remove_file(cache.join(format!("v1/meta/{key}.wsmeta"))).unwrap();
    let gen_out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(root)
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("XDG_CACHE_HOME")
        .args([
            "gen",
            "ArenaBfs.tla",
            "ArenaBfs.cfg",
            "/dev/null",
            "--cache-dir",
        ])
        .arg(&cache)
        .arg("--emit-wscode")
        .arg(root.join("out.wscode"))
        .output()
        .unwrap();
    assert!(gen_out.status.success(), "{gen_out:?}");
    let bare_bytes = fs::read(&code_path).unwrap();
    // SAFETY: decoded from the .wscode image `gen` just wrote
    let bare = unsafe { Artifact::decode(&bare_bytes, key.as_bytes()) }.unwrap();
    assert!(
        !bare.model.has_traced(),
        "gen should write a bare .wscode without eager trace walks"
    );

    let (c3, r3) = run();
    assert_eq!(c3, Some(0), "{r3}");
    assert_eq!(r3["stats"]["distinct"], 3, "{r3}");
    assert_eq!(r3["stats"]["generated"], 4, "{r3}");
    assert_eq!(r3["cache"]["hit"], true, "{r3}");
    let upgraded_again = fs::read(&code_path).unwrap();
    // SAFETY: decoded from the upgraded .wscode image
    let upgraded_again = unsafe { Artifact::decode(&upgraded_again, key.as_bytes()) }.unwrap();
    assert!(
        upgraded_again.model.has_traced(),
        "warm fallthrough must re-persist lazy trace walks into .wscode"
    );
}

<<<<<<< HEAD
const DAY: Duration = Duration::from_secs(86_400);

fn jit_check(tla: &Path, cache: &Path, code_limit: Option<&str>) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    command
        .args(["check", "--cpu", "--cpu-backend", "jit", "--json"])
        .arg(tla)
        .arg("--cache-dir")
        .arg(cache)
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env("WARPSPEC_NO_GPU", "1");
    if let Some(limit) = code_limit {
        command.env("WARPSPEC_CODE_CACHE_MAX", limit);
    }
    command.output().unwrap()
}

/// The report of a JIT check that must hold with `distinct` states
fn holds(tla: &Path, cache: &Path, code_limit: Option<&str>, distinct: u64) -> Value {
    let output = jit_check(tla, cache, code_limit);
    let report: Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|_| panic!("{output:?}"));
    assert_eq!(output.status.code(), Some(0), "{report}");
    assert_eq!(report["cpu_backend"], "jit", "{report}");
    assert_eq!(report["stats"]["distinct"], distinct, "{report}");
    report
}

/// Writes a model that counts through `n` states
fn ring(dir: &Path, name: &str, n: u64) -> PathBuf {
    let tla = dir.join(format!("{name}.tla"));
    fs::write(
        &tla,
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % {n}\n====\n"
        ),
    )
    .unwrap();
    fs::write(tla.with_extension("cfg"), "INIT Init\nNEXT Next\n").unwrap();
    tla
}

fn images(cache: &Path) -> Vec<PathBuf> {
    fs::read_dir(cache.join("v1/code"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect()
}

fn only_image(cache: &Path) -> PathBuf {
    match images(cache).as_slice() {
        [image] => image.clone(),
        images => panic!("{images:?}"),
    }
}

fn modified(path: &Path) -> SystemTime {
    fs::metadata(path).unwrap().modified().unwrap()
}

fn age(path: &Path, age: Duration) -> SystemTime {
    let file = fs::File::options().write(true).open(path).unwrap();
    file.set_modified(SystemTime::now() - age).unwrap();
    drop(file);
    modified(path)
}

/// A hit reads its own image. Another image and the partial file a killed check left are what
/// only a write tidies
#[test]
fn a_warm_check_maps_its_file_and_leaves_the_rest_of_the_directory() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    let tla = ring(dir.path(), "Ring", 5);
    let cold = holds(&tla, &cache, None, 5);
    assert_eq!(cold["cache"]["hit"], false, "{cold}");
    let image = only_image(&cache);
    let stale = image.with_file_name(format!("{}.wscode", "a".repeat(64)));
    let partial = image.with_extension("wscode.partial-1-0");
    for (path, old) in [(&stale, DAY), (&partial, DAY / 12)] {
        fs::copy(&image, path).unwrap();
        age(path, old);
    }
    let before = modified(&image);

    let warm = holds(&tla, &cache, None, 5);
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    for count in ["generated", "distinct", "depth"] {
        assert_eq!(warm["stats"][count], cold["stats"][count], "{warm}");
    }
    assert!(stale.exists() && partial.exists(), "{:?}", images(&cache));
    // a file used within the hour is not touched again
    assert_eq!(modified(&image), before);

    age(&image, DAY);
    let warm = holds(&tla, &cache, None, 5);
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert!(modified(&image) > SystemTime::now() - DAY / 24);
}

/// The states of this model hold handles into the value arena its compiled code calls
#[test]
fn a_model_with_an_interned_value_arena_maps_its_file_against_a_fresh_arena() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    let tla = Path::new(env!("CARGO_MANIFEST_DIR")).join("specs/regress/InternShapes.tla");
    let cold = holds(&tla, &cache, None, 107);
    assert_eq!(cold["cache"]["hit"], false, "{cold}");
    let image = only_image(&cache);
    let written = modified(&image);

    let warm = holds(&tla, &cache, None, 107);
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    for count in ["generated", "distinct", "depth"] {
        assert_eq!(warm["stats"][count], cold["stats"][count], "{warm}");
    }
    assert_eq!(modified(&image), written);
}

/// A terabyte under the name of the model's own image is refused by its size before any of it
/// is read
#[test]
fn a_file_larger_than_any_the_cache_writes_is_a_miss_and_is_replaced() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    let tla = ring(dir.path(), "Huge", 5);
    holds(&tla, &cache, None, 5);
    let image = only_image(&cache);
    let size = fs::metadata(&image).unwrap().len();
    fs::File::options()
        .write(true)
        .open(&image)
        .unwrap()
        .set_len(1 << 40)
        .unwrap();
    let again = holds(&tla, &cache, None, 5);
    assert_eq!(again["cache"]["hit"], false, "{again}");
    assert_eq!(fs::metadata(&image).unwrap().len(), size);
    let warm = holds(&tla, &cache, None, 5);
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
}

/// Under a limit with room for one image and a half, each write evicts the images before it
/// and none evicts the one written after it
#[test]
fn concurrent_writes_keep_the_newest_files_within_the_budget() {
    let dir = tempfile::tempdir().unwrap();
    let probe = dir.path().join("probe");
    holds(&ring(dir.path(), "Probe", 5), &probe, None, 5);
    let size = fs::metadata(only_image(&probe)).unwrap().len();
    let limit = (size + size / 2).to_string();
    let cache = dir.path().join("cache");
    std::thread::scope(|scope| {
        for n in 5..=10 {
            let (dir, cache, limit) = (dir.path(), &cache, limit.as_str());
            scope.spawn(move || {
                let tla = ring(dir, &format!("Race{n}"), n);
                holds(&tla, cache, Some(limit), n);
            });
        }
    });
    let left = fs::metadata(only_image(&cache)).unwrap().len();
    assert!(left <= size + size / 2, "{left} of {limit}");
}

#[cfg(unix)]
#[test]
fn symlinked_code_dir_never_reads_touches_writes_or_removes_external_files() {
    let dir = tempfile::tempdir().unwrap();
    let warm = dir.path().join("warm");
    let tla = ring(dir.path(), "SymCode", 5);
    holds(&tla, &warm, None, 5);
    let image = only_image(&warm);
    let external = dir.path().join("external");
    fs::create_dir_all(&external).unwrap();
    let outside = external.join(image.file_name().unwrap());
    fs::copy(&image, &outside).unwrap();
    let before = age(&outside, 2 * DAY);
    let cache = dir.path().join("cache");
    fs::create_dir_all(cache.join("v1")).unwrap();
    std::os::unix::fs::symlink(&external, cache.join("v1/code")).unwrap();

    let report = holds(&tla, &cache, Some("1"), 5);
    assert_ne!(report["cache"]["hit"], true, "{report}");
    assert_eq!(images(&cache).len(), 1);
    assert_eq!(fs::read(&outside).unwrap(), fs::read(&image).unwrap());
    assert_eq!(modified(&outside), before);
||||||| 3e86a7b80
=======
/// Drops what differs between two runs of one command: times, rates and the cache's own state
fn untimed(v: &mut Value) {
    match v {
        Value::Object(fields) => {
            fields.retain(|k, _| {
                !matches!(k.as_str(), "timings" | "cache" | "runner_log")
                    && !k.starts_with("seconds")
                    && !k.ends_with("_s")
            });
            fields.values_mut().for_each(untimed);
        }
        Value::Array(items) => items.iter_mut().for_each(untimed),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
    }
}

/// The options `check --help` lists
fn listed_options() -> Vec<String> {
    let help = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["check", "--help"])
        .output()
        .unwrap();
    let text = String::from_utf8(help.stdout).unwrap();
    // `      --slots <N>  ...` or `  -q, --quiet  ...`
    let option = |line: &str| {
        let name = line.split_whitespace().find(|word| !word.ends_with(','))?;
        name.starts_with("--").then(|| name.to_owned())
    };
    text.lines().filter_map(option).collect()
}

/// A plain pass fills the cache first, so an option the warm path ignored would answer with that
/// pass. An option no command here tries fails the test
#[test]
fn a_warm_cache_answers_every_option_as_a_cold_run_does() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("Warm.tla"),
        "---- MODULE Warm ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x + 1) % 6\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
         Small == x < 6\nBack == []<>(x = 0)\n====\n",
    )
    .unwrap();
    fs::write(
        root.join("Warm.cfg"),
        "SPECIFICATION Spec\nINVARIANT Small\nPROPERTY Back\n",
    )
    .unwrap();
    // every file an option writes goes here, and each run starts without it
    let out = root.join("out");
    let run = |args: &[&str]| {
        let _ = fs::remove_dir_all(&out);
        fs::create_dir(&out).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("WARPSPEC_LIVE_SPILL_RAM")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CACHE_DIR", root.join("cache"))
            .args(["check", "Warm.tla", "Warm.cfg", "--cpu"])
            .args(["--cpu-backend", "jit", "--json"])
            .args(if args.contains(&"--threads") {
                &[][..]
            } else {
                &["--threads", "1"]
            })
            .args(args)
            .output()
            .unwrap();
        let mut report: Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|_| panic!("{args:?}: {output:?}"));
        let hit = report["cache"]["hit"] == true;
        untimed(&mut report);
        let mut written: Vec<_> = fs::read_dir(&out)
            .unwrap()
            .map(|e| e.unwrap())
            .filter(|e| e.file_type().unwrap().is_file())
            .map(|e| (e.file_name(), fs::read(e.path()).unwrap()))
            .collect();
        written.sort();
        ((output.status.code(), report, written), hit)
    };
    let ((exit, plain, _), _) = run(&[]);
    assert_eq!(exit, Some(0), "{plain}");
    assert_eq!(plain["stats"]["distinct"], 6, "{plain}");
    assert_eq!(fs::read_dir(root.join("cache/v1/warm")).unwrap().count(), 1);

    let walks = [
        "--skip-liveness",
        "--num-traces",
        "4",
        "--depth",
        "8",
        "--seed",
        "7",
        "--aril",
        "3",
    ];
    let mut commands: Vec<Vec<&str>> = [
        &[][..],
        &["--no-deadlock"],
        &["--skip-liveness"],
        &["--tlc-ints"],
        &["--max-set-size", "100"],
        &["--no-trace"],
        &["--trace-limit", "1024"],
        &["--int-bits", "8"],
        &["--slots", "4096"],
        &["--slots", "3"],
        &["--compact", "1024"],
        &["--compact", "1024", "--slots", "1"],
        &["--spill", "out", "--spill-ram", "0"],
        &["--compact", "1024", "--spill", "out", "--spill-ram", "0"],
        &["--auto-ram", "64M"],
        &["--fp128"],
        &["--no-dense-bitmap"],
        &["--frontier", "64"],
        &["--checkpoint", "out/saved"],
        &["--checkpoint", "out/saved", "--skip-liveness"],
        &["--coverage"],
        &["--dump-dot", "out/graph.dot"],
        &["--dump-states", "out/states"],
        &["--dump-trace-json", "out/trace.json"],
        &["--dump-trace-tla", "out/trace.tla"],
        &["--diff-trace"],
        &["--continue", "--skip-liveness"],
        &["--dfid", "10", "--skip-liveness"],
        &["--threads", "4"],
        &["--lib", "out"],
        &["--seq-words", "2"],
        &["--seq-cap-room"],
        &["--set-cap", "4"],
        &["--no-auto-widen"],
        &["--max-code-mb", "1"],
        &["--max-temps", "2"],
        &["--max-temps", "100000"],
        &["--checkpoint", "out/saved", "--checkpoint-interval", "0"],
        &["--recover", "out/absent", "--skip-liveness"],
        &["--quiet"],
    ]
    .map(<[_]>::to_vec)
    .to_vec();
    for mode in [
        &["--simulate"][..],
        &["--generate"],
        &["--simulate", "--replay", "2"],
    ] {
        commands.push([mode, &walks].concat());
    }
    // these pick the engine or the cache itself, print help, or search nothing
    let untried = [
        "--cpu",
        "--cpu-backend",
        "--json",
        "--gpu",
        "--gpu-report",
        "--cache-dir",
        "--cache-max",
        "--no-cache",
        "--build-only",
        "--help",
    ];
    let options = listed_options();
    assert!(options.len() > 50, "{options:?}");
    for option in &options {
        let mut tried = commands.iter().flatten().chain(&untried);
        assert!(
            tried.any(|arg| arg == option),
            "no command compares a cold and a warm run under {option}"
        );
    }
    let (mut passed, mut other) = (0, 0);
    for args in &commands {
        let (cold, hit) = run(&[&args[..], &["--no-cache"]].concat());
        assert!(!hit, "{args:?}");
        for _ in 0..2 {
            let (warm, _) = run(args);
            assert_eq!(warm, cold, "{args:?}");
        }
        match cold.0 {
            Some(0) => passed += 1,
            _ => other += 1,
        }
    }
    // the options that change the answer must be among the commands
    assert!(
        passed > 15 && other >= 2,
        "{passed} passed, {other} did not"
    );
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
}
