use serde_json::Value;
use std::{fs, process::Command};
use warpspec_cranelift::wscode::Artifact;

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

#[test]
fn rustc_builds_use_a_managed_target_or_a_temporary_directory() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("M.tla"),
        "---- MODULE M ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\n====\n",
    )
    .unwrap();
    fs::write(root.join("M.cfg"), "INIT Init NEXT Next\n").unwrap();
    // a missing toolchain stops only after the runner has prepared its work tree
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("XDG_CACHE_HOME")
            .env("WARPSPEC_CACHE_DIR", "unused")
            .env_remove("CARGO")
            .env("PATH", "")
            .args(args)
            .args(["--cache-dir", "selected", "--json"])
            .output()
            .unwrap();
        let json: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert!(!root.join("unused").exists());
        assert_eq!(
            out.status.code(),
            Some(i32::from(args[0] == "check")),
            "{json}"
        );
        json
    };
    let bypass = run(&["check", "M.tla", "--cpu-backend", "rustc", "--no-cache"]);
    assert_eq!(bypass["cpu_backend"], "rustc");
    assert_eq!(bypass["error"]["kind"], "runner");
    assert!(!root.join("selected").exists());
    let failed = run(&["check", "M.tla", "--cpu-backend", "rustc"]);
    assert_eq!(failed["error"]["kind"], "runner");
    let status = run(&["cache", "status"]);
    let entries = status["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 2);
    let model = entries.iter().find(|e| e["area"] == "models").unwrap();
    let path = root.join(model["path"].as_str().unwrap());
    assert!(path.join(".warpspec-model").is_file());
    assert!(!path.join(".warpspec-runner").exists());
    assert!(entries.iter().any(|e| e["area"] == "target"));
    assert!(entries.iter().all(|e| e["old"] == false));
    assert_eq!(run(&["cache", "clean", "--models"])["removed_entries"], 1);
    assert_eq!(run(&["cache", "clean", "--target"])["removed_entries"], 1);
    assert_eq!(run(&["cache", "status"])["total_bytes"], 0);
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
