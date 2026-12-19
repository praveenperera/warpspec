use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{fs, process::Command};

#[test]
fn selected_files_match_the_manifest_and_verified_lir() {
    for command in ["gen", "__gen"] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::write(
            root.join("M.tla"),
            "---- MODULE M ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\n====\n",
        )
        .unwrap();
        fs::write(root.join("M.cfg"), "INIT Init NEXT Next\n").unwrap();
        let run = |targets: &str| {
            Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .current_dir(root)
                .args([
                    command,
                    "M.tla",
                    "M.cfg",
                    "model.rs",
                    "--target",
                    targets,
                    "--cache-dir",
                    "cache",
                ])
                .output()
                .unwrap()
        };
        let output = run("rust,lir,wscode");
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let manifest: Value =
            serde_json::from_slice(&fs::read(root.join("model.manifest.json")).unwrap()).unwrap();
        let files = manifest["files"].as_array().unwrap();
        assert_eq!(files.len(), 3);
        for entry in files {
            let bytes = fs::read(root.join(entry["file"].as_str().unwrap())).unwrap();
            assert_eq!(entry["sha256"], format!("{:x}", Sha256::digest(bytes)));
        }
        let model = warpspec_lir::wire::read_gpu(&root.join("model.rs")).unwrap();
        assert_eq!(model.meta.init, [0]);
        assert!(!root.join("model.cu").exists());
        assert!(!run("unknown").status.success());
        fs::write(root.join("model.rs"), "wrong source").unwrap();
        assert!(warpspec_lir::wire::read_gpu(&root.join("model.rs")).is_err());
    }
}

#[test]
fn gpu_sources_share_a_verified_target_and_a_failed_compile_publishes_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("Ring.tla"),"---- MODULE Ring ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\n====\n").unwrap();
    fs::write(root.join("Ring.cfg"), "INIT Init NEXT Next\n").unwrap();
    let run = |out: &str| {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .args(["gen", "Ring.tla", "Ring.cfg", out, "--target", "msl,cuda"])
            .output()
            .unwrap()
    };
    let ok = run("out");
    assert_eq!(ok.status.code(), Some(0), "{ok:?}");
    let files: Value =
        serde_json::from_slice(&fs::read(root.join("out/Ring.manifest.json")).unwrap()).unwrap();
    assert_eq!(files["files"][0]["key"], files["files"][1]["key"]);
    assert_eq!(files["files"][0]["target"], "msl");
    for name in ["Ring.metal", "Ring.cu"] {
        assert!(root.join("out").join(name).metadata().unwrap().len() > 0);
    }
    assert!(!root.join("out/Ring.rs").exists());
    fs::write(root.join("Ring.cfg"), "INIT Missing NEXT Next\n").unwrap();
    assert_eq!(run("bad").status.code(), Some(1));
    assert!(!root.join("bad").exists());
}

#[test]
fn explicit_destinations_are_recorded_and_cannot_collide() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("M.tla"),
        "---- MODULE M ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\n====\n",
    )
    .unwrap();
    fs::write(root.join("M.cfg"), "INIT Init NEXT Next\n").unwrap();
    let run = |dest: &str| {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .args([
                "__gen",
                "M.tla",
                "M.cfg",
                "model.rs",
                "--emit-lir",
                dest,
                "--manifest",
                "outputs.json",
            ])
            .output()
            .unwrap()
    };
    assert_eq!(run("model.rs").status.code(), Some(1));
    assert!(!root.join("model.rs").exists());
    assert_eq!(run("data/raw.lir").status.code(), Some(0));
    let files: Value =
        serde_json::from_slice(&fs::read(root.join("outputs.json")).unwrap()).unwrap();
    assert_eq!(files["files"][1]["file"], "data/raw.lir");
    let module = warpspec_lir::wire::from_str(
        &fs::read_to_string(root.join("data/raw.lir")).unwrap(),
        &fs::read_to_string(root.join("model.rs")).unwrap(),
    )
    .unwrap();
    assert_eq!(module.meta.init, [0]);
}

#[test]
fn lir_always_has_a_companion_and_gpu_lir_uses_the_cuda_package() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("M.tla"),
        "---- MODULE M ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\n====\n",
    )
    .unwrap();
    fs::write(root.join("M.cfg"), "INIT Init NEXT Next\n").unwrap();
    for (out, targets) in [("cpu.rs", "lir"), ("gpu.rs", "gpu-lir,cuda")] {
        let result = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(root)
            .args([
                "gen",
                "M.tla",
                "M.cfg",
                out,
                "--target",
                targets,
                "--skip-liveness",
            ])
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(0), "{result:?}");
        let path = root.join(out);
        let module = warpspec_lir::wire::read_gpu(&path).unwrap();
        assert_eq!(module.meta.init, [0]);
        let manifest: Value =
            serde_json::from_slice(&fs::read(path.with_extension("manifest.json")).unwrap())
                .unwrap();
        assert_eq!(manifest["skip_liveness"], true);
        let files = manifest["files"].as_array().unwrap();
        assert_eq!(files[0]["target"], "rust");
        assert_eq!(files[0]["key"], files[1]["key"]);
        if out == "gpu.rs" {
            assert_eq!(files[1]["target"], "gpu-lir");
            assert_eq!(files[2]["target"], "cuda");
            assert_eq!(files[1]["key"], files[2]["key"]);
            assert!(warpspec_lir::GpuModule::try_from(module).is_ok());
        } else {
            assert_eq!(files[1]["target"], "lir");
        }
    }
}

#[test]
fn null_output_keeps_explicit_files_and_trims_native_code() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("M.tla"),
        "---- MODULE M ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\n====\n",
    )
    .unwrap();
    fs::write(root.join("M.cfg"), "INIT Init NEXT Next\n").unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(root)
        .env("WARPSPEC_CODE_CACHE_MAX", "1")
        .env_remove("WARPSPEC_CACHE_MAX")
        .args([
            "gen",
            "M.tla",
            "M.cfg",
            "/dev/null",
            "--cache-dir",
            "cache",
            "--emit-wscode",
            "out.wscode",
            "--emit-lir",
            "out.gpu.lir",
            "--emit-cuda",
            "out.cu",
            "--emit-msl",
            "out.metal",
            "--manifest",
            "outputs.json",
        ])
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(0), "{result:?}");
    let manifest: Value =
        serde_json::from_slice(&fs::read(root.join("outputs.json")).unwrap()).unwrap();
    assert_eq!(manifest["files"].as_array().unwrap().len(), 5);
    assert_eq!(
        warpspec_lir::wire::read_gpu(&root.join("out.rs"))
            .unwrap()
            .meta
            .init,
        [0]
    );
    for file in ["out.wscode", "out.cu", "out.metal"] {
        assert!(root.join(file).metadata().unwrap().len() > 0);
    }
    assert_eq!(fs::read_dir(root.join("cache/v1/code")).unwrap().count(), 0);
}

#[test]
fn output_staging_failure_keeps_previous_files_intact() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("M.tla"),
        "---- MODULE M ----\nVARIABLE x\nInit == x = FALSE\nNext == x' = ~x\n====\n",
    )
    .unwrap();
    fs::write(root.join("M.cfg"), "INIT Init NEXT Next\n").unwrap();
    fs::write(root.join("model.rs"), "prior").unwrap();
    fs::create_dir(root.join("model.gpu.lir")).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(root)
        .args(["gen", "M.tla", "M.cfg", "model.rs", "--target", "lir"])
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert_eq!(fs::read(root.join("model.rs")).unwrap(), b"prior");
    assert_eq!(fs::read_dir(root).unwrap().count(), 4);
}
