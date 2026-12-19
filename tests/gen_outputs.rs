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
