//! Exercise the same planner and release commands as the workflows

use std::fs;
use std::process::Command;

use serde_json::{Value, json};

#[test]
fn release_requires_the_whole_audit_matrix_and_the_candidate_bytes() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap();
    let output = Command::new("python3")
        .current_dir(root)
        .args(["scripts/ci_tests.py", "matrix", "--soundness-only"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let matrix = String::from_utf8(output.stdout).unwrap();
    let plan: Value = serde_json::from_str(matrix.trim().strip_prefix("matrix=").unwrap()).unwrap();
    let jobs = plan["include"].as_array().unwrap();
    assert_eq!(jobs.len(), 18);
    let mut shards = Vec::new();
    for (index, job) in (1..=18).zip(jobs) {
        assert_eq!(job["part"], "soundness_audit");
        assert_eq!(job["shard"], format!("{index}/18"));
        shards.push(json!({"index": index, "passed": 1, "failed": 0, "status": "passed"}));
    }

    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("dist")).unwrap();
    for suffix in [
        "x86_64-unknown-linux-gnu.tar.gz",
        "aarch64-unknown-linux-gnu.tar.gz",
        "aarch64-apple-darwin.tar.gz",
        "x86_64-apple-darwin.tar.gz",
        "x86_64-pc-windows-msvc.zip",
    ] {
        fs::write(dir.join(format!("dist/warpspec-v1.2.3-{suffix}")), suffix).unwrap();
    }
    let sha = "a".repeat(40);
    let check = json!({"commit_sha":sha,"passed":true});
    let counts = json!({"matched":1,"mismatched":0,"refused":0,"timed_out":0,"harness_error":0});
    let workflows: Vec<_> = ["CI","Soundness audit","FuzzTLA stock matrix"].iter().enumerate()
        .map(|(i,name)| json!({"name":name,"run_id":i+1,"attempt":1,"head_sha":sha,"conclusion":"success"})).collect();
    let evidence = json!({
        "tlc_version":"2.20","corpus_revisions":{"Examples":sha},"workflows":workflows,
        "soundness_audit":{"total_shards":jobs.len(),"shards":shards},
        "comparisons":{"tlc_suite":counts,"fuzz_diff":counts,"fuzztla":counts,"cross_product":counts},
        "hardware_checks":{"cuda_rtx5090":check,"metal_macos":check,"cargo_less_smoke":check,"perf_rss":check}
    });
    fs::write(dir.join("evidence.json"), evidence.to_string()).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_xtask"))
            .current_dir(dir)
            .args(["verify", "release-record"])
            .args(args)
            .args([
                "--commit",
                &sha,
                "--version",
                "1.2.3",
                "--archives-dir",
                "dist",
            ])
            .output()
            .unwrap()
    };
    let verify = || run(&["verify", "record.json"]);
    assert!(!verify().status.success());
    let generated = run(&[
        "generate",
        "--evidence",
        "evidence.json",
        "--out",
        "record.json",
    ]);
    assert!(generated.status.success(), "{generated:?}");
    assert_eq!(verify().status.code(), Some(0));
    let path = dir.join("record.json");
    let good: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    for (field, bad) in [
        ("/commit_sha", json!("b".repeat(40))),
        ("/workflows/0/conclusion", json!("cancelled")),
        ("/soundness_audit/shards", json!(&shards[..17])),
        ("/soundness_audit/shards/17/status", json!("skipped")),
    ] {
        let mut record = good.clone();
        *record.pointer_mut(field).unwrap() = bad;
        fs::write(&path, record.to_string()).unwrap();
        assert_eq!(verify().status.code(), Some(1), "{field}");
    }
    fs::write(&path, good.to_string()).unwrap();
    fs::write(
        dir.join("dist/warpspec-v1.2.3-x86_64-pc-windows-msvc.zip"),
        "changed",
    )
    .unwrap();
    assert_eq!(verify().status.code(), Some(1));
}

#[test]
fn nightly_runs_every_adversarial_template_with_community_modules() {
    use xtask::fuzz::templates::Template;
    let workflow = yaml_rust2::YamlLoader::load_from_str(include_str!(
        "../../.github/workflows/fuzztla-nightly.yml"
    ))
    .unwrap();
    let job = &workflow[0]["jobs"]["adversarial"];
    let matrix = job["strategy"]["matrix"]["template"].as_vec().unwrap();
    let labels: Vec<_> = matrix.iter().map(|v| v.as_str().unwrap()).collect();
    assert_eq!(labels, Template::ADVERSARIAL.map(Template::label));
    let install = job["steps"]
        .as_vec()
        .unwrap()
        .iter()
        .find(|step| {
            step["run"]
                .as_str()
                .is_some_and(|run| run.contains("CommunityModules-deps.jar"))
        })
        .unwrap();
    assert!(install["if"].is_badvalue());
}
