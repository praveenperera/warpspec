//! Exercise the same planner and release commands as the workflows

#[path = "fixtures/release.rs"]
mod release;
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
    let sha = "a".repeat(40);
    let shards = release::shards(&sha);
    for (index, job) in (1..=18).zip(jobs) {
        assert_eq!(job["part"], "soundness_audit");
        assert_eq!(job["shard"], format!("{index}/18"));
        assert_eq!(shards[index - 1]["index"], index);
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
    let evidence = release::evidence(&sha, shards.clone(), b"x86_64-unknown-linux-gnu.tar.gz");
    fs::write(dir.join("evidence.json"), evidence.to_string()).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_xtask"))
            .current_dir(dir)
            .args(["verify", "release-record"])
            .args(args)
            .args([
                "--commit",
                &sha,
                "--previous-commit",
                release::PREVIOUS,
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
fn collector_reads_the_producers_check_summary_and_libtest_output() {
    use std::collections::BTreeMap;
    use xtask::fuzz::diff::{
        Check, CheckSummary,
        coverage::{Terminal, Threshold},
    };

    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let row = CheckSummary {
        threshold: Threshold {
            min_compared: 25,
            min_coverage_pct: 50,
        },
        mode: Check::Jit.mode(),
        mandatory: true,
        outcomes: std::iter::repeat_n(Terminal::Matched, 100).collect(),
        reasons: BTreeMap::new(),
        actual_backend: BTreeMap::from([("jit".into(), 100)]),
        matched_backend: BTreeMap::from([("jit".into(), 100)]),
        cache: BTreeMap::from([("built", 100)]),
        shortfall: None,
    };
    let raw = json!({"template":"random","specs":100,"passed":true,"failures":[],"mismatches":[],
                     "comparisons":row.outcomes,"per_check":{"jit":row}});
    fs::write(tmp.path().join("summary.json"), raw.to_string()).unwrap();
    fs::write(tmp.path().join("audit.log"),"test a::b ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 17 filtered out\n").unwrap();
    let output = Command::new("python3")
        .current_dir(root.join("scripts"))
        .args([
            "-c",
            r#"
import json, sys
from pathlib import Path
from release_evidence import campaign, tests
base = Path(sys.argv[1])
print(json.dumps([campaign(base / "summary.json"), tests(base / "audit.log", 17)]))
"#,
        ])
        .arg(tmp.path())
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let result: Value = serde_json::from_slice(&output.stdout).unwrap();
    let fixture = release::evidence(&"a".repeat(40), vec![], b"archive");
    assert_eq!(
        result[0]["per_check"]["jit"],
        fixture["summaries"]["fuzz_diff"][0]["per_check"]["jit"]
    );
    assert_eq!(result[1], json!(["a::b"]));
}
