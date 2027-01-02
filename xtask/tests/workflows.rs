//! Exercise the same planner and release commands as the workflows

#[path = "fixtures/release.rs"]
mod release;
use std::fs;
use std::process::Command;

use serde_json::{Value, json};
use yaml_rust2::{Yaml, YamlLoader};

#[test]
fn audit_retry_counts_only_requested_shards_on_one_commit() {
    let ci = |args: &[&str]| {
        Command::new("python3")
            .arg(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../scripts/ci_tests.py"
            ))
            .args(args)
            .output()
            .unwrap()
    };
    let matrix = |ids: &str| ci(&["matrix", "--soundness-only", ids]);
    for invalid in ["0", "19", "1,1", "2,", "-1", "x"] {
        assert_eq!(matrix(invalid).status.code(), Some(2), "{invalid}");
    }
    let plan = String::from_utf8(matrix("2, 18").stdout).unwrap();
    let plan: Value = serde_json::from_str(plan.trim().strip_prefix("matrix=").unwrap()).unwrap();
    let jobs = plan["include"].as_array().unwrap();
    assert_eq!(jobs.len(), 2);
    assert_eq!(jobs[0]["shard"], "2/18");
    assert_eq!(jobs[1]["shard"], "18/18");

    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().to_str().unwrap();
    let record = |id: u32, text: &str| {
        let path = tmp.path().join(format!("audit-result-{id}"));
        fs::create_dir_all(&path).unwrap();
        fs::write(path.join("result"), text).unwrap();
    };
    let summary = |ids| ci(&["audit-summary", dir, "head", ids]);
    let flat = tmp.path().join("result");
    fs::write(&flat, "head 2/18 success\n").unwrap();
    let single = summary("2");
    assert!(single.status.success());
    assert!(
        String::from_utf8(single.stdout)
            .unwrap()
            .contains("completed 1, failed 0, missing 17")
    );
    assert_eq!(summary("2,18").status.code(), Some(2));
    record(1, "head 2/18 success");
    assert_eq!(summary("2").status.code(), Some(2));
    fs::remove_file(flat).unwrap();
    assert!(summary("2").status.success());
    record(2, "head 18/18 failure");
    let failed = summary("");
    assert_eq!(failed.status.code(), Some(2));
    assert!(
        String::from_utf8(failed.stdout)
            .unwrap()
            .contains("expected 18, completed 1, failed 1, missing 16")
    );
    record(2, "base 18/18 success");
    assert_eq!(summary("2,18").status.code(), Some(2));
    record(2, "head 18/18 success");
    assert!(summary("2,18").status.success());
    assert_eq!(summary("").status.code(), Some(2));
    record(3, "head 18/18 success");
    assert_eq!(summary("2,18").status.code(), Some(2));
}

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
    let (audit, rustc): (Vec<_>, Vec<_>) = plan["include"]
        .as_array()
        .unwrap()
        .iter()
        .partition(|job| job["part"] == "soundness_audit");
    assert_eq!(audit.len(), 18);
    for part in [
        "rustc-check",
        "rustc-cli",
        "rustc-tlc",
        "rustc-cross_product",
    ] {
        assert!(rustc.iter().any(|job| job["part"] == part), "{part}");
    }
    let sha = "a".repeat(40);
    let shards = release::shards(&sha);
    for (index, job) in (1..=18).zip(audit) {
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

fn workflow(text: &str) -> Yaml {
    YamlLoader::load_from_str(text).unwrap().remove(0)
}

fn steps(job: &Yaml) -> &[Yaml] {
    job["steps"].as_vec().unwrap()
}

fn uses<'a>(job: &'a Yaml, action: &str) -> Vec<&'a Yaml> {
    steps(job)
        .iter()
        .filter(|step| {
            step["uses"]
                .as_str()
                .is_some_and(|name| name.starts_with(&format!("{action}@")))
        })
        .collect()
}

#[test]
fn nightly_fuzzing_shares_one_build_across_every_campaign() {
    use xtask::fuzz::templates::Template;
    let nightly = workflow(include_str!("../../.github/workflows/fuzztla-nightly.yml"));
    let jobs = nightly["jobs"].as_hash().unwrap();
    let matrix = jobs[&Yaml::from_str("adversarial")]["strategy"]["matrix"]["template"]
        .as_vec()
        .unwrap();
    let labels: Vec<_> = matrix.iter().map(|v| v.as_str().unwrap()).collect();
    assert_eq!(labels, Template::ADVERSARIAL.map(Template::label));

    let runs = |job: &Yaml, text: &str| {
        steps(job)
            .iter()
            .filter(|step| step["run"].as_str().is_some_and(|run| run.contains(text)))
            .cloned()
            .collect::<Vec<_>>()
    };
    let mut campaigns = Vec::new();
    for (name, job) in jobs {
        let name = name.as_str().unwrap();
        let prepares = name == "prepare";
        assert_eq!(!runs(job, "cargo ").is_empty(), prepares, "{name}");
        for input in ["customBuild.xml", "CommunityModules-deps.jar"] {
            let found = runs(job, input);
            assert_eq!(found.len(), usize::from(prepares), "{name}: {input}");
            assert!(found.iter().all(|step| step["if"].is_badvalue()));
        }
        if !runs(job, "fuzz diff ").is_empty() {
            campaigns.push(name);
        }
    }
    assert_eq!(campaigns, ["random", "adversarial"]);
}

#[test]
fn only_master_writes_the_benchmark_baseline_cache() {
    let compare = workflow(include_str!("../../.github/workflows/cli-benchmark.yml"));
    let baseline = workflow(include_str!(
        "../../.github/workflows/cli-benchmark-baseline.yml"
    ));
    let triggers = baseline["on"].as_hash().unwrap();
    assert_eq!(triggers.len(), 1);
    assert_eq!(
        baseline["on"]["workflow_run"]["workflows"][0].as_str(),
        compare["name"].as_str()
    );
    let (reader, writer) = (&compare["jobs"]["compare"], &baseline["jobs"]["build"]);
    assert!(uses(reader, "actions/cache/save").is_empty());
    assert!(uses(reader, "actions/cache").is_empty());
    let save = uses(writer, "actions/cache/save");
    let restore = uses(reader, "actions/cache/restore");
    assert_eq!((save.len(), restore.len()), (1, 1));
    assert_eq!(save[0]["with"], restore[0]["with"]);
    assert!(restore[0]["with"]["restore-keys"].is_badvalue());

    // a build variable set in only one workflow would make every lookup miss
    let build_env = |workflow: &Yaml| {
        workflow["env"]
            .as_hash()
            .unwrap()
            .iter()
            .filter(|(name, _)| {
                let name = name.as_str().unwrap();
                name.starts_with("CARGO") || name.starts_with("RUST")
            })
            .map(|(name, value)| (name.clone(), value.clone()))
            .collect::<Vec<_>>()
    };
    assert_eq!(build_env(&compare), build_env(&baseline));
}

#[test]
fn audit_pool_shares_work_but_not_caches_and_rejects_incomplete_runs() {
    use std::os::unix::fs::PermissionsExt;
    use std::path::Path;

    let dir = tempfile::tempdir().unwrap();
    let bin = dir.path().join("audit");
    let report = dir.path().join("summary.json");
    let cache = dir.path().join(".cache/tla-gpu/audit-shards");
    let stale = cache.join("worker-abandoned");
    fs::create_dir_all(&stale).unwrap();
    // case01 blocks until another slot takes case19 from that same shard
    fs::write(&bin, r#"#!/bin/sh
set -eu
if [ "$1" = --list ]; then
    i=20
    while [ "$i" -gt 0 ]; do
        printf 'case%02d: test\n' "$i"
        i=$((i-1))
    done
    exit 0
fi
[ "$1" = --exact ] && [ "$3" = --nocapture ] || exit 42
[ "$CARGO_HOME" = "$LOG/.cargo" ] && [ "$RUSTUP_HOME" = "$LOG/.rustup" ] || exit 43
[ "$CARGO_BUILD_JOBS" = 1 ] || exit 44
echo "$HOME $XDG_CACHE_HOME $WARPSPEC_TEST_CACHE_DIR" > "$LOG/$2"
case "$2" in
    case01) while [ ! -f "$LOG/case19" ] && [ ! -f "$LOG/all" ]; do sleep 0.02; done ;;
    case02) touch "$HOME/warm" ;;
    case19) test -f "$LOG/all" || test -f "$HOME/warm" ;;
    case03) echo 'test result: ok. 0 passed; 0 failed; 1 ignored; 0 measured; 19 filtered out'; exit 0 ;;
    case04) echo 'test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 18 filtered out'; exit 0 ;;
    case05) echo panic >&2; exit 101 ;;
    case06) echo waiting >&2
            (trap 'touch "$LOG/stopped"; exit 0' TERM; while :; do sleep 0.05; done) &
            wait ;;
esac
echo 'test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 19 filtered out'
"#).unwrap();
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_xtask"))
            .env("HOME", dir.path())
            .env_remove("CARGO_HOME")
            .env_remove("RUSTUP_HOME")
            .env("LOG", dir.path())
            .arg("audit-shards")
            .args(args)
            .arg("--bin")
            .arg(&bin)
            .arg("--json-out")
            .arg(&report)
            .args(["--workers", "2", "--test-timeout-secs", "3"])
            .output()
            .unwrap()
    };
    for args in [
        &["0/18"][..],
        &["1/17"],
        &["1/18", "1/18"],
        &["--all", "1/18"],
        &[],
    ] {
        assert!(!run(args).status.success());
        assert!(!report.exists());
    }
    let out = run(&["1/18", "2/18"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let read = || serde_json::from_slice::<Value>(&fs::read(&report).unwrap()).unwrap();
    let json = read();
    assert!(!stale.exists());
    assert_eq!(json["total_tests"], 20);
    assert_eq!(json["prebuilt"], true);
    assert_eq!(json["test_list_sha256"].as_str().unwrap().len(), 64);
    assert!(json.get("soundness_audit").is_none());
    assert_eq!(json["shards"].as_array().unwrap().len(), 2);
    assert_eq!(json["shards"][1]["passed"], 2);
    assert_eq!(json["shards"][0]["total"], 2);
    assert!(!dir.path().join("case03").exists());
    let paths = |name| fs::read_to_string(dir.path().join(name)).unwrap();
    let first = paths("case01");
    let second = paths("case02");
    assert_eq!(second, paths("case19"));
    for (a, b) in first.split_whitespace().zip(second.split_whitespace()) {
        assert_ne!(a, b);
        assert!(Path::new(a).starts_with(&cache) && Path::new(b).starts_with(&cache));
        assert!(!Path::new(a).exists() && !Path::new(b).exists());
    }

    fs::write(dir.path().join("all"), "").unwrap();
    let out = run(&["--all"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(dir.path().join("stopped").exists());
    let json = read();
    let shards = json["shards"].as_array().unwrap();
    assert_eq!(shards.len(), 18);
    assert_eq!(shards[0]["passed"], 2);
    for s in &shards[2..6] {
        assert_eq!(s["failed"], 1);
        assert_eq!(s["passed"], 0);
    }
    assert_eq!(shards[4]["failures"][0]["exit_code"], 101);
    assert_eq!(shards[5]["timed_out"], 1);
    assert_eq!(shards[5]["failures"][0]["test"], "case06");
    assert!(
        shards[5]["failures"][0]["output_tail"]
            .as_str()
            .unwrap()
            .contains("waiting")
    );
    assert_eq!(shards[17]["passed"], 1);
    fs::remove_file(&bin).unwrap();
    assert_eq!(run(&["1/18"]).status.code(), Some(1));
    assert!(!report.exists());
}

#[test]
fn linux_release_builds_have_no_publish_access() {
    let release =
        yaml_rust2::YamlLoader::load_from_str(include_str!("../../.github/workflows/release.yml"))
            .unwrap();
    let jobs = &release[0]["jobs"];
    for name in ["build-linux", "manual-linux-build"] {
        let job = &jobs[name];
        assert_eq!(job["permissions"]["contents"].as_str(), Some("read"));
        assert_eq!(job["permissions"].as_hash().unwrap().len(), 1);
        assert_eq!(
            job["steps"][0]["with"]["ref"].as_str(),
            Some("${{ needs.check-versions.outputs.tested-sha }}")
        );
        assert_eq!(
            job["steps"][0]["with"]["persist-credentials"].as_bool(),
            Some(false)
        );
    }
    let attach = &jobs["attach-linux"];
    assert_eq!(attach["runs-on"].as_str(), Some("ubuntu-24.04"));
    assert_eq!(attach["permissions"]["contents"].as_str(), Some("write"));
    let build = jobs["build-linux"]["steps"]
        .as_vec()
        .unwrap()
        .last()
        .unwrap();
    assert_eq!(build["with"]["name"].as_str(), Some("linux-x64"));
    assert_eq!(attach["steps"][0]["with"]["name"], build["with"]["name"]);
    for (job, required) in [
        ("attach-linux", "build-linux"),
        ("release-record", "attach-linux"),
        ("publish-release", "release-record"),
    ] {
        assert!(
            jobs[job]["needs"]
                .as_vec()
                .unwrap()
                .iter()
                .any(|dep| dep.as_str() == Some(required))
        );
    }
    let targets = jobs["upload-assets"]["strategy"]["matrix"]["include"]
        .as_vec()
        .unwrap();
    assert_eq!(targets.len(), 4);
    assert!(
        targets
            .iter()
            .all(|row| row["target"].as_str().unwrap() != "x86_64-unknown-linux-gnu")
    );
}

#[test]
fn label_changes_cannot_replace_required_checks_with_skips() {
    let [ci, audit] = [
        include_str!("../../.github/workflows/ci.yml"),
        include_str!("../../.github/workflows/soundness-audit.yml"),
    ]
    .map(|source| {
        yaml_rust2::YamlLoader::load_from_str(source)
            .unwrap()
            .remove(0)
    });
    for workflow in [&ci, &audit] {
        // the default pull request events exclude label changes
        let trigger = &workflow["on"]["pull_request"];
        assert_eq!(trigger["branches"][0].as_str(), Some("master"));
        assert!(trigger["types"].is_badvalue());
    }
    let required = &ci["jobs"]["ci-required"];
    assert_eq!(required["if"].as_str(), Some("always()"));
    assert!(
        required["needs"]
            .as_vec()
            .unwrap()
            .iter()
            .any(|job| job.as_str() == Some("choose-runner"))
    );
    assert_eq!(
        audit["jobs"]["inventory"]["if"].as_str(),
        Some("always() && needs.plan.result != 'skipped'")
    );
}
