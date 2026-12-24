//! The xtask binary end to end, against fake generators and hosts

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::Mutex;

use clap::Parser;
use xtask::cli::{Cli, Cmd, GenCmd, VerifyCmd};
use xtask::generate::GEN_MODELS;
use xtask::verify::compact::{ModelSpec, buckets_for, per_bucket};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_path_buf()
}

/// Held while a test writes a script or spawns xtask: a child forked while another test's
/// script is still open for writing keeps that descriptor until it execs, and running the
/// script then fails with ETXTBSY
static SPAWN: Mutex<()> = Mutex::new(());

fn script(dir: &Path, name: &str, body: &str) -> PathBuf {
    let p = dir.join(name);
    let _held = SPAWN.lock().unwrap_or_else(|e| e.into_inner());
    fs::write(&p, body).unwrap();
    fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
    p
}

fn xtask(args: &[&str], path_prefix: Option<&Path>) -> Output {
    xtask_env(args, path_prefix, &[])
}

fn xtask_env(args: &[&str], path_prefix: Option<&Path>, envs: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_xtask"));
    cmd.args(args);
    for var in ["SWEEP_CFGS", "GEN_TARGET"] {
        cmd.env_remove(var);
    }

    if let Some(dir) = path_prefix {
        let path = std::env::var_os("PATH").unwrap_or_default();
        let mut dirs = vec![dir.to_path_buf()];
        dirs.extend(std::env::split_paths(&path));
        cmd.env("PATH", std::env::join_paths(dirs).unwrap());
    }

    cmd.envs(envs.iter().copied());
    let child = {
        let _held = SPAWN.lock().unwrap_or_else(|e| e.into_inner());
        cmd.stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap()
    };
    child.wait_with_output().unwrap()
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

#[test]
fn command_lines_parse_into_typed_options() {
    let cli = Cli::try_parse_from([
        "xtask",
        "verify",
        "sweep-check",
        "--cfgs",
        "a.cfg,b.cfg",
        "--jobs",
        "2",
    ])
    .unwrap();
    let Cmd::Verify(VerifyCmd::SweepCheck(a)) = cli.cmd else {
        panic!("not sweep-check")
    };
    assert_eq!(a.cfgs, Some(vec!["a.cfg".to_string(), "b.cfg".to_string()]));
    assert_eq!((a.jobs, a.batch, a.threads, a.timeout), (2, 4, 4, 600));

    let cli =
        Cli::try_parse_from(["xtask", "verify", "compact", "host", "lm_c6:1024", "kvs"]).unwrap();
    let Cmd::Verify(VerifyCmd::Compact { models, load, .. }) = cli.cmd else {
        panic!("not compact")
    };
    assert_eq!(load, 0.9);
    assert_eq!(
        models,
        vec![
            ModelSpec {
                name: "lm_c6".into(),
                slots: Some(1024)
            },
            ModelSpec {
                name: "kvs".into(),
                slots: None
            }
        ]
    );

    let cli = Cli::try_parse_from(["xtask", "gen", "models", "--check"]).unwrap();
    assert!(matches!(
        cli.cmd,
        Cmd::Gen(GenCmd::Models { check: true, .. })
    ));

    for bad in ["m:x", "m:1024:256"] {
        assert!(
            Cli::try_parse_from(["xtask", "verify", "compact", "host", bad]).is_err(),
            "{bad}"
        );
    }

    let cli = Cli::try_parse_from([
        "xtask",
        "verify",
        "stress",
        "--reps",
        "2",
        "--threads",
        "1,24",
    ])
    .unwrap();
    let Cmd::Verify(VerifyCmd::Stress(a)) = cli.cmd else {
        panic!("not stress")
    };
    assert_eq!(
        (a.reps.get(), a.threads.map(|t| t.to_string())),
        (2, Some("1,24".into()))
    );
    assert!(Cli::try_parse_from(["xtask", "verify", "stress", "--reps", "0"]).is_err());
    assert!(Cli::try_parse_from(["xtask", "verify", "stress", "--threads", "0"]).is_err());

    let cli =
        Cli::try_parse_from(["xtask", "verify", "sanitizers", "--sanitizers", "thread"]).unwrap();
    let Cmd::Verify(VerifyCmd::Sanitizers(a)) = cli.cmd else {
        panic!("not sanitizers")
    };
    assert_eq!(
        (a.sanitizers.to_string(), a.threads.to_string()),
        ("thread".into(), "1,4,8".into())
    );
    assert!(
        Cli::try_parse_from(["xtask", "verify", "sanitizers", "--sanitizers", "memory"]).is_err()
    );

    let cli = Cli::try_parse_from([
        "xtask",
        "verify-conformance",
        "--pstack",
        "--tlc-test-model",
        "/tmp/test-model",
        "--jobs",
        "3",
        "--threads",
        "2",
    ])
    .unwrap();
    let Cmd::VerifyConformance(a) = cli.cmd else {
        panic!("not verify-conformance")
    };
    assert!(a.pstack);
    assert_eq!(a.tlc_test_model, Some(PathBuf::from("/tmp/test-model")));
    assert_eq!((a.jobs, a.threads, a.timeout), (3, 2, 120));

    let cli = Cli::try_parse_from([
        "xtask",
        "verify",
        "tlc-suite",
        "--tlc-cache",
        "/tmp/tlc-oracle-cache",
        "--jobs",
        "4",
    ])
    .unwrap();
    let Cmd::Verify(VerifyCmd::TlcSuite(a)) = cli.cmd else {
        panic!("not tlc-suite")
    };
    assert_eq!(a.tlc_cache, Some(PathBuf::from("/tmp/tlc-oracle-cache")));
    assert_eq!(a.threads, 1);
    assert_eq!(a.jobs, 4);

    let cli = Cli::try_parse_from([
        "xtask",
        "fuzz",
        "matrix-plan",
        "--total-entries",
        "1600",
        "--shards",
        "8",
        "--fuzztla-ref",
        "fba7108",
    ])
    .unwrap();
    let Cmd::Fuzz(xtask::fuzz::FuzzCommand::MatrixPlan(p)) = cli.cmd else {
        panic!("not matrix-plan")
    };
    assert_eq!((p.total_entries, p.shards, p.seed), (1600, 8, 1));
    assert_eq!(p.fuzztla_ref, "fba7108");
}

const FAKE_GEN: &str = r#"#!/bin/sh
# args: spec cfg out [extra...]
spec=$1 cfg=$2 out=$3; shift 3
[ -n "$FAKE_FAIL" ] && [ "$cfg" = "$FAKE_FAIL" ] && { echo "note: parsing $cfg"; echo "error: 0: unsupported operator"; exit 1; }
echo "// $spec $cfg $*" > "$out"
echo "note: lowering $spec"
echo "$out: 1 words"
"#;

#[test]
fn gen_models_writes_every_model_and_drops_notes() {
    let tmp = tempfile::tempdir().unwrap();
    let fake = script(tmp.path(), "fake-gen", FAKE_GEN);
    let out = tmp.path().join("out");
    let root = repo();
    let o = xtask(
        &[
            "--root",
            root.to_str().unwrap(),
            "gen",
            "models",
            "--gen-bin",
            fake.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
        ],
        None,
    );
    assert!(o.status.success(), "{}", text(&o.stderr));
    assert_eq!(fs::read_dir(&out).unwrap().count(), GEN_MODELS.len());
    assert_eq!(
        fs::read_to_string(out.join("ewd998_n4.rs")).unwrap(),
        "// EWD998.tla EWD998_N4_safety.cfg --inline --int-bits 6\n"
    );
    assert_eq!(
        fs::read_to_string(out.join("voting.rs")).unwrap(),
        "// MCVoting.tla MCVoting.cfg --inline --skip-liveness\n"
    );
    let stdout = text(&o.stdout);
    assert!(!stdout.contains("note:"));
    assert_eq!(
        stdout.lines().next().unwrap(),
        format!("{}: 1 words", out.join("ewd998_n3.rs").display())
    );
}

#[test]
fn gen_models_fails_when_the_generator_refuses_a_model() {
    let tmp = tempfile::tempdir().unwrap();
    let fake = script(tmp.path(), "fake-gen", FAKE_GEN);
    let out = tmp.path().join("out");
    let root = repo();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_xtask"));
    cmd.args([
        "--root",
        root.to_str().unwrap(),
        "gen",
        "models",
        "--gen-bin",
        fake.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ])
    .env("FAKE_FAIL", "MC_c9.cfg");
    let o = cmd.output().unwrap();
    assert_eq!(o.status.code(), Some(1));
    assert!(
        text(&o.stderr).contains("lm_c9: note: parsing MC_c9.cfg\nerror: 0: unsupported operator"),
        "{}",
        text(&o.stderr)
    );
    // the rest still generate
    assert!(out.join("lm_c10.rs").is_file());
}

#[test]
fn gen_models_check_reports_files_that_differ_from_model_gen() {
    let tmp = tempfile::tempdir().unwrap();
    let fake = script(tmp.path(), "fake-gen", FAKE_GEN);
    let root = repo();
    let o = xtask(
        &[
            "--root",
            root.to_str().unwrap(),
            "gen",
            "models",
            "--check",
            "--gen-bin",
            fake.to_str().unwrap(),
            "--target-dir",
            tmp.path().to_str().unwrap(),
        ],
        None,
    );
    assert_eq!(o.status.code(), Some(1));
    let err = text(&o.stderr);
    assert!(
        err.contains("differs from model/gen: ewd998_n3.rs"),
        "{err}"
    );
    assert_eq!(
        err.matches("differs from model/gen").count(),
        GEN_MODELS.len()
    );
    assert!(tmp.path().join("gen-models-check/pc_r3.rs").is_file());
}

/// A host binary that prints a summary of 1,000 distinct states, with the compact table's own
/// numbers under `--compact`
const FAKE_HOST: &str = r#"#!/bin/sh
[ "$1" = gen-cpu-bfs ] || exit 2
model= compact= slots= prev=
for a in "$@"; do
  case "$prev" in --model) model=$a;; --compact) compact=$a;; --slots) slots=$a;; esac
  prev=$a
done
[ "$slots" = 1024 ] || { echo "Error: --slots $slots" >&2; exit 1; }
extra="{}"
[ -n "$compact" ] && extra="{\"compact\": {\"buckets\": $compact, \"load\": 0.5, \"bytes_per_state\": 9.0}}"
printf '{"spec": "%s", "distinct": 1000, "generated_all": 5000, "generated_in_model": 5000, "depth": 9, "widest_level": 1, "seconds": 0.25, "extra": %s}\n' "$model" "$extra"
"#;

#[test]
fn verify_compact_sizes_the_compact_run_from_the_plain_one() {
    let tmp = tempfile::tempdir().unwrap();
    let host = script(tmp.path(), "fake-host", FAKE_HOST);
    let o = xtask(
        &["verify", "compact", host.to_str().unwrap(), "m1:1024"],
        None,
    );
    assert!(o.status.success(), "{}", text(&o.stderr));
    assert_eq!(
        text(&o.stdout),
        "m1\tOK\t1000/5000/5000/9/1\t1000/5000/5000/9/1\tbuckets 139 load 0.500 9.00 B/state\tplain 0.250 s compact 0.250 s\n"
    );
}

#[test]
fn compact_buckets_match_the_cset_layout() {
    assert_eq!(per_bucket(128), 8);
    assert_eq!(per_bucket(1 << 28), 12);
    assert_eq!(buckets_for(1000, 0.9), 139);
    assert_eq!(buckets_for(1, 0.9), 16);
}

#[test]
fn homebrew_needs_one_digest_for_each_platform() {
    let tmp = tempfile::tempdir().unwrap();
    let sums = tmp.path().join("SHA256SUMS.txt");
    let run = |tag: &str| xtask(&["homebrew", tag, sums.to_str().unwrap()], None);
    let mut lines = String::new();
    for (i, target) in [
        "aarch64-apple-darwin",
        "x86_64-apple-darwin",
        "aarch64-unknown-linux-gnu",
        "x86_64-unknown-linux-gnu",
    ]
    .iter()
    .enumerate()
    {
        lines.push_str(&format!("{i:064x} *warpspec-v1.2.3-rc.1-{target}.tar.gz\n"));
    }
    fs::write(&sums, &lines).unwrap();
    let o = run("v1.2.3-rc.1");
    assert!(o.status.success(), "{}", text(&o.stderr));
    let formula = text(&o.stdout);
    assert!(formula.contains("version \"1.2.3-rc.1\""));
    for i in 0..4 {
        assert!(formula.contains(&format!("sha256 \"{i:064x}\"")));
    }
    assert!(!run("1.2.3-rc.1\n").status.success());
    fs::write(&sums, lines.repeat(2)).unwrap();
    let o = run("1.2.3-rc.1");
    assert_eq!(o.status.code(), Some(1));
    assert!(o.stdout.is_empty());
}

#[test]
fn internal_ids_distinguish_source_and_commit_rules() {
    let label = format!("Phase {}", 42);
    let result = xtask_env(
        &["check-internal-ids", "--check-env", "PR title", "TITLE"],
        None,
        &[("TITLE", &label)],
    );
    assert_eq!(result.status.code(), Some(1));
    assert!(text(&result.stderr).contains("PR title:1: [phase]"));
}

#[test]
fn invalid_commit_range_is_a_usage_error() {
    let result = xtask(
        &[
            "check-internal-ids",
            "--commit-range",
            "not-a-revision..HEAD",
        ],
        None,
    );
    assert_eq!(result.status.code(), Some(2));
}

#[test]
fn commit_checks_include_file_rules() {
    for name in ["Wave", "Gate"] {
        let title = format!("Address {name} {} feedback", 6);
        let out = xtask_env(
            &["check-internal-ids", "--check-env", "PR title", "TITLE"],
            None,
            &[("TITLE", &title)],
        );
        assert_eq!(out.status.code(), Some(1));
        assert!(text(&out.stderr).contains(&format!("PR title:1: [{}]", name.to_lowercase())));
    }
}

#[test]
fn gen_models_exports_only_the_verified_kernel_snapshots() {
    let tmp = tempfile::tempdir().unwrap();
    let root = repo();
    let output = xtask(
        &[
            "--root",
            root.to_str().unwrap(),
            "gen",
            "models",
            "--check",
            "--out",
            tmp.path().to_str().unwrap(),
        ],
        None,
    );
    assert!(output.status.success(), "{}", text(&output.stderr));
    assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), GEN_MODELS.len());
    for model in GEN_MODELS {
        let name = format!("{}.rs", model.name);
        assert_eq!(
            fs::read(tmp.path().join(&name)).unwrap(),
            fs::read(root.join("model/gen").join(name)).unwrap()
        );
    }
}
