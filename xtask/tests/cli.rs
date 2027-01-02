//! The xtask command line and binary end to end

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use clap::Parser;
use xtask::cli::{Cli, Cmd, GenCmd, VerifyCmd};
use xtask::generate::GEN_MODELS;
use xtask::verify::conformance::Engine;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_path_buf()
}

fn xtask(args: &[&str]) -> Output {
    xtask_env(args, &[])
}

fn xtask_env(args: &[&str], envs: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_xtask"));
    cmd.args(args)
        .env_remove("SWEEP_CFGS")
        .env_remove("WARPSPEC_BIN")
        .envs(envs.iter().copied());
    cmd.output().unwrap()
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
    assert_eq!((a.jobs, a.threads, a.timeout), (2, 4, 600));
    assert_eq!(a.cpu_backend, Engine::Jit);
    // storage is one choice, and Metal is no CPU engine
    for conflict in [
        ["sweep-check", "--spill", "64", "--auto-ram=1M"],
        ["traces", "--metal", "--cpu-backend", "jit"],
    ] {
        let args = ["xtask", "verify"].into_iter().chain(conflict);
        assert!(Cli::try_parse_from(args).is_err(), "{conflict:?}");
    }

    let cli = Cli::try_parse_from(["xtask", "gen", "models", "--check"]).unwrap();
    assert!(matches!(
        cli.cmd,
        Cmd::Gen(GenCmd::Models { check: true, .. })
    ));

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

#[test]
fn homebrew_needs_one_digest_for_each_platform() {
    let tmp = tempfile::tempdir().unwrap();
    let sums = tmp.path().join("SHA256SUMS.txt");
    let run = |tag: &str| xtask(&["homebrew", tag, sums.to_str().unwrap()]);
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
        &[("TITLE", &label)],
    );
    assert_eq!(result.status.code(), Some(1));
    assert!(text(&result.stderr).contains("PR title:1: [phase]"));
}

#[test]
fn invalid_commit_range_is_a_usage_error() {
    let result = xtask(&[
        "check-internal-ids",
        "--commit-range",
        "not-a-revision..HEAD",
    ]);
    assert_eq!(result.status.code(), Some(2));
}

#[test]
fn commit_checks_include_file_rules() {
    for name in ["Wave", "Gate"] {
        let title = format!("Address {name} {} feedback", 6);
        let out = xtask_env(
            &["check-internal-ids", "--check-env", "PR title", "TITLE"],
            &[("TITLE", &title)],
        );
        assert_eq!(out.status.code(), Some(1));
        assert!(text(&out.stderr).contains(&format!("PR title:1: [{}]", name.to_lowercase())));
    }
}

#[cfg(unix)]
#[test]
fn gen_models_fails_on_a_model_whose_sources_are_refused() {
    let tmp = tempfile::tempdir().unwrap();
    let root = repo();
    for shared in ["crates", "model"] {
        std::os::unix::fs::symlink(root.join(shared), tmp.path().join(shared)).unwrap();
    }
    let first = &GEN_MODELS[0];
    let source = tmp.path().join("specs").join(first.dir);
    fs::create_dir_all(&source).unwrap();
    for file in fs::read_dir(root.join("specs").join(first.dir)).unwrap() {
        let file = file.unwrap();
        if file.file_type().unwrap().is_file() {
            fs::copy(file.path(), source.join(file.file_name())).unwrap();
        }
    }
    fs::write(
        source.join(first.spec),
        "---- MODULE Broken ----\nInit ==\n====\n",
    )
    .unwrap();

    let out = tmp.path().join("out");
    let output = xtask(&[
        "--root",
        tmp.path().to_str().unwrap(),
        "gen",
        "models",
        "--out",
        out.to_str().unwrap(),
    ]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output.stdout));
    let err = text(&output.stderr);
    assert!(
        err.contains(&format!("{}: cannot resolve fixture sources", first.name)),
        "{err}"
    );
    assert!(!out.exists(), "a refused run copied models");
}

#[test]
fn gen_models_exports_only_the_verified_kernel_snapshots() {
    let tmp = tempfile::tempdir().unwrap();
    let root = repo();
    let output = xtask(&[
        "--root",
        root.to_str().unwrap(),
        "gen",
        "models",
        "--check",
        "--out",
        tmp.path().to_str().unwrap(),
    ]);
    assert!(output.status.success(), "{}", text(&output.stderr));
    assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), GEN_MODELS.len());
    assert_eq!(
        text(&output.stdout),
        format!("{} built-in model snapshots verified\n", GEN_MODELS.len())
    );
    for model in GEN_MODELS {
        let name = format!("{}.rs", model.name);
        assert_eq!(
            fs::read(tmp.path().join(&name)).unwrap(),
            fs::read(root.join("model/gen").join(name)).unwrap()
        );
    }
}

#[cfg(unix)]
#[test]
fn gen_models_check_reports_files_that_differ_from_model_gen() {
    use std::os::unix::fs::symlink;

    let tmp = tempfile::tempdir().unwrap();
    let root = repo();
    symlink(root.join("specs"), tmp.path().join("specs")).unwrap();
    symlink(root.join("crates"), tmp.path().join("crates")).unwrap();

    let model_dir = tmp.path().join("model");
    let gen_dir = model_dir.join("gen");
    fs::create_dir_all(&gen_dir).unwrap();
    fs::copy(
        root.join("model/builtins.sha256"),
        model_dir.join("builtins.sha256"),
    )
    .unwrap();
    for model in GEN_MODELS {
        let name = format!("{}.rs", model.name);
        fs::copy(root.join("model/gen").join(&name), gen_dir.join(&name)).unwrap();
    }

    let first = GEN_MODELS[0].name;
    let first_path = gen_dir.join(format!("{first}.rs"));
    let original = fs::read(&first_path).unwrap();
    let mut drifted = original.clone();
    drifted.extend_from_slice(b"\n// drifted\n");
    fs::write(&first_path, &drifted).unwrap();

    let out = xtask(&[
        "--root",
        tmp.path().to_str().unwrap(),
        "gen",
        "models",
        "--check",
    ]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out.stderr));
    let err = text(&out.stderr);
    assert!(
        err.contains(&format!("changed kernel fixture or inputs: {first}")),
        "{err}"
    );
    assert_eq!(
        err.matches("changed kernel fixture or inputs:").count(),
        1,
        "{err}"
    );
    assert!(
        err.contains("built-in fixtures do not match model/builtins.sha256"),
        "{err}"
    );

    fs::write(&first_path, &original).unwrap();
    fs::write(gen_dir.join("extra.rs"), b"// stray\n").unwrap();
    let extra_out = xtask(&[
        "--root",
        tmp.path().to_str().unwrap(),
        "gen",
        "models",
        "--check",
    ]);
    assert_eq!(
        extra_out.status.code(),
        Some(1),
        "{}",
        text(&extra_out.stderr)
    );
    let extra_err = text(&extra_out.stderr);
    assert!(
        extra_err.contains("unexpected entry in model/gen: extra.rs"),
        "{extra_err}"
    );
}
