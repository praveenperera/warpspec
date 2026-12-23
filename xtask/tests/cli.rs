//! The xtask binary end to end, against fake generators, hosts and GPU tools

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::Mutex;

use clap::Parser;
use xtask::cli::{Cli, Cmd, GenCmd, VerifyCmd};
use xtask::generate::GEN_MODELS;
use xtask::gpu_run::{Phase, Phases};
use xtask::verify::bundle::MaxBytes;
use xtask::verify::compact::ModelSpec;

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
    for var in [
        "TLAGPU_BIN",
        "GPU_RUN_DRY",
        "TLAGPU_ARGS_ONLY",
        "SWEEP_CFGS",
        "GEN_TARGET",
        "GPU_SANITIZERS",
    ] {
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

    let cli = Cli::try_parse_from([
        "xtask",
        "verify",
        "compact",
        "--gpu",
        "host",
        "lm_c6:1024:256",
        "kvs",
    ])
    .unwrap();
    let Cmd::Verify(VerifyCmd::Compact {
        gpu, models, load, ..
    }) = cli.cmd
    else {
        panic!("not compact")
    };
    assert!(gpu);
    assert_eq!(load, 0.9);
    assert_eq!(
        models,
        vec![
            ModelSpec {
                name: "lm_c6".into(),
                slots: Some(1024),
                frontier: Some(256)
            },
            ModelSpec {
                name: "kvs".into(),
                slots: None,
                frontier: None
            }
        ]
    );

    let cli = Cli::try_parse_from(["xtask", "gen", "models", "--check"]).unwrap();
    assert!(matches!(
        cli.cmd,
        Cmd::Gen(GenCmd::Models { check: true, .. })
    ));

    assert!(Cli::try_parse_from(["xtask", "verify", "gpu-build", "--arch", "89"]).is_err());
    assert!(Cli::try_parse_from(["xtask", "verify", "gpu-suite", "t", "check,gencheckk"]).is_err());
    assert!(Cli::try_parse_from(["xtask", "verify", "compact", "host", "m:x"]).is_err());

    // an empty phase list is the default, as the script's ${2:-check,bench,fp}
    let cli = Cli::try_parse_from(["xtask", "verify", "gpu-suite", "t", ""]).unwrap();
    let Cmd::Verify(VerifyCmd::GpuSuite(a)) = cli.cmd else {
        panic!("not gpu-suite")
    };
    assert_eq!(a.phases.to_string(), "check,bench,fp");

    let max = |extra: &[&str]| {
        let cli = Cli::try_parse_from([&["xtask", "verify", "gpu-build"], extra].concat()).unwrap();
        let Cmd::Verify(VerifyCmd::GpuBuild(a)) = cli.cmd else {
            panic!("not gpu-build")
        };
        a.max_bytes
    };
    assert_eq!(max(&[]), MaxBytes::At(1_000_000));
    assert_eq!(max(&["--max-bytes", "unlimited"]), MaxBytes::Unlimited);
    assert_eq!(max(&["--max-bytes", "4000000"]), MaxBytes::At(4_000_000));
    assert!(
        MaxBytes::At(1_000_000).admits(1_000_000) && !MaxBytes::At(1_000_000).admits(1_000_001)
    );
    assert!(Cli::try_parse_from(["xtask", "verify", "gpu-build", "--max-bytes", "1MB"]).is_err());

    let phases: Phases = "genpc,check".parse().unwrap();
    assert!(phases.has(Phase::Check) && phases.has(Phase::Genpc) && !phases.has(Phase::Bench));
    // the suite's order, whatever the order given
    assert_eq!(phases.to_string(), "check,genpc");

    // every sanitizer gate runs all three compute-sanitizer tools unless told otherwise
    let tools = |extra: &[&str]| {
        let cli =
            Cli::try_parse_from([&["xtask", "verify", "gpu-suite", "t"], extra].concat()).unwrap();
        let Cmd::Verify(VerifyCmd::GpuSuite(a)) = cli.cmd else {
            panic!("not gpu-suite")
        };
        a.sanitizers.to_string()
    };
    assert_eq!(tools(&[]), "memcheck,racecheck,synccheck");
    assert_eq!(
        tools(&["--sanitizers", "synccheck,memcheck"]),
        "memcheck,synccheck"
    );
    // initcheck runs only when asked for
    assert_eq!(tools(&["--sanitizers", "initcheck"]), "initcheck");
    assert_eq!(
        tools(&["--sanitizers", "initcheck,memcheck"]),
        "memcheck,initcheck"
    );
    for bad in ["boguscheck", "memcheck,boguscheck"] {
        assert!(
            Cli::try_parse_from(["xtask", "verify", "gpu-suite", "t", "--sanitizers", bad])
                .is_err(),
            "{bad}"
        );
    }
    assert!(
        Cli::try_parse_from(["xtask", "verify", "gpu-suite", "t", "--sanitizers", ""]).is_err()
    );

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

const FAKE_HOST: &str = r#"#!/bin/sh
# a host binary: args-only mode prints nothing; a run prints a summary from a table
[ -n "$TLAGPU_ARGS_ONLY" ] && exit 0
[ "$1" = help ] && exit 0
model= compact= inline=false slots= prev=
for a in "$@"; do
  case "$prev" in --model) model=$a;; --compact) compact=$a;; --slots) slots=$a;; esac
  [ "$a" = --inline ] && inline=true
  prev=$a
done
case " $* " in *" --candidates 4611686018427387904 "*) echo "Error: candidate buffer doesn't fit in memory" >&2; exit 1;; esac
if [ -n "$TLAGPU_PTX" ] && ! grep -q "$model" "$TLAGPU_PTX"; then echo "Error: no kernel ${model}_seed in $TLAGPU_PTX" >&2; exit 1; fi
case "$model" in
  s_a) [ "$slots" = 16777216 ] && { echo "Error: checker error: table full at depth 2" >&2; exit 1; }; d=10 g=20 dep=3;;
  s_b) echo "Error: checker error: encoding overflow" >&2; exit 1;;
  s_c) echo "Error: checker error: invariant violated: Inv" >&2; exit 1;;
  lm_c6) d=724274 g=2729079 dep=61;;
  kvs_small) d=3409605 g=56349379 dep=23;;
  *) d=10 g=20 dep=3;;
esac
extra="{\"inline\": $inline}"
[ -n "$compact" ] && extra="{\"inline\": $inline, \"compact\": {\"buckets\": $compact, \"load\": 0.5, \"bytes_per_state\": 9.0}}"
printf '{"spec": "%s", "distinct": %s, "generated_all": %s, "generated_in_model": %s, "depth": %s, "widest_level": 1, "seconds": 0.25, "extra": %s}\n' "$model" $d $g $g $dep "$extra"
"#;

/// A compute-sanitizer that runs the program it wraps, appends its own flags to
/// `$FAKE_SANITIZER_LOG`, and reports a finding (exit 9) under the `--tool` named by
/// `$FAKE_SANITIZER_FAIL` once the program is not the dry pass's `/usr/bin/true`
const FAKE_SANITIZER: &str = r#"#!/bin/sh
tool=memcheck
prev=
for a in "$@"; do
  case "$a" in */*) break;; esac
  [ "$prev" = --tool ] && tool=$a
  prev=$a
  printf '%s ' "$a" >> "${FAKE_SANITIZER_LOG:-/dev/null}"
done
echo >> "${FAKE_SANITIZER_LOG:-/dev/null}"
while [ $# -gt 0 ] && case "$1" in */*) false;; *) true;; esac; do shift; done
[ $# -eq 0 ] && exit 0
"$@"
rc=$?
if [ "$tool" = "${FAKE_SANITIZER_FAIL:-}" ] && [ "$1" != /usr/bin/true ]; then
  echo "========= ERROR SUMMARY: 1 error"
  exit 9
fi
exit $rc
"#;

/// Fake nvidia-smi and compute-sanitizer (which runs the program it wraps) in `dir`
fn gpu_tools(dir: &Path) {
    script(
        dir,
        "nvidia-smi",
        "#!/bin/sh\necho 'name, driver_version'\necho 'Fake, 1.0'\n",
    );
    script(dir, "compute-sanitizer", FAKE_SANITIZER);
}

#[test]
fn gpu_suite_runs_the_dry_pass_then_the_gates() {
    let tmp = tempfile::tempdir().unwrap();
    gpu_tools(tmp.path());
    let host = script(tmp.path(), "fake-host", FAKE_HOST);
    let root = tmp.path().join("root");
    fs::create_dir_all(&root).unwrap();
    let o = xtask(
        &[
            "--root",
            root.to_str().unwrap(),
            "verify",
            "gpu-suite",
            "t1",
            "kvs,gencheck",
            "--bin",
            host.to_str().unwrap(),
        ],
        Some(tmp.path()),
    );
    let (out, err) = (text(&o.stdout), text(&o.stderr));
    // gencheck: 2 variants x (12 models + 2 models under memcheck, racecheck and
    // synccheck); kvs: 2 x 2 + oversize + large twice
    assert!(
        err.contains("gpu-run dry pass: 43 host command lines and 3 GPU tool flag sets accepted"),
        "{err}"
    );
    assert!(
        out.contains("PASS lm_c6 mask 724274/2729079/61 want 724274/2729079/61\n"),
        "{out}"
    );
    assert!(
        out.contains("FAIL ewd998_n3 inline 10/20/3 want 1520618/11238019/59\n"),
        "{out}"
    );
    for tool in ["memcheck", "racecheck", "synccheck"] {
        assert!(
            out.contains(&format!("{tool} clean (lm_c6 inline)\n")),
            "{out}"
        );
        let file = format!("results/gpu/t1/gen-{tool}-lm_c6-inline.txt");
        assert!(root.join(&file).is_file(), "no {file}");
    }
    assert!(
        out.contains("PASS kvs_small inline 3409605/56349379/23 want 3409605/56349379/23\n"),
        "{out}"
    );
    assert!(out.contains("oversized --candidates refused\nkvs_large levels 10 20 3 0.25 s load 0.5\nkvs_large r1 10 20 3 0.25 s load 0.5\nkvs phase FAILED\n"), "{out}");
    // kvs_medium fails its gate, which fails the job once every phase has run
    assert_eq!(o.status.code(), Some(1));
    let files = root.join("results/gpu/t1");
    assert_eq!(
        fs::read_to_string(files.join("nvidia-smi.txt")).unwrap(),
        "name, driver_version\nFake, 1.0\n"
    );
    assert!(
        fs::read_to_string(files.join("gen-lm_c6-mask.json"))
            .unwrap()
            .contains("\"distinct\": 724274")
    );
}

/// A host binary for the genlive phase: live_weak (with its lasso) and AbaAsynByz match the
/// CPU pass; live_eachdone has no lasso, live_strong_only's stops short of its length,
/// live_counter_init reports another model, live_counter the CPU pass's mode, and the rest
/// the wrong counts
const FAKE_LIVE_HOST: &str = r#"#!/bin/sh
[ -n "$TLAGPU_ARGS_ONLY" ] && exit 0
model= prev=
for a in "$@"; do
  [ "$prev" = --model ] && model=$a
  prev=$a
done
spec=$model mode=gpu-coloring-liveness status=ok prop= d=10 g=20 dep=3
case "$model" in
  live_weak) status=liveness_violated prop=', "property": "EventuallyHit", "lasso": {"stem": 0, "cycle": 2}, "extra": {"liveness": {"lasso_states": {"stem": [0], "cycle": [0, 1, 0]}}}' d=3 g=4 dep=3;;
  live_strong_only) status=liveness_violated prop=', "property": "EventuallyHit", "lasso": {"stem": 0, "cycle": 2}, "extra": {"liveness": {"lasso_states": {"stem": [0], "cycle": [0]}}}' d=3 g=4 dep=3;;
  live_eachdone) status=liveness_violated prop=', "property": "EachDone"' d=7 g=10 dep=3;;
  live_counter_init) spec=live_counter status=property_violated prop=', "property": "line 22, col 15 to line 22, col 19 of module LiveCounter"' d=1 g=1 dep=0;;
  live_counter) mode=cpu-coloring-liveness d=4 g=5 dep=4;;
  live_aba_asyn_byz) d=5843977 g=85612896 dep=45;;
esac
printf '{"spec": "%s", "mode": "%s", "status": "%s"%s, "init": 1, "distinct": %s, "generated_all": %s, "depth": %s, "seconds": 0.5}\n' "$spec" $mode $status "$prop" $d $g $dep
[ $status = ok ]
"#;

/// A compute-sanitizer for the genlive phase: it runs the program, prints the summary the
/// tool prints, with `FAKE_FINDINGS` errors (0 by default) or none under
/// `FAKE_NO_SUMMARY`, and exits as the program did, as the real tool may even on a finding
const FAKE_LIVE_SANITIZER: &str = r#"#!/bin/sh
tool= prev=
while [ $# -gt 0 ] && case "$1" in */*) false;; *) true;; esac; do
  [ "$prev" = --tool ] && tool=$1
  prev=$1
  shift
done
[ $# -eq 0 ] && exit 0
"$@"; s=$?
n=${FAKE_FINDINGS:-0}
[ -n "$FAKE_NO_SUMMARY" ] && exit $s
case "$tool" in
  racecheck) echo "========= RACECHECK SUMMARY: $n hazards displayed ($n errors, 0 warnings)";;
  *) echo "========= ERROR SUMMARY: $n errors";;
esac
exit $s
"#;

/// Runs the genlive phase against `FAKE_LIVE_HOST` and `FAKE_LIVE_SANITIZER` with `envs`
fn genlive(envs: &[(&str, &str)]) -> Output {
    let tmp = tempfile::tempdir().unwrap();
    gpu_tools(tmp.path());
    script(tmp.path(), "compute-sanitizer", FAKE_LIVE_SANITIZER);
    let host = script(tmp.path(), "fake-host", FAKE_LIVE_HOST);
    let root = tmp.path().join("root");
    fs::create_dir_all(&root).unwrap();
    xtask_env(
        &[
            "--root",
            root.to_str().unwrap(),
            "verify",
            "gpu-suite",
            "t1",
            "genlive",
            "--bin",
            host.to_str().unwrap(),
        ],
        Some(tmp.path()),
        envs,
    )
}

#[test]
fn gpu_suite_gates_the_liveness_models_on_the_cpu_verdict() {
    let o = genlive(&[]);
    let (out, err) = (text(&o.stdout), text(&o.stderr));
    // 13 models, 2 models under memcheck, racecheck and synccheck, and 2 timed AbaAsynByz runs
    assert!(
        err.contains("gpu-run dry pass: 21 host command lines and 3 GPU tool flag sets accepted"),
        "{err}"
    );
    // a violation exits nonzero, and its JSON still passes the gate
    assert!(out.contains("PASS live_weak gpu-coloring-liveness liveness_violated EventuallyHit 3/4/3 want liveness_violated EventuallyHit 3/4/3\n"), "{out}");
    assert!(
        out.contains("FAIL live_counter cpu-coloring-liveness ok - 4/5/4 want ok - 4/5/4\n"),
        "{out}"
    );
    assert!(
        out.contains("FAIL live_strong gpu-coloring-liveness ok - 10/20/3 want ok - 3/4/3\n"),
        "{out}"
    );
    assert!(out.contains("FAIL live_strong_only gpu-coloring-liveness liveness_violated EventuallyHit 3/4/3 (no lasso) want liveness_violated EventuallyHit 3/4/3\n"), "{out}");
    assert!(out.contains("FAIL live_eachdone gpu-coloring-liveness liveness_violated EachDone 7/10/3 (no lasso) want liveness_violated EachDone 7/10/3\n"), "{out}");
    // the right verdict from another model's run
    assert!(out.contains("FAIL live_counter gpu-coloring-liveness property_violated line 22, col 15 to line 22, col 19 of module LiveCounter 1/1/0 want property_violated line 22, col 15 to line 22, col 19 of module LiveCounter 1/1/0\n"), "{out}");
    // the fake host's counts for live_ewd998_atd are wrong, so its sanitizer runs are no clean runs
    for tool in ["memcheck", "racecheck", "synccheck"] {
        assert!(
            out.contains(&format!("{tool} clean (live_weak)\n")),
            "{out}"
        );
        assert!(
            out.contains(&format!("{tool} failed (live_ewd998_atd)\n")),
            "{out}"
        );
    }
    assert!(out.contains("aba r2 PASS live_aba_asyn_byz gpu-coloring-liveness ok - 5843977/85612896/45 want ok - 5843977/85612896/45 | 0.5 5843977 85612896 45\n"), "{out}");
    assert!(out.contains("genlive phase FAILED\n"), "{out}");
    assert_eq!(o.status.code(), Some(1));
}

#[test]
fn gpu_suite_fails_genlive_on_a_finding_behind_a_violation() {
    // live_weak's lasso exits 1, and so does the tool on a finding: only its summary tells,
    // and a run it never summarized is no clean run either
    for envs in [[("FAKE_FINDINGS", "2")], [("FAKE_NO_SUMMARY", "1")]] {
        let o = genlive(&envs);
        let out = text(&o.stdout);
        assert!(out.contains("PASS live_weak gpu-coloring-liveness liveness_violated EventuallyHit 3/4/3 want liveness_violated EventuallyHit 3/4/3\n"), "{out}");
        for tool in ["memcheck", "racecheck", "synccheck"] {
            assert!(
                out.contains(&format!("{tool} failed (live_weak)\n")),
                "{envs:?}: {out}"
            );
            assert!(
                !out.contains(&format!("{tool} clean (live_weak)")),
                "{envs:?}: {out}"
            );
        }
        assert!(out.contains("genlive phase FAILED\n"), "{out}");
        assert_eq!(o.status.code(), Some(1));
    }
}

#[test]
fn gpu_suite_fails_gencheck_on_a_sanitizer_finding() {
    let tmp = tempfile::tempdir().unwrap();
    gpu_tools(tmp.path());
    let host = script(tmp.path(), "fake-host", FAKE_HOST);
    let root = tmp.path().join("root");
    fs::create_dir_all(&root).unwrap();
    let log = tmp.path().join("sanitizer.log");
    let o = xtask_env(
        &[
            "--root",
            root.to_str().unwrap(),
            "verify",
            "gpu-suite",
            "t1",
            "gencheck",
            "--bin",
            host.to_str().unwrap(),
        ],
        Some(tmp.path()),
        &[
            ("FAKE_SANITIZER_FAIL", "racecheck"),
            ("FAKE_SANITIZER_LOG", log.to_str().unwrap()),
        ],
    );
    let out = text(&o.stdout);
    assert!(out.contains("memcheck clean (lm_c6 mask)\n"), "{out}");
    assert!(out.contains("racecheck failed (lm_c6 mask)\n"), "{out}");
    assert!(out.contains("synccheck clean (lm_c6 mask)\n"), "{out}");
    assert!(out.contains("gencheck phase FAILED\n"), "{out}");
    // the count gates alone never fail the job, so this exit is the finding's
    assert_eq!(o.status.code(), Some(1), "{out}");

    // the dry pass checks each tool's flags once, then every gate passes them on
    let log = fs::read_to_string(&log).unwrap();
    for tool in ["memcheck", "racecheck", "synccheck"] {
        let flags = format!("--tool {tool} --error-exitcode 9 \n");
        // 2 variants x 2 models, and the dry pass's one check of the flags on /usr/bin/true
        assert_eq!(log.matches(&flags).count(), 4 + 1, "{tool}: {log}");
        let dry = format!("--require-cuda-init no {flags}");
        assert_eq!(log.matches(&dry).count(), 1, "{tool}: {log}");
    }

    // a subset runs only those tools
    let o = xtask_env(
        &[
            "--root",
            root.to_str().unwrap(),
            "verify",
            "gpu-suite",
            "t2",
            "gencheck",
            "--bin",
            host.to_str().unwrap(),
        ],
        Some(tmp.path()),
        &[
            ("FAKE_SANITIZER_FAIL", "racecheck"),
            ("GPU_SANITIZERS", "memcheck"),
        ],
    );
    let out = text(&o.stdout);
    assert!(out.contains("memcheck clean (lm_c6 mask)\n"), "{out}");
    assert!(
        !out.contains("racecheck") && !out.contains("gencheck phase FAILED"),
        "{out}"
    );
    assert_eq!(o.status.code(), Some(0), "{out}");
}

/// A fake `cargo` that writes each argument on its own line to `$FAKE_MODAL_LOG`
const FAKE_MODAL: &str =
    "#!/bin/sh\nprintf '%s\\n' \"$@\" \"$GPU_SANITIZERS\" > \"$FAKE_MODAL_LOG\"\n";

#[test]
fn gpu_modal_forwards_the_sanitizer_list_to_the_container() {
    let tmp = tempfile::tempdir().unwrap();
    script(tmp.path(), "cargo", FAKE_MODAL);
    let log = tmp.path().join("modal.log");
    let run = |envs: &[(&str, &str)]| {
        let _ = fs::remove_file(&log);
        let mut all = vec![("FAKE_MODAL_LOG", log.to_str().unwrap())];
        all.extend_from_slice(envs);
        let o = xtask_env(
            &["--root", repo().to_str().unwrap(), "verify", "gpu-modal"],
            Some(tmp.path()),
            &all,
        );
        (o, fs::read_to_string(&log).unwrap_or_default())
    };

    let (o, args) = run(&[("GPU_SANITIZERS", "synccheck,memcheck")]);
    assert!(o.status.success(), "{}", text(&o.stderr));
    assert!(args.contains("xtask/modal/Cargo.toml\n--\n"));
    assert!(args.ends_with("memcheck,synccheck\n"));
    let (o, args) = run(&[]);
    assert!(o.status.success(), "{}", text(&o.stderr));
    assert!(args.ends_with("memcheck,racecheck,synccheck\n"), "{args}");

    let (o, args) = run(&[("GPU_SANITIZERS", "initcheck")]);
    assert!(o.status.success(), "{}", text(&o.stderr));
    assert!(args.ends_with("\ninitcheck\n"), "{args}");

    // a bad list stops before modal starts a container
    let (o, args) = run(&[("GPU_SANITIZERS", "boguscheck")]);
    assert!(!o.status.success());
    assert_eq!(args, "");
}

#[test]
fn gpu_suite_refuses_a_host_without_args_only_mode() {
    let tmp = tempfile::tempdir().unwrap();
    gpu_tools(tmp.path());
    let host = script(
        tmp.path(),
        "fake-host",
        "#!/bin/sh\necho running for real\n",
    );
    let root = tmp.path().join("root");
    fs::create_dir_all(&root).unwrap();
    let o = xtask(
        &[
            "--root",
            root.to_str().unwrap(),
            "verify",
            "gpu-suite",
            "t1",
            "gencheck",
            "--bin",
            host.to_str().unwrap(),
        ],
        Some(tmp.path()),
    );
    assert_eq!(o.status.code(), Some(1));
    let err = text(&o.stderr);
    assert!(err.contains("has no args-only mode: running for real\ngpu-run: dry pass failed, so nothing ran on the GPU"), "{err}");
    assert!(!root.join("results").exists());
}

#[test]
fn gpu_suite_fails_a_profile_with_no_metrics() {
    let tmp = tempfile::tempdir().unwrap();
    gpu_tools(tmp.path());
    // an ncu that runs the program it wraps but collects nothing
    script(
        tmp.path(),
        "ncu",
        "#!/bin/sh\nwhile [ $# -gt 0 ] && case \"$1\" in */*) false;; *) true;; esac; do shift; done\n[ $# -eq 0 ] && exit 0\necho '==PROF== Connected'\n\"$@\"\n",
    );
    let host = script(tmp.path(), "fake-host", FAKE_HOST);
    let root = tmp.path().join("root");
    fs::create_dir_all(&root).unwrap();
    // only GPU_RUN_DRY=1 stops after the dry pass
    let o = xtask_env(
        &[
            "--root",
            root.to_str().unwrap(),
            "verify",
            "gpu-suite",
            "t1",
            "ncu",
            "--bin",
            host.to_str().unwrap(),
        ],
        Some(tmp.path()),
        &[("GPU_RUN_DRY", "2")],
    );
    let err = text(&o.stderr);
    assert!(
        err.contains("gpu-run dry pass: 1 host command lines and 1 GPU tool flag sets accepted"),
        "{err}"
    );
    assert!(err.contains("ncu collected no metrics; see "), "{err}");
    assert_ne!(o.status.code(), Some(0));
    // the profile streams into its result file
    let profile = fs::read_to_string(root.join("results/gpu/t1/ncu-n4-level17.txt")).unwrap();
    assert!(
        profile.starts_with("==PROF== Connected\n{\"spec\": \"\""),
        "{profile}"
    );
}

#[test]
fn verify_compact_sizes_the_compact_run_from_the_plain_one() {
    let tmp = tempfile::tempdir().unwrap();
    let host = script(
        tmp.path(),
        "fake-host",
        &FAKE_HOST.replace("*) d=10 g=20 dep=3;;", "*) d=1000 g=5000 dep=9;;"),
    );
    let o = xtask(
        &[
            "verify",
            "compact",
            "--gpu",
            host.to_str().unwrap(),
            "m1:1024:256",
        ],
        None,
    );
    assert!(o.status.success(), "{}", text(&o.stderr));
    assert_eq!(
        text(&o.stdout),
        "m1\tOK\t1000/5000/5000/9/1\t1000/5000/5000/9/1\tbuckets 139 load 0.500 9.00 B/state\tplain 0.250 s compact 0.250 s\n"
    );
}

#[test]
fn gpu_run_checks_each_model_against_its_shard_then_the_gates() {
    let tmp = tempfile::tempdir().unwrap();
    gpu_tools(tmp.path());
    let b = tmp.path().join("bundle");
    fs::create_dir_all(b.join("ptx")).unwrap();
    fs::create_dir_all(b.join("src")).unwrap();
    fs::write(b.join(".gpu-verify-bundle"), "").unwrap();
    script(&b, "warpspec-host", FAKE_HOST);
    fs::write(b.join("ptx/verify_shard_0.ptx"), ".entry s_a_seed\n").unwrap();
    fs::write(
        b.join("ptx/verify_shard_1.ptx"),
        ".entry s_b_seed\n.entry s_c_seed\n",
    )
    .unwrap();
    fs::write(
        b.join("expected.tsv"),
        "model\tcfg\texpected\tshard\n\
         s_a\tspecifications/a/A.cfg\tsuccess 10/20/3\t0\n\
         s_b\tspecs/regress/B.cfg\tevaluation error\t1\n\
         s_c\tspecifications/c/C.cfg\tsafety failure: Inv\t1\n\
         s_d\tspecifications/d/D.cfg\tsuccess 10/20/3\t0\n",
    )
    .unwrap();
    let o = xtask(
        &["verify", "gpu-run", "--bundle", b.to_str().unwrap()],
        Some(tmp.path()),
    );
    let verify = fs::read_to_string(b.join("results/verify.tsv")).unwrap();
    assert_eq!(
        verify,
        "model\tcfg\texpected\tgot\tverdict\tseconds\n\
         s_a\tspecifications/a/A.cfg\tsuccess 10/20/3\tsuccess 10/20/3\tPASS\t0.250\n\
         s_b\tspecs/regress/B.cfg\tevaluation error\tencoding overflow\tPASS\t\n\
         s_c\tspecifications/c/C.cfg\tsafety failure: Inv\tinvariant violated: Inv\tPASS\t\n\
         s_d\tspecifications/d/D.cfg\tsuccess 10/20/3\tcrash: Error: no kernel s_d_seed in "
            .to_string()
            + b.join("ptx/verify_shard_0.ptx").to_str().unwrap()
            + "\tFAIL\t\n"
    );
    let out = text(&o.stdout);
    assert!(
        out.contains("3/4 corpus models and fixtures agree with TLC on the GPU\n"),
        "{out}"
    );
    // the regression gates ran in the bundle's source tree
    assert!(
        b.join("src/results/gpu/verify/gen-lm_c6-mask.json")
            .is_file()
    );
    assert_eq!(o.status.code(), Some(1));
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
