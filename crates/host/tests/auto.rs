//! The CPU search's own table (`gen-cpu-bfs` without `--slots` or `--compact`): it grows only as
//! far as the states need, and past a tiny `--auto-ram` goes on in files. Counts, verdicts and
//! traces must match TLC's and the fixed-table search's, and the spill directory must be empty
//! once the run ends

#[path = "support/runner.rs"]
mod runner;

use std::path::{Path, PathBuf};

use runner::warpspec_host;
use serde_json::Value;

/// A run's exit status, its JSON summary (null when it printed none) and its stdout and stderr
struct Run {
    ok: bool,
    json: Value,
    stdout: String,
    stderr: String,
}

fn host(args: &[&str]) -> Run {
    let out = warpspec_host().args(args).output().expect("run warpspec-host");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let json = stdout.lines().last().and_then(|l| serde_json::from_str(l).ok()).unwrap_or(Value::Null);
    Run { ok: out.status.success(), json, stdout, stderr: String::from_utf8_lossy(&out.stderr).into_owned() }
}

fn on(threads: &str, model: &str, extra: &[&str]) -> Run {
    host(&[&["gen-cpu-bfs", "--model", model, "--threads", threads, "--skip-liveness"][..], extra].concat())
}

fn gen_cpu(model: &str, extra: &[&str]) -> Run {
    on("4", model, extra)
}

/// How many files and directories are in `dir`, a run's spill directory
fn left(dir: &Path) -> usize {
    std::fs::read_dir(dir).unwrap().count()
}

fn spill_dir(name: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("auto-spill").join(name);
    // a run that failed before may have left its directory
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn counts(v: &Value) -> (u64, u64, u64) {
    (v["distinct"].as_u64().unwrap(), v["generated_all"].as_u64().unwrap(), v["depth"].as_u64().unwrap())
}

/// TLC v1.8.0: results/tlc/ewd998big-n2-w8.log, lm-c6-w24.log and kvs-safety-small-w8.log
const EWD: (u64, u64, u64) = (16_354, 83_308, 35);
const LM: (u64, u64, u64) = (724_274, 2_729_079, 61);
const KVS: (u64, u64, u64) = (3_409_605, 56_349_379, 23);

#[test]
fn a_small_model_takes_little_memory() {
    for (extra, kind) in [(&[][..], "bitmap"), (&["--no-dense-bitmap"], "narrow")] {
        let r = gen_cpu("ewd998big_n2", extra);
        assert!(r.ok, "{}", r.stderr);
        assert_eq!(counts(&r.json), EWD);
        let x = &r.json["extra"];
        assert_eq!(x["index"]["kind"], kind, "{x}");
        // peak RSS comes from /proc, so other systems report none
        if cfg!(target_os = "linux") {
            let rss = x["peak_rss"].as_u64().expect("peak_rss on Linux");
            assert!(rss < 64 << 20, "peak RSS {rss}");
        }
    }
}

#[test]
fn past_the_budget_the_search_spills_and_keeps_tlc_counts() {
    for (model, ram, want) in [("ewd998big_n2", "64K", EWD), ("lm_c6", "2M", LM), ("lm_c6", "4M", LM), ("kvs_small", "8M", KVS)] {
        for threads in ["1", "4"] {
            let dir = spill_dir(&format!("{model}-{ram}-{threads}"));
            let r = on(threads, model, &["--no-dense-bitmap", "--auto-ram", ram, "--auto-spill-dir", dir.to_str().unwrap()]);
            assert!(r.ok, "{model} {ram}: {}", r.stderr);
            assert_eq!(counts(&r.json), want, "{model} {ram}");
            let index = &r.json["extra"]["index"];
            assert_eq!(index["kind"], "spill", "{model} {ram}: {index}");
            assert!(index["flushes"].as_u64().unwrap() > 0, "{model} {ram}: {index}");
            assert!(index["file_runs"].as_u64().unwrap() > 0, "{model} {ram}: {index}");
            // the run's directory goes when it ends
            assert_eq!(left(&dir), 0, "{model} {ram}: files left in {}", dir.display());
        }
    }
}

#[test]
fn symmetry_keeps_its_counts_past_the_budget() {
    for (model, ram) in [("voting", "512"), ("german_cmp", "4K"), ("german_control", "4K"), ("kvs_medium", "2M")] {
        let one = on("1", model, &[]);
        assert!(one.ok, "{model} 1-thread: {}", one.stderr);
        let want = counts(&one.json);
        let grown = gen_cpu(model, &[]);
        assert!(grown.ok, "{model} grown: {}", grown.stderr);
        assert_eq!(counts(&grown.json), want, "{model} grown");

        let dir = spill_dir(&format!("sym-{model}"));
        let spilled = gen_cpu(model, &["--auto-ram", ram, "--auto-spill-dir", dir.to_str().unwrap()]);
        assert!(spilled.ok, "{model} spilled: {}", spilled.stderr);
        assert_eq!(counts(&spilled.json), want, "{model} spilled");
        assert_eq!(spilled.json["extra"]["index"]["kind"], "spill", "{model}: {}", spilled.json);
        assert_eq!(left(&dir), 0);
    }
}

#[test]
fn violations_past_the_spill_point_match_the_fixed_table() {
    // budgets from none at all (the search spills before Init) up to a few tables, so the
    // spill comes before, at or after the failing level
    for model in ["trace_diehard", "trace_deadlock", "trace_twoinv", "trace_hanoi"] {
        let fixed = gen_cpu(model, &["--slots", "1048576"]);
        assert!(!fixed.ok, "{model} should stop");
        let line = |s: &str| s.lines().find(|l| l.contains("checker error:")).map(str::to_string);
        assert!(line(&fixed.stderr).is_some(), "{model}: {}", fixed.stderr);
        assert!(fixed.json["trace"].as_array().is_some_and(|t| !t.is_empty()), "{model}: {}", fixed.stdout);
        assert!(fixed.json["stopped_bfs"]["distinct"].as_u64().is_some_and(|n| n > 0), "{model}: {}", fixed.stdout);
        for ram in ["0", "256", "1K", "4K"] {
            let dir = spill_dir(&format!("{model}-{ram}"));
            let r = gen_cpu(model, &["--auto-ram", ram, "--auto-spill-dir", dir.to_str().unwrap()]);
            assert!(!r.ok, "{model} {ram} should stop");
            assert_eq!(line(&r.stderr), line(&fixed.stderr), "{model} {ram}");
            // the counterexample's JSON is all stdout holds, and it is the fixed table's
            assert_eq!(r.stdout, fixed.stdout, "{model} {ram}");
            assert_eq!(left(&dir), 0, "{model} {ram}: files left in {}", dir.display());
        }
    }
}

#[test]
fn an_explicit_table_still_stops_when_full() {
    let r = gen_cpu("lm_c6", &["--slots", "65536", "--no-trace"]);
    assert!(!r.ok);
    assert!(r.stderr.contains("checker error: table full"), "{}", r.stderr);
}

#[test]
fn auto_flags_need_a_table_of_no_fixed_size() {
    for extra in [["--slots", "1024", "--auto-ram", "1M"], ["--compact", "1024", "--auto-spill-dir", "spill"]] {
        let r = gen_cpu("lm_c6", &extra);
        assert!(!r.ok, "{extra:?}");
        assert!(r.stderr.contains("cannot be used with"), "{extra:?}: {}", r.stderr);
    }
}

#[test]
fn zero_threads_run_one_worker() {
    let r = on("0", "ewd998big_n2", &[]);
    assert!(r.ok, "{}", r.stderr);
    assert_eq!(counts(&r.json), EWD);
    assert_eq!(r.json["extra"]["threads"], 1, "{}", r.stdout);
}
