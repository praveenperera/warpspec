//! The spill tier on the CPU, forced through every path: a compact set of 16 buckets (about
//! 100 states) flushes into runs many times a level, a level table of 64 or 256 slots splits
//! levels into chunks of 8 or 32 states and overflows where states have many successors, and
//! `--spill-ram 0` puts every run and frontier chunk in a file. Counts and verdicts must match
//! TLC's

use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

/// Whether the run passed, its stdout and its stderr. The host exits 0 on a pass and 1 on a
/// checker error; any other code, such as a sanitizer's report after the checker's verdict,
/// fails the test here
fn host(args: &[&str]) -> (bool, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec-host")).args(args).output().expect("run warpspec-host");
    let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned());
    match out.status.code() {
        Some(0) => (true, stdout, stderr),
        Some(1) => (false, stdout, stderr),
        other => panic!("warpspec-host {args:?} exited {other:?}:\n{stderr}"),
    }
}

/// An empty spill directory for `name`: a killed earlier run leaves its own empty directory
/// inside, which would otherwise fail this run's check that nothing is left behind
fn spill_dir(name: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("spill").join(name);
    if let Err(e) = std::fs::remove_dir_all(&d)
        && e.kind() != std::io::ErrorKind::NotFound
    {
        panic!("clearing {}: {e}", d.display());
    }
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// `gen-cpu-bfs` of `model` with every spill path forced, as JSON
fn forced(model: &str, slots: &str, ram: &str, dir: &Path) -> (bool, Value, String) {
    let dir = dir.to_str().unwrap();
    let (ok, stdout, stderr) = host(&["gen-cpu-bfs", "--model", model, "--threads", "4", "--skip-liveness", "--no-trace", "--compact", "16", "--slots", slots, "--spill", dir, "--spill-ram", ram]);
    let json = stdout.lines().last().and_then(|l| serde_json::from_str(l).ok()).unwrap_or(Value::Null);
    (ok, json, stderr)
}

fn counts(v: &Value) -> (u64, u64, u64) {
    (v["distinct"].as_u64().unwrap(), v["generated_all"].as_u64().unwrap(), v["depth"].as_u64().unwrap())
}

#[test]
fn forced_spills_keep_tlc_counts() {
    // TLC v1.8.0: results/tlc/ewd998big-n2-w8.log, lm-c6-w24.log and kvs-safety-small-w8.log;
    // KeyValueStore's states have about 16 successors, so its spans overflow 256 slots
    let cases = [("ewd998big_n2", "64", &["0", "64K", "1G"][..], (16_354, 83_308, 35)), ("lm_c6", "64", &["0", "1G"][..], (724_274, 2_729_079, 61)), ("kvs_small", "256", &["0"][..], (3_409_605, 56_349_379, 23))];
    for (model, slots, rams, want) in cases {
        for &ram in rams {
            let dir = spill_dir(&format!("{model}-{ram}"));
            let (ok, v, stderr) = forced(model, slots, ram, &dir);
            assert!(ok, "{model} --spill-ram {ram}: {stderr}");
            assert_eq!(counts(&v), want, "{model} --spill-ram {ram}");
            let s = &v["extra"]["spill"];
            assert!(s["flushes"].as_u64().unwrap() > 10, "{model}: {s}");
            assert!(s["found_in_runs"].as_u64().unwrap() > 0, "{model}: {s}");
            if model == "kvs_small" {
                assert!(s["reruns"].as_u64().unwrap() > 0, "{model}: {s}");
            }
            if ram == "0" {
                assert!(s["file_runs"].as_u64().unwrap() > 0 && s["file_chunks"].as_u64().unwrap() > 0, "{model}: {s}");
                // only the file runs' fence indexes stay in memory
                assert_eq!(s["run_keys_ram"].as_u64(), Some(0), "{model}: {s}");
                assert!(s["peak_ram"].as_u64().unwrap() * 64 <= s["bytes_written"].as_u64().unwrap(), "{model}: {s}");
            }
            if ram == "1G" {
                assert_eq!(s["file_runs"].as_u64(), Some(0), "{model}: {s}");
            }

            // the run's directory goes when it ends
            assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "{model}: files left in {}", dir.display());
        }
    }
}

#[test]
fn forced_spills_stop_where_the_plain_search_stops() {
    // the failure each fixture's TLC log reports
    // trace_pruned fails on a successor CONSTRAINT prunes and trace_pruned_init on an initial
    // state it prunes, which TLC checks. spill_all_pruned prunes every initial state, so no
    // chunk is ever expanded, and spill_full_pruned's initial state overflows 32 slots after
    // its pruned successor x = 64 has failed Inv
    let cases = [
        ("trace_diehard", "64", "invariant violated: NotSolved"),
        ("trace_deadlock", "64", "deadlock"),
        ("trace_twoinv", "64", "invariant violated: "),
        ("trace_pruned", "64", "invariant violated: Inv"),
        ("trace_pruned_init", "64", "invariant violated: Low"),
        ("spill_all_pruned", "64", "invariant violated: Inv"),
        ("spill_full_pruned", "32", "invariant violated: Inv"),
    ];
    for (model, slots, want) in cases {
        let (ok_plain, _, plain) = host(&["gen-cpu-bfs", "--model", model, "--threads", "4", "--skip-liveness", "--no-trace"]);
        let (ok, _, stderr) = forced(model, slots, "0", &spill_dir(model));
        assert!(!ok && !ok_plain, "{model} should stop");
        // a full table rides along with the verdict but never decides it, and only the spill's
        // small level table fills
        let line = |s: &str| s.lines().find(|l| l.contains("checker error:")).map(|l| l.replace(", table full", ""));
        assert_eq!(line(&stderr), line(&plain), "{model}");
        assert!(line(&stderr).is_some_and(|l| l.contains(want)), "{model}: {stderr}");
    }
}

#[test]
fn spill_needs_the_compact_set_or_a_liveness_pass() {
    // a model without liveness, and one whose pass is skipped, have no state graph to spill
    for args in [&["--model", "ewd998big_n2"][..], &["--model", "live_counter", "--skip-liveness"]] {
        let (ok, _, stderr) = host(&[&["gen-cpu-bfs", "--spill", "/nonexistent"][..], args].concat());
        assert!(!ok);
        assert!(stderr.contains("this run has no liveness pass; --spill keeps the hot tier of the safety search's visited set in the compact set, so it needs --compact"), "{args:?}: {stderr}");
    }
    let (ok, _, stderr) = host(&["gen-cpu-bfs", "--model", "live_counter", "--liveness-engine", "coloring", "--spill", "/nonexistent"]);
    assert!(!ok);
    assert!(stderr.contains("the coloring liveness pass keeps its graph in memory"), "{stderr}");
}

/// `gen-cpu-bfs` of a liveness model with its trace: whether it passed, its JSON line without
/// the timings and the spill's own fields, the liveness block's spill fields, and its stderr
fn live(model: &str, spill: Option<&Path>) -> (bool, Value, Value, String) {
    let mut args = vec!["gen-cpu-bfs", "--model", model, "--threads", "4"];
    let dir = spill.map(|d| d.to_str().unwrap().to_owned());
    if let Some(d) = &dir {
        args.extend(["--spill", d, "--spill-ram", "0"]);
    }
    let (ok, stdout, stderr) = host(&args);
    let mut v: Value = serde_json::from_str(stdout.lines().last().unwrap()).unwrap();
    let o = v.as_object_mut().unwrap();
    for k in ["seconds", "distinct_per_s", "generated_per_s"] {
        o.remove(k);
    }
    let l = o["extra"]["liveness"].as_object_mut().unwrap();
    for k in ["check_s", "search_s"] {
        l.remove(k);
    }
    let mut own = serde_json::Map::new();
    for k in ["spilled", "spill_bytes", "ram_budget", "array_bytes", "check_workers"] {
        if let Some(x) = l.remove(k) {
            own.insert(k.to_owned(), x);
        }
    }
    (ok, v, Value::Object(own), stderr)
}

#[test]
fn forced_liveness_spills_match_the_pass_in_memory() {
    // passing properties under weak and strong fairness, lassos on a cycle and on stuttering,
    // and properties that fail on a step or an initial state; the counterexamples are on stderr
    let cases = [
        ("live_counter", "ok"),
        ("live_term", "ok"),
        ("live_strong", "ok"),
        ("live_ewd998_atd", "ok"),
        ("live_review_enabled", "ok"),
        ("live_strong_only", "liveness_violated"),
        ("live_weak", "liveness_violated"),
        ("live_unfair", "liveness_violated"),
        ("live_loop", "liveness_violated"),
        ("live_idle", "liveness_violated"),
        ("live_eachdone", "liveness_violated"),
        ("live_stayslow", "liveness_violated"),
        ("live_anglestutter", "liveness_violated"),
        ("live_review_mixed", "property_violated"),
        ("live_counter_action", "property_violated"),
        ("live_counter_init", "property_violated"),
        ("live_action_order", "property_violated"),
    ];
    for (model, status) in cases {
        let dir = spill_dir(&format!("live-{model}"));
        let (ok_mem, mem, own_mem, err_mem) = live(model, None);
        let (ok, v, own, err) = live(model, Some(&dir));
        assert_eq!(v["status"], status, "{model}: {v}");
        assert_eq!((ok, &v), (ok_mem, &mem), "{model}");
        assert_eq!(err, err_mem, "{model}");
        if status == "liveness_violated" {
            assert!(err.contains("Back to state") || err.contains("Stuttering"), "{model}: {err}");
        }
        assert_eq!(own_mem["spilled"], false, "{model}");
        assert_eq!(own["spilled"], true, "{model}");
        assert_eq!(own["ram_budget"], 0, "{model}");
        assert!(own["spill_bytes"].as_u64().unwrap() > 0, "{model}: {own}");
        // the run's directory goes when it ends
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "{model}: files left in {}", dir.display());
    }
}

#[test]
fn a_bad_liveness_budget_stops_only_the_runs_that_use_it() {
    let run = |extra: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_warpspec-host"))
            .args([&["gen-cpu-bfs", "--model", "live_counter", "--no-trace"][..], extra].concat())
            .env("WARPSPEC_LIVE_SPILL_RAM", "lots")
            .output()
            .expect("run warpspec-host")
    };
    let used = run(&[]);
    assert_eq!(used.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&used.stderr);
    assert!(stderr.contains("WARPSPEC_LIVE_SPILL_RAM: expected a byte count such as 512M or 64G, not \"lots\""), "{stderr}");
    // the safety search, with or without --coverage's labeled search, and the coloring pass,
    // its tables sized for the four states, record no graph to spill
    for extra in [
        &["--skip-liveness"][..],
        &["--skip-liveness", "--coverage"],
        &["--liveness-engine", "coloring", "--slots", "65536", "--live-states", "16", "--live-edges", "64"],
    ] {
        let o = run(extra);
        assert!(o.status.success(), "{extra:?}: {}", String::from_utf8_lossy(&o.stderr));
        let v: Value = serde_json::from_str(String::from_utf8_lossy(&o.stdout).lines().last().unwrap()).unwrap();
        assert_eq!(v["distinct"], 4, "{extra:?}: {v}");
    }
}
