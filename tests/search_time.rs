//! What the times of a check's report measure: `stats.seconds`, `simulation.seconds`,
//! `timings.search_s` and the rates are the search's alone, by one clock, whether the model was
//! compiled for this check, came from the cache or was never compiled. Compiling has its own
//! fields

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use serde_json::Value;

use harness::{json, repo, warpspec};

/// A spec the JIT compiles and searches in far less time than it compiles
const SPEC: &str = "specs/regress/InternShapes.tla";

/// The report of `warpspec check SPEC ARGS --json` with the cache directory `cache`
fn report(spec: &str, cache: &Path, args: &[&str]) -> Value {
    let out = warpspec(&[&["check", spec, "--json"], args].concat())
        .current_dir(repo())
        .env("WARPSPEC_NO_GPU", "1")
        .arg("--cache-dir")
        .arg(cache)
        .output()
        .expect("run warpspec");
    json(&out)
}

fn seconds(v: &Value) -> f64 {
    v.as_f64()
        .unwrap_or_else(|| panic!("a number of seconds: {v}"))
}

/// Checks the times of `v`, whose search counted what `counted` holds, and gives the search's.
/// The engine ran the search within `run_s`, which starts once the model is compiled
fn searched(v: &Value, counted: &Value, rates: &[(&str, &str)]) -> f64 {
    let t = &v["timings"];
    let took = seconds(&counted["seconds"]);
    assert!(took > 0.0, "{v}");
    assert_eq!(seconds(&t["search_s"]), took, "{v}");
    assert!(took <= seconds(&t["run_s"]), "{v}");
    let parts = seconds(&t["generate_s"]) + seconds(&t["build_s"]) + took;
    assert!(parts <= seconds(&t["total_s"]), "{v}");
    for (rate, count) in rates {
        let n = counted[count].as_u64().expect("a count") as f64;
        assert_eq!(seconds(&counted[rate]), n / took, "{rate}: {v}");
    }
    took
}

const BFS_RATES: &[(&str, &str)] = &[
    ("distinct_per_s", "distinct"),
    ("generated_per_s", "generated"),
];
const WALK_RATES: &[(&str, &str)] = &[("states_per_s", "states_generated")];

fn compiled(v: &Value) -> bool {
    let t = &v["timings"];
    let (generate, build) = (seconds(&t["generate_s"]), seconds(&t["build_s"]));
    assert_eq!(generate > 0.0, build > 0.0, "{v}");
    generate > 0.0
}

/// A breadth-first search and random walks, compiled for the check and then read from the cache
#[test]
fn a_compiled_search_leaves_compiling_out_of_its_time() {
    let walks = ["--simulate", "--num-traces", "50", "--depth", "20"];
    for (args, field, rates) in [
        (&[][..], "stats", BFS_RATES),
        (&walks[..], "simulation", WALK_RATES),
    ] {
        let cache = tempfile::tempdir().expect("temp dir");
        for warm in [false, true] {
            let v = report(
                SPEC,
                cache.path(),
                &[&["--cpu-backend", "jit"], args].concat(),
            );
            assert_eq!(v["result"], "ok", "{v}");
            assert_eq!(v["cpu_backend"], "jit", "{v}");
            assert_eq!(v["cache"]["hit"], warm, "{v}");
            assert_eq!(compiled(&v), !warm, "{v}");
            searched(&v, &v[field], rates);
        }
    }
}

/// The JIT compiles its walk of a first or a failing state only once the search calls for it. The
/// search waits for that code, and its time goes to `build_s` all the same
#[test]
fn code_compiled_during_the_search_is_no_part_of_its_time() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (spec, result) in [("BagVarRecord", "ok"), ("AliasLevel", "violation")] {
        // the search takes a few hundredths of the build, and waited for about half of it. A
        // busy machine can stop any one search for longer than it runs
        let shares = [0, 1, 2].map(|round| {
            let cache = dir.path().join(format!("{spec}{round}"));
            let spec = format!("specs/regress/{spec}.tla");
            let v = report(&spec, &cache, &["--cpu-backend", "jit"]);
            assert_eq!(v["result"], result, "{v}");
            assert_eq!(v["cpu_backend"], "jit", "{v}");
            assert!(compiled(&v), "{v}");
            let t = &v["timings"];
            assert!(seconds(&t["search_s"]) > 0.0, "{v}");
            seconds(&t["search_s"]) / seconds(&t["build_s"])
        });
        assert!(
            shares.iter().any(|&share| share < 0.2),
            "{spec}: {shares:?}"
        );
    }
}

/// The interpreter compiles nothing, and its search starts after the ASSUMEs, which here take
/// most of the check
#[test]
fn an_interpreted_search_leaves_startup_out_of_its_time() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = dir.path().join("SlowStart.tla");
    std::fs::write(
        &spec,
        "---- MODULE SlowStart ----\nEXTENDS Naturals\nVARIABLE x\n\
         ASSUME \\A a, b \\in 1..400 : a + b = b + a\n\
         Init == x = 0\nNext == x' = 1 - x\n====\n",
    )
    .expect("write the spec");
    std::fs::write(dir.path().join("SlowStart.cfg"), "INIT Init\nNEXT Next\n")
        .expect("write the cfg");
    let spec = spec.to_str().expect("utf-8 path");
    let walks = ["--simulate", "--num-traces", "2", "--depth", "3"];
    for (args, field, rates) in [
        (&[][..], "stats", BFS_RATES),
        (&walks[..], "simulation", WALK_RATES),
    ] {
        let v = report(
            spec,
            &dir.path().join("cache"),
            &[&["--cpu-backend", "interp"], args].concat(),
        );
        assert_eq!(v["result"], "ok", "{v}");
        assert_eq!(v["cpu_backend"], "interp", "{v}");
        assert!(!compiled(&v), "{v}");
        let took = searched(&v, &v[field], rates);
        assert!(took < seconds(&v["timings"]["total_s"]) / 2.0, "{v}");
    }
}

/// Where the interpreter answers after a compiled search gave up, the time is the
/// interpreter's own, without the model it compiled first
#[test]
fn a_search_after_a_fallback_has_its_own_time() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = dir.path().join("Widens.tla");
    std::fs::write(
        &spec,
        "---- MODULE Widens ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 1\n\
         Next == x' = IF x = 1 THEN x + 2147483647 ELSE 1\n====\n",
    )
    .expect("write the spec");
    std::fs::write(dir.path().join("Widens.cfg"), "INIT Init\nNEXT Next\n").expect("write the cfg");
    let spec = spec.to_str().expect("utf-8 path");
    let v = report(spec, &dir.path().join("cache"), &[]);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(v["tier0"]["fallback_kind"], "encoding", "{v}");
    searched(&v, &v["stats"], BFS_RATES);
}

/// The compiled search's time stands beside the counterexample replayed from it
#[test]
fn a_violation_keeps_the_time_of_the_search_that_found_it() {
    let cache = tempfile::tempdir().expect("temp dir");
    for warm in [false, true] {
        let v = report(
            "tests/specs/ContinueGrid.tla",
            cache.path(),
            &["--cpu-backend", "jit"],
        );
        assert_eq!(v["result"], "violation", "{v}");
        assert_eq!(compiled(&v), !warm, "{v}");
        let (search, run) = (&v["timings"]["search_s"], &v["timings"]["run_s"]);
        assert!(seconds(search) > 0.0, "{v}");
        assert!(seconds(search) <= seconds(run), "{v}");
    }
}

/// A check that stopped has no totals, so no search time either, but what it compiled counts
#[test]
fn a_stopped_check_reports_its_compile_time_alone() {
    let cache = tempfile::tempdir().expect("temp dir");
    for (engine, compiles) in [("jit", true), ("interp", false)] {
        let v = report(
            SPEC,
            cache.path(),
            &["--cpu-backend", engine, "--slots", "64"],
        );
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["stats"], Value::Null, "{v}");
        assert_eq!(seconds(&v["timings"]["search_s"]), 0.0, "{v}");
        assert_eq!(compiled(&v), compiles, "{v}");
    }
}

/// A checkpoint and its recovery count with the search's clock
#[test]
fn a_recovered_search_adds_the_time_its_checkpoint_saved() {
    let dir = tempfile::tempdir().expect("temp dir");
    let saved = dir.path().join("saved");
    let saved = saved.to_str().expect("utf-8 path");
    let cache = dir.path().join("cache");
    let run = |option: &str| {
        let args = [
            "--cpu-backend",
            "jit",
            option,
            saved,
            "--checkpoint-interval",
            "0",
        ];
        let v = report(SPEC, &cache, &args);
        assert_eq!(v["result"], "ok", "{v}");
        let took = searched(&v, &v["stats"], BFS_RATES);
        (took, seconds(&v["checkpoint"]["seconds_total"]))
    };
    let (first, total) = run("--checkpoint");
    assert_eq!(total, first);
    let (second, total) = run("--recover");
    // the checkpoint holds whole milliseconds, and its last save came before the search ended
    assert!(total >= second, "{total} {second}");
    assert!(total <= first + second + 0.001, "{total} {first} {second}");
}
