//! The CPU liveness pass with its state graph and product in files: `--spill DIR --spill-ram 0`
//! without `--compact` sends every array the pass can spill to disk, and
//! `WARPSPEC_LIVE_SPILL_RAM=0` does the same where the pass spills on its own under the cache.
//! The verdicts, counts and counterexamples must be the in-memory pass's, and the files go when
//! the run ends

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

use harness::{counts, json, repo, run, stdout, target};

/// An empty directory for `name` under the test target
fn fresh_dir(name: &str) -> PathBuf {
    let d = target().join("live-spill-test").join(name);
    if let Err(e) = std::fs::remove_dir_all(&d)
        && e.kind() != std::io::ErrorKind::NotFound
    {
        panic!("clearing {}: {e}", d.display());
    }
    std::fs::create_dir_all(&d).expect("create the test directory");
    d
}

/// What is left in `dir`, which is empty or missing once every run's spill went with it
fn left_in(dir: &Path) -> Vec<String> {
    std::fs::read_dir(dir).map_or_else(
        |_| Vec::new(),
        |d| {
            d.flatten()
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .collect()
        },
    )
}

/// The report without what differs from run to run or between the spilled and the in-memory
/// pass: timings, rates, the cache's state and the spill's own fields, which it returns
fn comparable(mut v: Value) -> (Value, Value) {
    let o = v.as_object_mut().expect("a JSON object");
    for k in ["timings", "cache", "runner_log"] {
        o.remove(k);
    }
    // a run that stopped before the search has no stats and no runner report
    for part in ["stats", "runner"] {
        if let Some(p) = o.get_mut(part).and_then(Value::as_object_mut) {
            for k in ["seconds", "distinct_per_s", "generated_per_s"] {
                p.remove(k);
            }
        }
    }
    let mut own = serde_json::Map::new();
    if let Some(l) = o
        .get_mut("runner")
        .and_then(|r| r.get_mut("extra"))
        .and_then(|e| e.get_mut("liveness"))
        .and_then(Value::as_object_mut)
    {
        for k in ["search_s", "check_s"] {
            l.remove(k);
        }
        for k in [
            "spilled",
            "spill_bytes",
            "ram_budget",
            "array_bytes",
            "check_workers",
        ] {
            if let Some(x) = l.remove(k) {
                own.insert(k.to_owned(), x);
            }
        }
    }
    (v, Value::Object(own))
}

/// `warpspec check --cpu --json` of `spec` with `cfg` and `extra`
fn check(spec: &str, cfg: &str, extra: &[&str]) -> Output {
    run(&[&["check", spec, cfg, "--cpu", "--json"][..], extra].concat())
}

/// Every liveness cfg in `specs/regress`, each with the module it checks: the longest module
/// name its own name starts with, but for the weak-fairness half of LiveStrong
fn regress_live() -> Vec<(String, String)> {
    let dir = repo().join("specs/regress");
    let names: Vec<String> = std::fs::read_dir(&dir)
        .expect("specs/regress")
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    let mut out: Vec<(String, String)> = names
        .iter()
        .filter_map(|n| n.strip_suffix(".cfg"))
        .filter(|c| c.starts_with("Live"))
        .map(|c| {
            let module = if c == "LiveWeak" { "LiveStrong" } else { c };
            let module = names
                .iter()
                .filter_map(|n| n.strip_suffix(".tla"))
                .filter(|m| module.starts_with(m))
                .max_by_key(|m| m.len())
                .unwrap_or_else(|| panic!("no module for {c}.cfg"));
            (
                format!("specs/regress/{module}.tla"),
                format!("specs/regress/{c}.cfg"),
            )
        })
        .collect();
    out.sort();
    out
}

#[test]
fn forced_spills_match_the_pass_in_memory() {
    let mut cases = regress_live();
    assert!(cases.len() >= 25, "{cases:?}");
    // full-state liveness under SYMMETRY, with weak and strong fairness, a property over a
    // tableau, and a lasso whose states an ALIAS renders
    for (spec, cfg) in [
        (
            "specs/regress/SymMutex.tla",
            "specs/regress/SymMutexWFFreed.cfg",
        ),
        (
            "specs/regress/SymMutex.tla",
            "specs/regress/SymMutexWFStarve.cfg",
        ),
        (
            "specs/regress/SymMutex.tla",
            "specs/regress/SymMutexSFStarve.cfg",
        ),
        (
            "specs/regress/SymTableau.tla",
            "specs/regress/SymTableau.cfg",
        ),
        ("tests/specs/AliasLasso.tla", "tests/specs/AliasLasso.cfg"),
    ] {
        cases.push((spec.to_owned(), cfg.to_owned()));
    }
    let dir = fresh_dir("forced");
    let d = dir.to_str().expect("utf-8 path");
    let mut verdicts = Vec::new();
    for (spec, cfg) in &cases {
        let mem = check(spec, cfg, &[]);
        let spilled = check(spec, cfg, &["--spill", d, "--spill-ram", "0"]);
        assert_eq!(spilled.status.code(), mem.status.code(), "{cfg}");
        let (mut a, own_a) = comparable(json(&mem));
        let (mut b, own_b) = comparable(json(&spilled));
        // a model whose PROPERTIES are only initial-state and [][A]_v conjuncts checks them on
        // the plain search in memory (`mode: "cpu"`), and on the spilling liveness pass when
        // `--spill` asks for it (`mode: "cpu-liveness"`), with the same verdict and counts
        let steps_plain = a["runner"]["mode"] == "cpu" && b["runner"]["mode"] == "cpu-liveness";
        if steps_plain {
            for v in [&mut a, &mut b] {
                if let Some(r) = v.get_mut("runner").and_then(Value::as_object_mut) {
                    r.remove("mode");
                    r.remove("extra");
                    r.remove("status");
                }
            }
        }
        assert_eq!(b, a, "{cfg}");
        // a run whose pass ran spilled it; an error before the pass leaves no graph
        if own_a.get("spilled").is_some() {
            assert_eq!(own_a["spilled"], false, "{cfg}");
            assert_eq!(own_b["spilled"], true, "{cfg}: {own_b}");
            assert_eq!(own_b["ram_budget"], 0, "{cfg}");
            assert!(
                own_b["spill_bytes"].as_u64().is_some_and(|n| n > 0),
                "{cfg}: {own_b}"
            );
        } else if steps_plain {
            assert_eq!(own_b["spilled"], true, "{cfg}: {own_b}");
            assert_eq!(own_b["ram_budget"], 0, "{cfg}");
            assert!(
                own_b["spill_bytes"].as_u64().is_some_and(|n| n > 0),
                "{cfg}: {own_b}"
            );
        }
        if b["violation"]["kind"] == "temporal" {
            let l = &b["lasso_trace"];
            assert!(
                l["cycle"].as_array().is_some_and(|c| !c.is_empty()) && !l["back_to"].is_null(),
                "{cfg}: {b}"
            );
        }
        verdicts.push((
            cfg.clone(),
            b["result"].clone(),
            b["violation"]["kind"].clone(),
        ));
        assert_eq!(
            left_in(&dir),
            Vec::<String>::new(),
            "{cfg}: files left behind"
        );
    }
    // the sweep covers passing properties and temporal ones that fail on a cycle
    assert!(verdicts.iter().any(|v| v.1 == "ok"), "{verdicts:?}");
    assert!(verdicts.iter().any(|v| v.2 == "temporal"), "{verdicts:?}");
    let alias = &verdicts.last().expect("the alias case").0;
    assert!(alias.ends_with("AliasLasso.cfg"));
}

/// A search in TLC's order checks a successor's invariants only when it is new, which a
/// state the spilled map moved to a run is not: the cycle back to x = 0 would fail
/// `TLCGet("level") = 1` there, where TLC finds every invariant holds
#[test]
fn an_ordered_search_knows_states_in_spilled_runs() {
    let dir = fresh_dir("ordered");
    let d = dir.to_str().expect("utf-8 path");
    let (spec, cfg) = (
        "specs/regress/LiveRuntimeReturn.tla",
        "specs/regress/LiveRuntimeReturn.cfg",
    );
    for backend in ["jit", "rustc"] {
        let out = check(
            spec,
            cfg,
            &["--cpu-backend", backend, "--spill", d, "--spill-ram", "0"],
        );
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (101, 102, 101), "{backend}: {v}");
        assert_eq!(
            v["runner"]["extra"]["liveness"]["spilled"], true,
            "{backend}: {v}"
        );
    }
    assert_eq!(left_in(&dir), Vec::<String>::new());
}

#[test]
fn a_spilled_lasso_without_its_trace_and_in_tlcs_output() {
    let dir = fresh_dir("no-trace");
    let d = dir.to_str().expect("utf-8 path");
    let (spec, cfg) = ("specs/regress/LiveLoop.tla", "specs/regress/LiveLoop.cfg");
    let mem = check(spec, cfg, &["--no-trace"]);
    let spilled = check(spec, cfg, &["--no-trace", "--spill", d, "--spill-ram", "0"]);
    assert_eq!(spilled.status.code(), Some(13));
    let (a, _) = comparable(json(&mem));
    let (b, own) = comparable(json(&spilled));
    assert_eq!(b, a);
    assert_eq!(own["spilled"], true, "{own}");
    assert_eq!(b["violation"]["property"], "BackHome", "{b}");
    assert_eq!(b["violation"]["lasso"]["cycle"], 2, "{b}");
    assert!(b["lasso_trace"].is_null(), "{b}");
    assert_eq!(left_in(&dir), Vec::<String>::new());

    // `warpspec tlc` has no spill flags; the variable sends its pass to files under the cache
    let cache = fresh_dir("tlc-cache");
    let tlc = |ram: Option<&str>| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args([
            "tlc",
            "-config",
            "CounterLiveness.cfg",
            "tests/specs/tlc/Counter",
        ])
        .env("WARPSPEC_CACHE_DIR", &cache)
        .env("WARPSPEC_NO_GPU", "1")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .current_dir(repo());
        if let Some(r) = ram {
            cmd.env("WARPSPEC_LIVE_SPILL_RAM", r);
        }
        cmd.output().expect("run warpspec tlc")
    };
    // TLC's messages from the violation through the counts, which carry no timings
    let verdict = |o: &Output| -> Vec<String> {
        stdout(o)
            .lines()
            .skip_while(|l| !l.contains("Temporal property"))
            .take_while(|l| !l.contains("distinct states found"))
            .map(str::to_owned)
            .collect()
    };
    let (mem, spilled) = (tlc(None), tlc(Some("0")));
    assert_eq!(mem.status.code(), Some(13));
    assert_eq!(spilled.status.code(), Some(13));
    let v = verdict(&spilled);
    assert!(
        v.first()
            .is_some_and(|l| l.contains("Temporal property ReachesFive was violated")),
        "{}",
        stdout(&spilled)
    );
    assert!(v.iter().any(|l| l.contains("Stuttering")), "{v:?}");
    assert_eq!(v, verdict(&mem));
    assert_eq!(left_in(&cache.join("v1/spill")), Vec::<String>::new());

    // a value that is no byte count stops the run rather than pass for no budget
    let bad = tlc(Some("lots"));
    assert_ne!(bad.status.code(), Some(13));
    let all = format!("{}{}", stdout(&bad), String::from_utf8_lossy(&bad.stderr));
    assert!(all.contains("WARPSPEC_LIVE_SPILL_RAM"), "{all}");
}

#[derive(Debug, serde::Deserialize)]
struct ArrayBytes {
    requested: u64,
    allocated: u64,
}

fn assert_array_reuse(spec: &str, mixed: ArrayBytes) {
    let dir = tempfile::tempdir_in(target()).expect("temporary liveness configurations");
    let measure = |properties: &str, checks: u64| -> ArrayBytes {
        let cfg = dir.path().join(format!("{properties}.cfg"));
        std::fs::write(
            &cfg,
            include_str!("specs/ManyChecks.cfg").replace("Back Leads", properties),
        )
        .expect("write the property list");
        let out = check(spec, cfg.to_str().expect("utf-8 path"), &["--threads", "1"]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{properties}: {v}");
        assert_eq!(counts(&v), (64, 193, 10), "{properties}: {v}");
        let live = &v["runner"]["extra"]["liveness"];
        assert_eq!(live["checks"], checks, "{properties}: {live}");
        assert_eq!(live["check_workers"], 1, "{properties}: {live}");
        assert_eq!(live["spilled"], false, "{properties}: {live}");
        serde_json::from_value(live["array_bytes"].clone()).expect("array bytes")
    };

    // six equal-sized checks can use the first check's buffers throughout
    let back = measure("Back Back", 6);
    let leads = measure("Leads Leads", 6);
    for bytes in [&back, &leads] {
        assert!(
            bytes.allocated > 0 && bytes.allocated * 4 <= bytes.requested,
            "{bytes:?}"
        );
    }

    // Leads needs larger arrays than Back. The first transition can allocate, but
    // the groups share buffers and repeating the pair needs no more allocations
    assert_eq!(mixed.requested * 2, back.requested + leads.requested);
    assert!(
        mixed.allocated > 0 && mixed.allocated < back.allocated + leads.allocated,
        "{mixed:?}"
    );
    let twice = measure("Back Leads Back Leads", 12);
    assert_eq!(twice.requested, mixed.requested * 2);
    assert_eq!(twice.allocated, mixed.allocated);
    dir.close().expect("remove the liveness configurations");
}

#[test]
fn checks_reuse_their_arrays_and_run_in_parallel_with_the_same_verdict() {
    let spec = "tests/specs/ManyChecks.tla";
    let dir = fresh_dir("many");
    let d = dir.to_str().expect("utf-8 path");
    for (cfg, code) in [
        ("tests/specs/ManyChecks.cfg", 0),
        ("tests/specs/ManyChecksFail.cfg", 13),
    ] {
        let one = check(spec, cfg, &["--threads", "1"]);
        let four = check(spec, cfg, &["--threads", "4"]);
        let spilled = check(
            spec,
            cfg,
            &["--threads", "4", "--spill", d, "--spill-ram", "0"],
        );
        for o in [&one, &four, &spilled] {
            assert_eq!(o.status.code(), Some(code), "{cfg}: {}", stdout(o));
        }
        // the thread counts asked for differ, and nothing else may
        let report = |o: &Output| {
            let (mut v, own) = comparable(json(o));
            v.as_object_mut().expect("a JSON object").remove("threads");
            (v, own)
        };
        let (a, own_one) = report(&one);
        let (b, own_four) = report(&four);
        let (c, own_spilled) = report(&spilled);
        // the checks run concurrently but report as one after another would
        assert_eq!(b, a, "{cfg}");
        assert_eq!(c, a, "{cfg}");
        let checks = a["runner"]["extra"]["liveness"]["checks"]
            .as_u64()
            .expect("checks");
        assert_eq!(counts(&a), (64, 193, 10), "{cfg}: {a}");
        assert_eq!(checks, if code == 13 { 9 } else { 6 }, "{cfg}: {a}");
        assert_eq!(own_one["check_workers"], 1, "{cfg}");
        assert_eq!(own_four["check_workers"], 4, "{cfg}");
        assert_eq!(own_one["spilled"], false, "{cfg}");
        assert_eq!(own_four["spilled"], false, "{cfg}");
        // a spilled pass keeps one check's arrays at a time
        assert_eq!(own_spilled["check_workers"], 1, "{cfg}");
        assert_eq!(own_spilled["spilled"], true, "{cfg}");
        assert_eq!(left_in(&dir), Vec::<String>::new(), "{cfg}");
        if code == 13 {
            // the first failing check in order: Settles for the first process
            assert_eq!(a["violation"]["property"], "Settles", "{a}");
            assert_eq!(
                a["lasso_trace"]["cycle"].as_array().expect("cycle").len(),
                12,
                "{a}"
            );
            assert_eq!(a["lasso_trace"]["back_to"]["state"], 1, "{a}");
        } else {
            assert_array_reuse(
                spec,
                serde_json::from_value(own_one["array_bytes"].clone()).expect("array bytes"),
            );
        }
    }
}
