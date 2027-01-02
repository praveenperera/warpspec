//! `--fp128`: a search keyed on 128-bit fingerprints must end as the 64-bit search does on
//! every model whose 64-bit fingerprints do not collide, with the same verdict, counts, trace
//! and liveness pass, and every mode that keeps 64-bit keys must refuse it before it searches

#[path = "support/runner.rs"]
mod runner;

use std::path::PathBuf;
use std::process::Output;

use runner::warpspec_host;
use serde_json::Value;

fn host(args: &[&str]) -> Output {
    warpspec_host().args(args).output().expect("run warpspec-host")
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

/// The run's JSON line without what a run measures rather than finds: its timings, its peak
/// memory, the liveness arrays' bytes and the memory budget, half of what is available
fn found(o: &Output) -> Value {
    fn strip(v: &mut Value) {
        match v {
            Value::Object(m) => {
                m.retain(|k, _| !(k == "seconds" || k.ends_with("_s") || k.ends_with("per_s") || k == "peak_rss" || k == "array_bytes" || k == "ram_budget"));
                m.values_mut().for_each(strip);
            }
            Value::Array(xs) => xs.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let out = String::from_utf8_lossy(&o.stdout);
    let mut v: Value = out.lines().last().and_then(|l| serde_json::from_str(l).ok()).unwrap_or_else(|| panic!("no JSON on stdout: {out}\nstderr: {}", stderr(o)));
    strip(&mut v);
    v
}

fn counts(v: &Value) -> (u64, u64, u64) {
    (v["distinct"].as_u64().unwrap(), v["generated_all"].as_u64().unwrap(), v["depth"].as_u64().unwrap())
}

/// An empty directory for one test case
fn fresh(name: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("fp128").join(name);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// `gen-cpu-bfs --model model` with `extra`, keyed on 64 bits and then on 128: both must exit
/// with `code` and print the same JSON, but for the index each kept, and the same trace on
/// stderr; returns the JSON
fn same(model: &str, extra: &[&str], code: i32) -> Value {
    let mut args = vec!["gen-cpu-bfs", "--model", model, "--threads", "4"];
    args.extend_from_slice(extra);
    let plain = host(&args);
    args.push("--fp128");
    let wide = host(&args);
    assert_eq!(plain.status.code(), Some(code), "{model} {extra:?}: {}", stderr(&plain));
    assert_eq!(wide.status.code(), Some(code), "{model} {extra:?} --fp128: {}", stderr(&wide));
    let (mut v, mut w) = (found(&plain), found(&wide));
    if let (Some(a), Some(b)) = (v["extra"].as_object_mut().and_then(|x| x.remove("index")), w["extra"].as_object_mut().and_then(|x| x.remove("index"))) {
        assert_eq!(b["kind"], "wide", "{model} {extra:?}");
        assert_ne!(a["kind"], "wide", "{model} {extra:?}");
    }
    assert_eq!(w, v, "{model} {extra:?}");
    assert_eq!(stderr(&wide), stderr(&plain), "{model} {extra:?}");
    v
}

#[test]
fn wide_keys_match_the_plain_search_on_the_committed_models() {
    // TLC v1.8.0: results/tlc/lm-c6-w24.log and ewd998big-n2-w8.log
    assert_eq!(counts(&same("lm_c6", &["--skip-liveness"], 0)), (724_274, 2_729_079, 61));
    assert_eq!(counts(&same("ewd998big_n2", &["--skip-liveness"], 0)), (16_354, 83_308, 35));
    // a limit counts states, whatever their keys' width
    assert_eq!(counts(&same("ewd998big_n2", &["--skip-liveness", "--slots", "65536"], 0)), (16_354, 83_308, 35));
    // invariant violations and a deadlock, with their traces
    for model in ["trace_diehard", "trace_hanoi", "trace_deadlock", "trace_samelevel"] {
        let v = same(model, &[], 1);
        assert!(v["trace"].as_array().is_some_and(|t| !t.is_empty()), "{model}: {v}");
    }
    // SYMMETRY and VIEW
    for (model, want) in [("sym_sparse", (7, 13, 3)), ("sym_wide_split", (24, 27, 17)), ("german_cmp", (1107, 3281, 19))] {
        assert_eq!(counts(&same(model, &["--skip-liveness"], 0)), want, "{model}");
    }
    let v = same("view_init_inv", &["--skip-liveness"], 1);
    assert_eq!(v["violation"]["name"], "Inv", "{v}");
    // the Tarjan liveness pass, passing and failing, its lassos on stderr
    for (model, status) in [("live_counter", "ok"), ("live_strong", "ok"), ("live_weak", "liveness_violated"), ("live_unfair", "liveness_violated"), ("live_loop", "liveness_violated")] {
        let code = if status == "ok" { 0 } else { 1 };
        let v = same(model, &[], code);
        assert_eq!(v["status"], status, "{model}: {v}");
    }
    // the same pass with its graph spilled to files, the map's runs keyed on 128 bits
    for model in ["live_counter", "live_weak", "live_loop"] {
        let dir = fresh(&format!("live-{model}"));
        let mem = host(&["gen-cpu-bfs", "--model", model, "--threads", "4"]);
        let spilled = host(&["gen-cpu-bfs", "--model", model, "--threads", "4", "--fp128", "--spill", dir.to_str().unwrap(), "--spill-ram", "0"]);
        assert_eq!(spilled.status.code(), mem.status.code(), "{model}: {}", stderr(&spilled));
        let (mut a, mut b) = (found(&mem), found(&spilled));
        assert_eq!(b["extra"]["liveness"]["spilled"], true, "{model}: {b}");
        for v in [&mut a, &mut b] {
            let l = v["extra"]["liveness"].as_object_mut().unwrap();
            for k in ["spilled", "spill_bytes", "ram_budget", "check_workers"] {
                l.remove(k);
            }
        }
        assert_eq!(b, a, "{model}");
        assert_eq!(stderr(&spilled), stderr(&mem), "{model}");
    }
}

/// A one-word model whose word is its own key searches with a dense bitmap on 64 bits, where
/// `--fp128` keeps a table and must still end the same way
#[test]
fn wide_keys_keep_the_table_where_64_bits_go_dense() {
    let run = |model: &str, extra: &[&str]| {
        let args = [&["gen-cpu-bfs", "--model", model, "--threads", "4"][..], extra].concat();
        (host(&args), host(&[&args[..], &["--fp128"]].concat()))
    };
    // a passing run reports its visited set: a bitmap on 64 bits, a table on 128
    let (dense, wide) = run("ewd998big_n2", &["--skip-liveness"]);
    assert_eq!(dense.status.code(), Some(0), "{}", stderr(&dense));
    assert_eq!(wide.status.code(), Some(0), "--fp128: {}", stderr(&wide));
    let (d, w) = (found(&dense), found(&wide));
    assert_eq!(d["extra"]["index"]["kind"], "bitmap", "{d}");
    assert_eq!(w["extra"]["index"]["kind"], "wide", "--fp128: {w}");
    // TLC v1.8.0: results/tlc/ewd998big-n2-w8.log
    assert_eq!(counts(&d), (16_354, 83_308, 35));
    assert_eq!(counts(&w), (16_354, 83_308, 35));
    // a violation stops both at the same state with the same trace
    let (dense, wide) = run("trace_diehard", &[]);
    assert_eq!(dense.status.code(), Some(1), "{}", stderr(&dense));
    assert_eq!(wide.status.code(), Some(1), "--fp128: {}", stderr(&wide));
    let v = found(&dense);
    assert_eq!(v["violation"]["name"], "NotSolved", "{v}");
    assert_eq!(v["stopped_bfs"]["distinct"], 14, "{v}");
    assert_eq!(found(&wide), v);
    assert_eq!(stderr(&wide), stderr(&dense));
}

#[test]
fn wide_keys_match_the_plain_search_under_dfid() {
    for model in ["trace_diehard", "trace_deadlock"] {
        let plain = host(&["gen-cpu-dfid", "--model", model, "--max-depth", "10"]);
        let wide = host(&["gen-cpu-dfid", "--model", model, "--max-depth", "10", "--fp128"]);
        assert_eq!(wide.status.code(), plain.status.code(), "{model}: {}", stderr(&wide));
        assert_eq!(found(&wide), found(&plain), "{model}");
        assert_eq!(stderr(&wide), stderr(&plain), "{model}");
    }
}

/// Runs `args` and checks it stops before searching with the refusal naming `mode`
fn refuses(args: &[&str], mode: &str) {
    let o = host(args);
    assert_eq!(o.status.code(), Some(1), "{args:?}: {}", stderr(&o));
    let want = format!("--fp128 keys the visited set on 128-bit fingerprints, which {mode} cannot hold: it keeps 64-bit keys");
    assert!(stderr(&o).contains(&want), "{args:?}: {}", stderr(&o));
}

#[test]
fn modes_that_keep_64_bit_keys_refuse_wide_keys() {
    let dir = fresh("refusals");
    let d = dir.to_str().unwrap();
    refuses(&["gen-cpu-bfs", "--model", "lm_c6", "--skip-liveness", "--fp128", "--compact", "131072"], "the compact set (--compact)");
    refuses(&["gen-cpu-bfs", "--model", "lm_c6", "--skip-liveness", "--fp128", "--compact", "16", "--spill", d], "the spill tier (--compact with --spill)");
    refuses(&["gen-cpu-bfs", "--model", "live_counter", "--fp128", "--liveness-engine", "coloring"], "the coloring liveness pass (--liveness-engine coloring or cross)");
    refuses(&["gen-cpu-bfs", "--model", "live_counter", "--fp128", "--liveness-engine", "cross"], "the coloring liveness pass (--liveness-engine coloring or cross)");
}

#[test]
fn wide_keys_spill_past_the_budget() {
    let dir = fresh("spill");
    for fp128 in [&[][..], &["--fp128"]] {
        let args = ["gen-cpu-bfs", "--model", "lm_c6", "--threads", "4", "--skip-liveness", "--auto-ram", "2M", "--auto-spill-dir", dir.to_str().unwrap()];
        let o = host(&[&args[..], fp128].concat());
        assert!(o.status.success(), "{fp128:?}: {}", stderr(&o));
        let v = found(&o);
        assert_eq!(counts(&v), (724_274, 2_729_079, 61), "{fp128:?}");
        assert_eq!(v["extra"]["index"]["kind"], "spill", "{fp128:?}: {v}");
        assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0, "{fp128:?}");
    }
}
