//! A one-word model whose word is its own key keeps its visited set as a dense bitmap on an
//! auto-sized plain search. The bitmap must hold exactly the states the fingerprint table
//! would: the verdict, the counts where the search stops and the shortest trace are TLC's,
//! state 0 (every variable 0) included, on one worker or several, with the bitmap or with
//! `--no-dense-bitmap`, and a fixed `--slots` table stays a table

use serde_json::{Value, json};

use crate::support::{Tlc, assert_report, check, stopped_counts, write_spec};

const CLIMB: &str = "---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y \\in 0..2
Next == \\/ x < 40 /\\ x' = x + 1 /\\ y' = (y + x) % 7
        \\/ x > 3 /\\ x' = x - 2 /\\ y' = y
Inv == ~(x = 37 /\\ y = 5)
====
";

const HALT: &str = "---- MODULE M ----
EXTENDS Naturals
VARIABLES p, q
Init == p = 0 /\\ q = 0
Next == \\/ p < 6 /\\ p' = p + 1 /\\ q' = q
        \\/ q < 5 /\\ p > 2 /\\ q' = q + 1 /\\ p' = p
        \\/ p = 6 /\\ q < 5 /\\ p' = 0 /\\ q' = q + 1
====
";

/// TLC 2.19's trace of `CLIMB`'s violation as (x, y), 41 states
const CLIMB_TRACE: [(u64, u64); 41] = [
    (0, 0),
    (1, 0),
    (2, 1),
    (3, 3),
    (4, 6),
    (5, 3),
    (6, 1),
    (7, 0),
    (8, 0),
    (9, 1),
    (10, 3),
    (11, 6),
    (12, 3),
    (13, 1),
    (14, 0),
    (15, 0),
    (16, 1),
    (17, 3),
    (18, 6),
    (19, 3),
    (20, 1),
    (21, 0),
    (22, 0),
    (23, 1),
    (24, 3),
    (25, 6),
    (26, 3),
    (27, 1),
    (28, 0),
    (29, 0),
    (30, 1),
    (31, 3),
    (32, 6),
    (33, 3),
    (34, 1),
    (35, 0),
    (33, 0),
    (34, 5),
    (35, 4),
    (36, 4),
    (37, 5),
];

/// The ways each case is checked: the JIT and the rustc runner, which share the search that
/// keeps the bitmap, on one worker and four, with the bitmap allowed or not
fn runs() -> Vec<(&'static str, &'static str, bool)> {
    let mut out = Vec::new();
    for backend in ["jit", "rustc"] {
        for threads in ["1", "4"] {
            for dense in [true, false] {
                out.push((backend, threads, dense));
            }
        }
    }
    out
}

fn args(threads: &str, dense: bool, extra: &[&str]) -> Vec<String> {
    let mut a = vec!["--threads".to_string(), threads.to_string()];
    if !dense {
        a.push("--no-dense-bitmap".into());
    }
    a.extend(extra.iter().map(|s| s.to_string()));
    a
}

/// The runner's description of its visited set, which only a passing report carries
fn visited(v: &Value) -> &Value {
    &v["runner"]["extra"]
}

#[test]
fn a_dense_bitmap_finds_tlcs_shortest_violation() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (tla, cfg) = write_spec(dir.path(), "M", CLIMB, cfg);
    let trace: Vec<Value> = CLIMB_TRACE
        .iter()
        .map(|&(x, y)| json!({ "x": x, "y": y }))
        .collect();
    for (backend, threads, dense) in runs() {
        let at = format!("climb on {backend} -w {threads} dense {dense}");
        let (code, v) = check(&tla, &cfg, backend, &args(threads, dense, &[]));
        let v = assert_report(&at, code, v, &Tlc::Violated("Inv", &trace));
        // TLC: 265 distinct, 496 generated at depth 41 when the violation stops it
        assert_eq!(stopped_counts(&v), (265, 496, 41), "{at}: {v}");
    }
}

#[test]
fn a_dense_bitmap_finds_tlcs_shortest_deadlock_from_state_zero() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "M", HALT, "INIT Init\nNEXT Next\n");
    // the only initial state packs to word 0, which a fingerprint table reserves and a
    // bitmap must not
    let mut trace: Vec<Value> = (0..=6).map(|p| json!({ "p": p, "q": 0 })).collect();
    trace.extend((1..=5).map(|q| json!({ "p": 6, "q": q })));
    for (backend, threads, dense) in runs() {
        let at = format!("halt on {backend} -w {threads} dense {dense}");
        let (code, v) = check(&tla, &cfg, backend, &args(threads, dense, &[]));
        let v = assert_report(&at, code, v, &Tlc::Deadlock(&trace));
        // TLC: 39 distinct, 56 generated at depth 12 when the deadlock stops it
        assert_eq!(stopped_counts(&v), (39, 56, 12), "{at}: {v}");
    }
}

#[test]
fn a_dense_bitmap_counts_tlcs_states_and_only_an_auto_sized_table_becomes_one() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "M", CLIMB, "INIT Init\nNEXT Next\n");
    for (backend, threads, dense) in runs() {
        let at = format!("climb passing on {backend} -w {threads} dense {dense}");
        let (code, v) = check(&tla, &cfg, backend, &args(threads, dense, &[]));
        // TLC: 279 distinct, 534 generated, depth 44
        let v = assert_report(&at, code, v, &Tlc::Passed((279, 534, 44)));
        let extra = visited(&v);
        assert_eq!(extra["dense"].is_object(), dense, "{at}: {v}");
        assert_eq!(extra["slots"].is_u64(), !dense, "{at}: {v}");
        if dense {
            // the packed word's used bits, which the generator counts from each variable's type
            let bits = extra["dense"]["bits"].as_u64().expect("bits");
            assert!((9..=28).contains(&bits), "{at}: {v}");
            assert_eq!(
                extra["dense"]["bytes"],
                (1u64 << bits).div_ceil(64) * 8,
                "{at}: {v}"
            );
        }
        // a fixed table is the user's capacity, so it stays a table that may fill
        let (code, v) = check(
            &tla,
            &cfg,
            backend,
            &args(threads, dense, &["--slots", "4096"]),
        );
        let v = assert_report(&at, code, v, &Tlc::Passed((279, 534, 44)));
        assert!(visited(&v)["dense"].is_null(), "{at} --slots: {v}");
        let (code, v) = check(
            &tla,
            &cfg,
            backend,
            &args(threads, dense, &["--slots", "100"]),
        );
        assert_report(
            &format!("{at} --slots 100"),
            code,
            v,
            &Tlc::Stopped("capacity"),
        );
    }
}
