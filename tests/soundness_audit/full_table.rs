//! A fixed table that fills mid-level: every check after the fill comes later in TLC's order
//! than every check before it, so a failure found after the fill decides the level only where
//! none came before it. The interpreter goes on to TLC's first failure where it can, and a
//! compiled search stops at the discovery the table has no room for, with no answer

use std::path::Path;

use serde_json::{Value, json};

use crate::evaluation_order::{Decline, assert_declined};
use crate::gen_error_class::{EVERY_BACKEND, forced};
use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, stop_totals, write_spec};

/// `x = 0` steps to 1 and then 2. A raises on `x = 1`, generated first, and B is false on
/// `x = 2`; a level with room ranks B's violation over A's error, but TLC 2026.12.01 meets A
/// first and stops there (exit 76, trace `0 -> 1`)
const FULL_LATER: &str = "---- MODULE FullLater ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' \\in 1..2 ELSE UNCHANGED x
A == IF x = 1 THEN 1 \\div (x - 1) = 0 ELSE TRUE
B == x # 2
====
";
const FULL_LATER_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANTS A B\n";

fn check(spec: &Path, conf: &Path, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let mut args = vec![
        "check",
        arg(spec),
        arg(conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

fn xs(v: &Value) -> Vec<i64> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect()
}

/// `(1, 0)` overflows a 64-slot table with 80 distinct `(3, y)` states and then emits `(2, 0)`
/// (violating `Inv`), while `(1, 1)` in the same level deadlocks. TLC stops on `Inv` (exit 12,
/// 84 generated, 84 distinct, 81 queued at depth 3, trace `(0, 0) -> (1, 0) -> (2, 0)`).
const DET_TBL_DL: &str = "---- MODULE DetTblDl ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next ==
  \\/ (x = 0 /\\ x' = 1 /\\ y' \\in {0, 1})
  \\/ (x = 1 /\\ y = 0 /\\ x' = 3 /\\ y' \\in 1..80)
  \\/ (x = 1 /\\ y = 0 /\\ x' = 2 /\\ y' = 0)
  \\/ (x \\in {2, 3} /\\ UNCHANGED <<x, y>>)
Inv == x # 2
====
";
const DET_TBL_DL_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// Same as `DET_TBL_DL` without the `(2, 0)` branch: all 80 dropped successors pass `Inv` and
/// `(1, 1)` deadlocks (TLC: exit 11, 83 generated, 83 distinct, 80 queued at depth 3, trace
/// `(0, 0) -> (1, 1)`).
const DET_TBL_DEADLOCK: &str = "---- MODULE DetTblDeadlock ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next ==
  \\/ (x = 0 /\\ x' = 1 /\\ y' \\in {0, 1})
  \\/ (x = 1 /\\ y = 0 /\\ x' = 3 /\\ y' \\in 1..80)
  \\/ (x = 3 /\\ UNCHANGED <<x, y>>)
Inv == x # 2
====
";

/// `DET_TBL_DL` under `SYMMETRY`: a full fixed table stops the level rather than expanding
/// `(1, 1)` past the full table.
const SYM_TBL_DL: &str = "---- MODULE SymTblDl ----
EXTENDS Naturals, TLC
CONSTANTS P
VARIABLES x, y, p
Sym == Permutations(P)
Init == x = 0 /\\ y = 0 /\\ p \\in P
Next ==
  \\/ (x = 0 /\\ x' = 1 /\\ y' \\in {0, 1} /\\ p' = p)
  \\/ (x = 1 /\\ y = 0 /\\ x' = 3 /\\ y' \\in 1..80 /\\ p' = p)
  \\/ (x = 1 /\\ y = 0 /\\ x' = 2 /\\ y' = 0 /\\ p' = p)
  \\/ (x \\in {2, 3} /\\ UNCHANGED <<x, y, p>>)
Inv == x # 2
====
";
const SYM_TBL_DL_CFG: &str =
    "INIT Init\nNEXT Next\nCONSTANTS P = {p1, p2}\nSYMMETRY Sym\nINVARIANT Inv\n";

/// `DET_TBL_DL` under `VIEW`: a full fixed table stops the level rather than expanding `(1, 1)`
/// past the full table.
const VIEW_TBL_DL: &str = "---- MODULE ViewTblDl ----
EXTENDS Naturals
VARIABLES x, y
V == <<x, y>>
Init == x = 0 /\\ y = 0
Next ==
  \\/ (x = 0 /\\ x' = 1 /\\ y' \\in {0, 1})
  \\/ (x = 1 /\\ y = 0 /\\ x' = 3 /\\ y' \\in 1..80)
  \\/ (x = 1 /\\ y = 0 /\\ x' = 2 /\\ y' = 0)
  \\/ (x \\in {2, 3} /\\ UNCHANGED <<x, y>>)
Inv == x # 2
====
";
const VIEW_TBL_DL_CFG: &str = "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\n";

/// `DET_TBL_DL` with a `PrintT` after the table fills: a full fixed table halts before running
/// the print or expanding `(1, 1)`.
const RUNTIME_TBL_DL: &str = "---- MODULE RuntimeTblDl ----
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next ==
  \\/ (x = 0 /\\ x' = 1 /\\ y' \\in {0, 1})
  \\/ (x = 1 /\\ y = 0 /\\ x' = 3 /\\ y' \\in 1..80)
  \\/ (x = 1 /\\ y = 0 /\\ x' = 2 /\\ y' = 0 /\\ PrintT(\"after-full\"))
  \\/ (x \\in {2, 3} /\\ UNCHANGED <<x, y>>)
Inv == x # 2
====
";

fn check_threads(
    spec: &Path,
    conf: &Path,
    backend: &str,
    threads: &str,
    extra: &[&str],
) -> (Option<i32>, Value) {
    let mut args = vec![
        "check",
        arg(spec),
        arg(conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        threads,
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

fn xys(v: &Value) -> Vec<(i64, i64)> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| {
            (
                s["vars"]["x"].as_i64().expect("x"),
                s["vars"]["y"].as_i64().expect("y"),
            )
        })
        .collect()
}

/// Asserts a check stopped with its table full and no part of an answer. A compiled search and
/// the interpreter word it apart
fn assert_table_full(at: &str, code: Option<i32>, v: &Value, message: &str) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["kind"], "capacity", "{at}: {v}");
    assert_eq!(v["error"]["message"], message, "{at}: {v}");
    for part in ["stats", "stopped_bfs", "compiled_bfs", "violation", "trace"] {
        assert!(v[part].is_null(), "{at}: {part}: {v}");
    }
    assert_eq!(v["prints"], json!([]), "{at}: {v}");
}

const COMPILED_FULL: &str = "search capacity exhausted: table_full";
const INTERP_FULL: &str = "table full";

#[test]
fn a_full_table_reports_the_first_failure_after_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "FullLater", FULL_LATER, FULL_LATER_CFG);
    let spill = dir.path().join("spill");
    let modes: [&[&str]; 3] = [
        &["--slots", "2"],
        &["--compact", "1024", "--slots", "1"],
        &[
            "--compact",
            "1024",
            "--slots",
            "1",
            "--spill",
            arg(&spill),
            "--spill-ram",
            "0",
        ],
    ];
    for b in BACKENDS {
        for extra in modes {
            let (code, v) = check(&spec, &conf, b, extra);
            assert_eq!(code, Some(76), "{b} {extra:?}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{b} {extra:?}: {v}");
            assert_eq!(v["error"]["invariant"], "A", "{b} {extra:?}: {v}");
            assert_eq!(xs(&v), vec![0, 1], "{b} {extra:?}: {v}");
        }
    }
}

#[test]
fn full_stops_halts_level_cleanly_under_symmetry_view_and_runtime() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (sym_spec, sym_conf) = write_spec(dir.path(), "SymTblDl", SYM_TBL_DL, SYM_TBL_DL_CFG);
    let (view_spec, view_conf) = write_spec(dir.path(), "ViewTblDl", VIEW_TBL_DL, VIEW_TBL_DL_CFG);
    let (rt_spec, rt_conf) = write_spec(dir.path(), "RuntimeTblDl", RUNTIME_TBL_DL, DET_TBL_DL_CFG);

    for b in EVERY_BACKEND {
        // the interpreter refuses both, so the default backend goes on to the compiled search
        let full = if b == "interp" {
            INTERP_FULL
        } else {
            COMPILED_FULL
        };
        for (name, spec, conf) in [
            ("SymTblDl", &sym_spec, &sym_conf),
            ("ViewTblDl", &view_spec, &view_conf),
        ] {
            for threads in ["1", "4"] {
                let (code, v) = check_threads(spec, conf, b, threads, &["--slots", "64"]);
                assert_table_full(&format!("{name} {b} t={threads}"), code, &v, full);
            }
            if name == "SymTblDl" && forced(b) {
                let (code, v) =
                    check_threads(spec, conf, b, "1", &["--no-auto-widen", "--int-bits", "5"]);
                assert_eq!(code, Some(1), "{name} {b}: {v}");
                assert_eq!(v["error"]["kind"], "encoding_overflow", "{name} {b}: {v}");
                assert_eq!(v["error"]["cause"]["kind"], "int", "{name} {b}: {v}");
                assert_eq!(v["error"]["cause"]["at"], "y", "{name} {b}: {v}");
                assert!(
                    v["trace"].is_null() && v["violation"].is_null(),
                    "{name} {b}: {v}"
                );
            }
            // without --slots the same spec finds TLC's Inv violation cleanly
            let (code, v) = check_threads(spec, conf, b, "1", &[]);
            assert_eq!(code, Some(12), "{name} {b} auto: {v}");
            assert_eq!(
                v["violation"],
                json!({"property": "Inv"}),
                "{name} {b}: {v}"
            );
            assert_eq!(xys(&v), vec![(0, 0), (1, 0), (2, 0)], "{name} {b}: {v}");
        }

        let (code, v) = check_threads(&rt_spec, &rt_conf, b, "1", &["--slots", "64"]);
        let at = format!("RuntimeTblDl {b}");
        if forced(b) {
            assert_declined(&at, code, &v, Decline::Effects);
        } else {
            assert_table_full(&at, code, &v, INTERP_FULL);
        }
    }
}

#[test]
fn single_worker_full_table_replay_keeps_dropped_states_and_tlc_totals() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (inv_spec, inv_conf) = write_spec(dir.path(), "DetTblDl", DET_TBL_DL, DET_TBL_DL_CFG);
    let (dl_spec, dl_conf) = write_spec(
        dir.path(),
        "DetTblDeadlock",
        DET_TBL_DEADLOCK,
        DET_TBL_DL_CFG,
    );

    for b in EVERY_BACKEND {
        for threads in ["1", "4"] {
            let (code, v) = check_threads(&inv_spec, &inv_conf, b, threads, &["--slots", "64"]);
            if forced(b) {
                assert_table_full(
                    &format!("DetTblDl {b} t={threads}"),
                    code,
                    &v,
                    COMPILED_FULL,
                );
                continue;
            }
            assert_eq!(code, Some(12), "DetTblDl {b} t={threads}: {v}");
            assert_eq!(
                v["violation"],
                json!({"property": "Inv"}),
                "DetTblDl {b} t={threads}: {v}"
            );
            assert_eq!(
                xys(&v),
                vec![(0, 0), (1, 0), (2, 0)],
                "DetTblDl {b} t={threads}: {v}"
            );
            let t = stop_totals(&v);
            assert_eq!(
                (
                    t["depth"].as_u64(),
                    t["generated"].as_u64(),
                    t["distinct"].as_u64(),
                    t["queue"].as_u64()
                ),
                (Some(3), Some(84), Some(84), Some(81)),
                "DetTblDl {b} t={threads}: {v}"
            );
        }

        let (code, v) = check_threads(&dl_spec, &dl_conf, b, "1", &["--slots", "64"]);
        if forced(b) {
            assert_table_full(&format!("DetTblDeadlock {b}"), code, &v, COMPILED_FULL);
            continue;
        }
        assert_eq!(code, Some(11), "DetTblDeadlock {b}: {v}");
        assert_eq!(v["result"], "deadlock", "DetTblDeadlock {b}: {v}");
        assert_eq!(xys(&v), vec![(0, 0), (1, 1)], "DetTblDeadlock {b}: {v}");
        let t = stop_totals(&v);
        assert_eq!(
            (
                t["depth"].as_u64(),
                t["generated"].as_u64(),
                t["distinct"].as_u64(),
                t["queue"].as_u64()
            ),
            (Some(3), Some(83), Some(83), Some(80)),
            "DetTblDeadlock {b}: {v}"
        );
    }
}
