//! The counts a search that stops on an invariant reports are the ones TLC's search had when
//! it stopped. A level checked in TLC's order once stopped with the counts of the level before
//! it, or with the whole level's, so the closing totals said more or fewer states than TLC's

use std::path::Path;
use std::process::Command;

use serde_json::Value;

use crate::harness::{cache_dir, cpu_backend, generator, json, run, stdout};
use crate::support::{BACKENDS, arg, write_spec};

/// A makes x = 1, which fails InvA, before B makes x = 2, which fails InvB, checked first,
/// and C raises an Assert
const SPEC: &str = "---- MODULE MixedOrder ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
A == x = 0 /\\ x' = 1
B == x = 0 /\\ x' = 2
C == x = 0 /\\ Assert(FALSE, \"later\") /\\ x' = 3
Next == A \\/ B \\/ C
InvB == x # 2
InvA == x # 1
====
";

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANTS InvB InvA\n";

/// `warpspec tlc` on `backend` in `dir`, as TLC is run there
fn tlc(dir: &Path, backend: &str) -> (Option<i32>, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["tlc", "-config", "MixedOrder.cfg", "MixedOrder"])
        .env("WARPSPEC_GEN", generator())
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_CPU_BACKEND", cpu_backend(backend))
        .current_dir(dir)
        .output()
        .expect("run warpspec tlc");
    (out.status.code(), stdout(&out))
}

/// TLC 2.19 generates x = 1 from A first, reports InvA with trace x = 0, 1 (exit 12), and
/// closes with "2 states generated, 2 distinct states found, 0 states left on queue" at
/// depth 2: the stop is counted where it happened, not at the level's end or start
#[test]
fn a_violation_reports_the_counts_where_the_search_stopped() {
    let modes: [&[&str]; 3] = [
        &[],
        &["--compact", "16"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill-ram",
            "0",
            "--spill",
            "SPILL",
        ],
    ];
    for b in BACKENDS {
        for mode in modes {
            let at = format!("{b} {mode:?}");
            let dir = tempfile::tempdir().expect("a temp dir");
            let (p, c) = write_spec(dir.path(), "MixedOrder", SPEC, CFG);
            let spill = dir.path().join("spill");
            let mut args = vec![
                "check",
                arg(&p),
                arg(&c),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ];
            for a in mode {
                args.push(if *a == "SPILL" { arg(&spill) } else { a });
            }
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "InvA", "{at}: {v}");
            let xs: Vec<i64> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["vars"]["x"].as_i64().expect("x"))
                .collect();
            assert_eq!(xs, [0, 1], "{at}: {v}");
            assert_eq!(v["trace"][1]["action"], "A", "{at}: {v}");
            let stop = crate::support::stop_totals(&v);
            let totals: Vec<Value> = ["generated", "distinct", "queue", "depth"]
                .iter()
                .map(|k| stop[*k].clone())
                .collect();
            assert_eq!(totals, [2, 2, 0, 2].map(Value::from), "{at}: {v}");
        }

        let dir = tempfile::tempdir().expect("a temp dir");
        write_spec(dir.path(), "MixedOrder", SPEC, CFG);
        let (code, out) = tlc(dir.path(), b);
        assert_eq!(code, Some(12), "{b}: {out}");
        assert!(out.contains("Invariant InvA is violated"), "{b}: {out}");
        assert!(
            out.contains("2 states generated, 2 distinct states found, 0 states left on queue."),
            "{b}: {out}"
        );
        assert!(
            out.contains("The depth of the complete state graph search is 2."),
            "{b}: {out}"
        );
    }
}

/// A pruned failing successor before a later Assert (`MixedPruned`) never enters the graph,
/// so TLC closes with `(generated=2, distinct=1, queue=0, depth=1)`; a plain non-mixed
/// violation (`PlainViolation`) closes with `(generated=2, distinct=2, queue=0, depth=2)`.
/// Both CPU backends must match TLC across exact, `--compact`, `--spill`, and `warpspec tlc`
#[test]
fn pruned_and_plain_violations_report_tlc_stop_totals() {
    let cases = [
        (
            "MixedPruned",
            "---- MODULE MixedPruned ----\n\
EXTENDS Naturals, TLC\n\
VARIABLE x\n\
Init == x = 0\n\
Bad == x = 0 /\\ x' = 1\n\
Crash == x = 0 /\\ Assert(FALSE, \"later\") /\\ x' = 2\n\
Next == Bad \\/ Crash\n\
Inv == x # 1\n\
Keep == x # 1\n\
====\n",
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            [2, 1, 0, 1],
            "2 states generated, 1 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 1.",
        ),
        (
            "PlainViolation",
            "---- MODULE PlainViolation ----\n\
EXTENDS Naturals\n\
VARIABLE x\n\
Init == x = 0\n\
Next == x' = 1\n\
Inv == x # 1\n\
====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            [2, 2, 0, 2],
            "2 states generated, 2 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 2.",
        ),
    ];
    let modes: [&[&str]; 3] = [
        &[],
        &["--compact", "16"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill-ram",
            "0",
            "--spill",
            "SPILL",
        ],
    ];
    for (name, spec, cfg, want, want_line, want_depth) in cases {
        for b in BACKENDS {
            for mode in modes {
                let at = format!("{name} {b} {mode:?}");
                let dir = tempfile::tempdir().expect("a temp dir");
                let (p, c) = write_spec(dir.path(), name, spec, cfg);
                let spill = dir.path().join("spill");
                let mut args = vec![
                    "check",
                    arg(&p),
                    arg(&c),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                for a in mode {
                    args.push(if *a == "SPILL" { arg(&spill) } else { a });
                }
                let out = run(&args);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(12), "{at}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                let stop = crate::support::stop_totals(&v);
                let totals: Vec<Value> = ["generated", "distinct", "queue", "depth"]
                    .iter()
                    .map(|k| stop[*k].clone())
                    .collect();
                assert_eq!(totals, want.map(Value::from), "{at}: {v}");
            }

            let dir = tempfile::tempdir().expect("a temp dir");
            write_spec(dir.path(), name, spec, cfg);
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args(["tlc", "-config", &format!("{name}.cfg"), name])
                .env("WARPSPEC_GEN", generator())
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .env("WARPSPEC_NO_GPU", "1")
                .env("WARPSPEC_CPU_BACKEND", cpu_backend(b))
                .current_dir(dir.path())
                .output()
                .expect("run warpspec tlc");
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(12), "{name} {b}: {text}");
            assert!(text.contains(want_line), "{name} {b}: {text}");
            assert!(text.contains(want_depth), "{name} {b}: {text}");
        }
    }
}

/// TLC meets a level's failures in the order its one worker builds them, whatever their
/// invariant codes: A builds x = 1 before B builds x = 2, which fails InvB, listed first. In
/// TwoInvariants x = 1 fails InvA, and TLC reports InvA with trace x = 0, 1 and closes with
/// `(generated=2, distinct=2, queue=0, depth=2)` (exit 12); in TwoInvariantKinds x = 1 raises an
/// Assert in InvA, and TLC reports evaluating InvA failed with the same trace (exit 76). The
/// search once ranked the level by lowest code and reported InvB, and without a trace closed
/// with the counts its last level started with, as PlainViolation did
#[test]
fn the_first_failure_in_tlc_order_names_the_verdict_with_or_without_a_trace() {
    let spec = |name: &str, inv_a: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nA == x' = 1\nB == x' = 2\nNext == A \\/ B\nInvB == x # 2\nInvA == {inv_a}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANTS InvB InvA\n";
    let plain = "---- MODULE PlainViolation ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == x # 1\n====\n";
    let plain_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let cases = [
        (
            "TwoInvariants",
            spec("TwoInvariants", "x # 1"),
            cfg,
            12,
            "InvA",
            Some([2, 2, 0, 2]),
        ),
        (
            "TwoInvariantKinds",
            spec(
                "TwoInvariantKinds",
                "IF x = 1 THEN Assert(FALSE, \"first state\") ELSE TRUE",
            ),
            cfg,
            76,
            "InvA",
            None,
        ),
        (
            "PlainViolation",
            plain.to_string(),
            plain_cfg,
            12,
            "Inv",
            Some([2, 2, 0, 2]),
        ),
    ];
    let modes: [&[&str]; 3] = [
        &[],
        &["--compact", "16"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill-ram",
            "0",
            "--spill",
            "SPILL",
        ],
    ];
    for (name, tla, cfg, exit, inv, totals) in &cases {
        for b in BACKENDS {
            for mode in modes {
                for no_trace in [false, true] {
                    let at = format!("{name} {b} {mode:?} no_trace={no_trace}");
                    let dir = tempfile::tempdir().expect("a temp dir");
                    let (p, c) = write_spec(dir.path(), name, tla, cfg);
                    let spill = dir.path().join("spill");
                    let mut args = vec![
                        "check",
                        arg(&p),
                        arg(&c),
                        "--cpu",
                        "--cpu-backend",
                        b,
                        "--json",
                    ];
                    for a in mode {
                        args.push(if *a == "SPILL" { arg(&spill) } else { a });
                    }
                    if no_trace {
                        args.push("--no-trace");
                    }
                    let out = run(&args);
                    let v = json(&out);
                    assert_eq!(out.status.code(), Some(*exit), "{at}: {v}");
                    let named = if *exit == 76 {
                        &v["error"]["invariant"]
                    } else {
                        &v["violation"]["property"]
                    };
                    assert_eq!(named, *inv, "{at}: {v}");
                    if no_trace {
                        assert!(v["trace"].is_null(), "{at}: {v}");
                    } else {
                        let xs: Vec<i64> = v["trace"]
                            .as_array()
                            .expect("a trace")
                            .iter()
                            .map(|s| s["vars"]["x"].as_i64().expect("x"))
                            .collect();
                        assert_eq!(xs, [0, 1], "{at}: {v}");
                    }
                    if let Some(want) = totals {
                        let stop = crate::support::stop_totals(&v);
                        let got: Vec<Value> = ["generated", "distinct", "queue", "depth"]
                            .iter()
                            .map(|k| stop[*k].clone())
                            .collect();
                        assert_eq!(got, want.map(Value::from), "{at}: {v}");
                    }
                }
            }
        }
    }
}

/// A duplicate SYMMETRY orbit or VIEW in the same level whose copy fails `C` is discarded by
/// TLC after keeping the representative; ordered replay must continue to the next level where
/// `x = 2` fails `B` before `x = 3` fails `A` (exit 12, trace `x = 0, 1, 2`, 4 generated, 3
/// distinct, 0 queued, depth 3)
#[test]
fn duplicate_orbit_and_view_do_not_cut_replay_short() {
    let orbit_tla = "---- MODULE DuplicateOrbit ----\n\
EXTENDS Naturals, TLC\n\
CONSTANTS S, a, b\n\
VARIABLE x, y\n\
Init == x = 0 /\\ y = a\n\
D1 == x = 0 /\\ x' = 1 /\\ y' = a\n\
D2 == x = 0 /\\ x' = 1 /\\ y' = b\n\
First == x = 1 /\\ x' = 2 /\\ y' = a\n\
Second == x = 1 /\\ x' = 3 /\\ y' = a\n\
A == x # 3\n\
B == x # 2\n\
C == x # 1 \\/ y = a\n\
V == x\n\
Sym == Permutations(S)\n\
Next == D1 \\/ D2 \\/ First \\/ Second\n\
====\n";
    let orbit_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANTS A B C\nCONSTANTS S = {a, b} a = a b = b\nSYMMETRY Sym\n";
    let view_tla = "---- MODULE DuplicateView ----\n\
EXTENDS Naturals, TLC\n\
VARIABLE x, y\n\
Init == x = 0 /\\ y = 0\n\
D1 == x = 0 /\\ x' = 1 /\\ y' = 0\n\
D2 == x = 0 /\\ x' = 1 /\\ y' = 1\n\
First == x = 1 /\\ x' = 2 /\\ y' = 0\n\
Second == x = 1 /\\ x' = 3 /\\ y' = 0\n\
A == x # 3\n\
B == x # 2\n\
C == x # 1 \\/ y = 0\n\
V == x\n\
Next == D1 \\/ D2 \\/ First \\/ Second\n\
====\n";
    let view_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANTS A B C\nVIEW V\n";
    let orbit_modes: [&[&str]; 4] = [
        &["--threads", "1"],
        &["--threads", "2"],
        &["--threads", "1", "--compact", "16", "--slots", "64"],
        &[
            "--threads",
            "1",
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill-ram",
            "0",
            "--spill",
            "SPILL",
        ],
    ];
    for b in BACKENDS {
        for mode in orbit_modes {
            for no_trace in [false, true] {
                let at = format!("DuplicateOrbit {b} {mode:?} no_trace={no_trace}");
                let dir = tempfile::tempdir().expect("a temp dir");
                let (p, c) = write_spec(dir.path(), "DuplicateOrbit", orbit_tla, orbit_cfg);
                let spill = dir.path().join("spill");
                let mut args = vec![
                    "check",
                    arg(&p),
                    arg(&c),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                for a in mode {
                    args.push(if *a == "SPILL" { arg(&spill) } else { a });
                }
                if no_trace {
                    args.push("--no-trace");
                }
                let out = run(&args);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(12), "{at}: {v}");
                assert_eq!(v["violation"]["property"], "B", "{at}: {v}");
                if !no_trace {
                    let xs: Vec<i64> = v["trace"]
                        .as_array()
                        .expect("a trace")
                        .iter()
                        .map(|s| s["vars"]["x"].as_i64().expect("x"))
                        .collect();
                    assert_eq!(xs, [0, 1, 2], "{at}: {v}");
                }
                let stop = crate::support::stop_totals(&v);
                let got: Vec<Value> = ["generated", "distinct", "queue", "depth"]
                    .iter()
                    .map(|k| stop[*k].clone())
                    .collect();
                assert_eq!(got, [4, 3, 0, 3].map(Value::from), "{at}: {v}");
            }
        }
        // VIEW is supported on the rustc CPU backend in exact mode
        if b == "rustc" {
            for threads in ["1", "2"] {
                for no_trace in [false, true] {
                    let at = format!("DuplicateView {b} threads={threads} no_trace={no_trace}");
                    let dir = tempfile::tempdir().expect("a temp dir");
                    let (p, c) = write_spec(dir.path(), "DuplicateView", view_tla, view_cfg);
                    let mut args = vec![
                        "check",
                        arg(&p),
                        arg(&c),
                        "--cpu",
                        "--cpu-backend",
                        b,
                        "--threads",
                        threads,
                        "--json",
                    ];
                    if no_trace {
                        args.push("--no-trace");
                    }
                    let out = run(&args);
                    let v = json(&out);
                    assert_eq!(out.status.code(), Some(12), "{at}: {v}");
                    assert_eq!(v["violation"]["property"], "B", "{at}: {v}");
                    if !no_trace {
                        let xs: Vec<i64> = v["trace"]
                            .as_array()
                            .expect("a trace")
                            .iter()
                            .map(|s| s["vars"]["x"].as_i64().expect("x"))
                            .collect();
                        assert_eq!(xs, [0, 1, 2], "{at}: {v}");
                    }
                    let stop = crate::support::stop_totals(&v);
                    let got: Vec<Value> = ["generated", "distinct", "queue", "depth"]
                        .iter()
                        .map(|k| stop[*k].clone())
                        .collect();
                    assert_eq!(got, [4, 3, 0, 3].map(Value::from), "{at}: {v}");
                }
            }
        }
    }
}

/// An ordinary pruned successor that passes checks before a kept failing successor must still
/// be counted in the closing generated total on both JIT and rustc across exact, compact and
/// spill (TLC: exit 12, trace `x = 0, 2`, 3 generated, 2 distinct, 0 queued, depth 2)
#[test]
fn pruned_successor_before_kept_failure_counts_as_generated() {
    let tla = "---- MODULE PruneBeforeKept ----\n\
EXTENDS Naturals, TLC\n\
VARIABLE x\n\
Init == x = 0\n\
Prune == x' = 1\n\
Bad == x' = 2\n\
Keep == x # 1\n\
Inv == x # 2\n\
Next == Prune \\/ Bad\n\
====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\nCONSTRAINT Keep\n";
    let modes: [&[&str]; 3] = [
        &[],
        &["--compact", "16", "--slots", "64"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill-ram",
            "0",
            "--spill",
            "SPILL",
        ],
    ];
    for b in BACKENDS {
        for mode in modes {
            for no_trace in [false, true] {
                let at = format!("PruneBeforeKept {b} {mode:?} no_trace={no_trace}");
                let dir = tempfile::tempdir().expect("a temp dir");
                let (p, c) = write_spec(dir.path(), "PruneBeforeKept", tla, cfg);
                let spill = dir.path().join("spill");
                let mut args = vec![
                    "check",
                    arg(&p),
                    arg(&c),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                for a in mode {
                    args.push(if *a == "SPILL" { arg(&spill) } else { a });
                }
                if no_trace {
                    args.push("--no-trace");
                }
                let out = run(&args);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(12), "{at}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                if !no_trace {
                    let xs: Vec<i64> = v["trace"]
                        .as_array()
                        .expect("a trace")
                        .iter()
                        .map(|s| s["vars"]["x"].as_i64().expect("x"))
                        .collect();
                    assert_eq!(xs, [0, 2], "{at}: {v}");
                }
                let stop = crate::support::stop_totals(&v);
                let got: Vec<Value> = ["generated", "distinct", "queue", "depth"]
                    .iter()
                    .map(|k| stop[*k].clone())
                    .collect();
                assert_eq!(got, [3, 2, 0, 2].map(Value::from), "{at}: {v}");
            }
        }
    }
}

/// When the first action of Next raises Assert before a second action that fails an invariant,
/// TLC exits 14 with 1 generated, 1 distinct, 0 queued, depth 1 (in both `check` and `tlc`)
#[test]
fn earliest_next_fault_reports_tlc_stop_totals() {
    let tla = "---- MODULE EarlyFault ----\n\
EXTENDS Naturals, TLC\n\
VARIABLE x\n\
Init == x = 0\n\
Early == x = 0 /\\ Assert(FALSE, \"early\") /\\ x' = 1\n\
Bad == x = 0 /\\ x' = 2\n\
Inv == x # 2\n\
Next == Early \\/ Bad\n\
====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";
    let modes: [&[&str]; 3] = [
        &[],
        &["--compact", "16", "--slots", "64"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill-ram",
            "0",
            "--spill",
            "SPILL",
        ],
    ];
    for b in BACKENDS {
        for mode in modes {
            for no_trace in [false, true] {
                let at = format!("EarlyFault {b} {mode:?} no_trace={no_trace}");
                let dir = tempfile::tempdir().expect("a temp dir");
                let (p, c) = write_spec(dir.path(), "EarlyFault", tla, cfg);
                let spill = dir.path().join("spill");
                let mut args = vec![
                    "check",
                    arg(&p),
                    arg(&c),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                for a in mode {
                    args.push(if *a == "SPILL" { arg(&spill) } else { a });
                }
                if no_trace {
                    args.push("--no-trace");
                }
                let out = run(&args);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(14), "{at}: {v}");
                let stop = crate::support::stop_totals(&v);
                let got: Vec<Value> = ["generated", "distinct", "queue", "depth"]
                    .iter()
                    .map(|k| stop[*k].clone())
                    .collect();
                assert_eq!(got, [1, 1, 0, 1].map(Value::from), "{at}: {v}");
            }
        }
        let dir = tempfile::tempdir().expect("a temp dir");
        write_spec(dir.path(), "EarlyFault", tla, cfg);
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-config", "EarlyFault.cfg", "EarlyFault"])
            .env("WARPSPEC_GEN", generator())
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CPU_BACKEND", cpu_backend(b))
            .current_dir(dir.path())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(14), "{b}: {text}");
        assert!(
            text.contains("1 states generated, 1 distinct states found, 0 states left on queue."),
            "{b}: {text}"
        );
        assert!(
            text.contains("The depth of the complete state graph search is 1."),
            "{b}: {text}"
        );
    }
}
