//! Init's states in TLC's order. TLC checks each initial state as Init lists it, kept or
//! pruned by the CONSTRAINT, stops on the first that fails, and never checks one whose
//! fingerprint an earlier one has under a SYMMETRY or VIEW. A search that checks Init as a
//! batch ranked its failures by invariant code instead, and compact and spill checks
//! checked every state Init lists:
//! - `SymInitOrder`: `--compact` and `--spill` failed `x = b`, which symmetry folds into
//!   `x = a` (exit 12), where TLC passes
//! - `InitFaultRank`, `InitConstraint`: a pruned `x = 2` failing `A` stood ahead of the kept
//!   `x = 0` that fails `B` first in Init's order
//! - `GpuInitEvalFirst`: the batch reported `A` on `x = 2` instead of `B`'s evaluation error
//!   on `x = 0`
//! - `ViewQueueFailure`: one worker under a VIEW reported `A` on `x = 2`, met later in the
//!   level than `x = 1`, which fails `B` first in TLC's order
//!
//! Each verdict is TLC 2026.12.01's

use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

const SYM_INIT_ORDER_TLA: &str = "---- MODULE SymInitOrder ----
EXTENDS TLC
CONSTANTS S, a
VARIABLE x
Init == x \\in S
Next == UNCHANGED x
Perm == Permutations(S)
Inv == x = a
====
";

const SYM_INIT_ORDER_CFG: &str = "CONSTANTS S = {a, b}
a = a
INIT Init
NEXT Next
INVARIANT Inv
SYMMETRY Perm
CHECK_DEADLOCK FALSE
";

/// `x = 2` fails `A` and the CONSTRAINT prunes it, `x = 0` fails to evaluate `B`
const INIT_FAULT_RANK_TLA: &str = "---- MODULE InitFaultRank ----
EXTENDS Naturals
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
A == x # 2
B == 1 \\div x >= 0
Keep == x # 2
V == x
====
";

/// `x = 2` fails `A` and the CONSTRAINT prunes it, `x = 0` fails `B`
const INIT_CONSTRAINT_TLA: &str = "---- MODULE InitConstraint ----
EXTENDS Naturals
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
Keep == x # 2
A == x # 2
B == x # 0
V == x
====
";

const PRUNED_VIEW_CFG: &str =
    "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT A B\nVIEW V\nCHECK_DEADLOCK FALSE\n";
const PRUNED_CFG: &str =
    "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT A B\nCHECK_DEADLOCK FALSE\n";
const KEPT_VIEW_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT A B\nVIEW V\nCHECK_DEADLOCK FALSE\n";
const KEPT_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT A B\nCHECK_DEADLOCK FALSE\n";

const VIEW_QUEUE_FAILURE_TLA: &str = "---- MODULE ViewQueueFailure ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Left == x = 0 /\\ x' = 1
Right == x = 0 /\\ x' = 2
Next == Left \\/ Right
V == x
A == x # 2
B == x # 1
====
";

/// The storage modes a check without a VIEW runs in: exact, `--compact` and `--spill`, the
/// last spilling everything past its first flush
fn storage(spill: &str) -> [Vec<&str>; 3] {
    [
        vec![],
        vec!["--compact", "16", "--skip-liveness"],
        vec![
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            spill,
            "--spill-ram",
            "0",
            "--skip-liveness",
        ],
    ]
}

/// Runs `warpspec check --json` on the CPU under `backend` with `extra`, from an empty spill
/// directory
fn check(tla: &str, cfg: &str, backend: &str, extra: &[&str], spill: &str) -> (Option<i32>, Value) {
    let _ = std::fs::remove_dir_all(spill);
    let mut args = vec![
        "check",
        tla,
        cfg,
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    let v = json(&out);
    (out.status.code(), v)
}

/// `write_spec` in `dir`'s subdirectory `sub`, so variants of one module keep its name
fn write_in(dir: &Path, sub: &str, name: &str, tla: &str, cfg: &str) -> (PathBuf, PathBuf) {
    let d = dir.join(sub);
    std::fs::create_dir_all(&d).expect("a spec directory");
    write_spec(&d, name, tla, cfg)
}

/// The values of `x` along the report's trace
fn trace_xs(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .map(|t| t.iter().map(|s| s["vars"]["x"].clone()).collect())
        .unwrap_or_default()
}

#[test]
fn an_initial_state_symmetry_discards_is_never_checked() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "SymInitOrder",
        SYM_INIT_ORDER_TLA,
        SYM_INIT_ORDER_CFG,
    );
    let spill = dir.path().join("spill");
    for backend in BACKENDS {
        for mode in storage(arg(&spill)) {
            let at = format!("{backend} {mode:?}");
            let (code, v) = check(arg(&tla), arg(&cfg), backend, &mode, arg(&spill));
            // TLC: 1 distinct of 3 generated, depth 1, no error
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["violation"], Value::Null, "{at}: {v}");
            assert_eq!(counts(&v), (1, 3, 1), "{at}: {v}");
        }
    }
}

#[test]
fn a_pruned_initial_state_fails_only_where_init_lists_it() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    for (name, tla) in [
        ("InitFaultRank", INIT_FAULT_RANK_TLA),
        ("InitConstraint", INIT_CONSTRAINT_TLA),
    ] {
        let (view_tla, view_cfg) = write_in(dir.path(), "view", name, tla, PRUNED_VIEW_CFG);
        let (plain_tla, plain_cfg) = write_in(dir.path(), "plain", name, tla, PRUNED_CFG);
        // a VIEW checks in exact storage only, as --compact refuses it
        let mut runs = vec![(&view_tla, &view_cfg, vec![])];
        runs.extend(storage(arg(&spill)).map(|m| (&plain_tla, &plain_cfg, m)));
        for backend in crate::gen_error_class::EVERY_BACKEND {
            for (tla, cfg, mode) in &runs {
                if backend == "interp" && !mode.is_empty() {
                    continue;
                }
                let at = format!("{name} {backend} {mode:?} {}", arg(cfg));
                let (code, v) = check(arg(tla), arg(cfg), backend, mode, arg(&spill));
                // TLC: B on the kept x = 0, which Init lists before the pruned x = 2 failing A
                if name == "InitFaultRank" {
                    assert_eq!(code, Some(75), "{at}: {v}");
                    assert_eq!(v["error"]["kind"], "evaluation", "{at}: {v}");
                    assert_eq!(v["error"]["invariant"], "B", "{at}: {v}");
                    assert_eq!(crate::harness::continued_counts(&v), (1, 1, 1), "{at}: {v}");
                    assert!(v["trace"].is_null(), "{at}: {v}");
                    assert_eq!(v["prints"], json!([]), "{at}: {v}");
                } else {
                    assert_eq!(code, Some(12), "{at}: {v}");
                    assert_eq!(v["violation"], json!({"property": "B"}), "{at}: {v}");
                    assert_eq!(trace_xs(&v), [json!(0)], "{at}: {v}");
                }
            }
        }
    }
}

#[test]
fn an_invariant_error_on_the_first_initial_state_stops_before_a_later_violation() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    let (view_tla, view_cfg) = write_in(
        dir.path(),
        "view",
        "InitFaultRank",
        INIT_FAULT_RANK_TLA,
        KEPT_VIEW_CFG,
    );
    let (plain_tla, plain_cfg) = write_in(
        dir.path(),
        "plain",
        "InitFaultRank",
        INIT_FAULT_RANK_TLA,
        KEPT_CFG,
    );
    let mut runs = vec![(&view_tla, &view_cfg, vec![])];
    runs.extend(storage(arg(&spill)).map(|m| (&plain_tla, &plain_cfg, m)));
    for backend in crate::gen_error_class::EVERY_BACKEND {
        for (tla, cfg, mode) in &runs {
            if backend == "interp" && !mode.is_empty() {
                continue;
            }
            let at = format!("{backend} {mode:?} {}", arg(cfg));
            let (code, v) = check(arg(tla), arg(cfg), backend, mode, arg(&spill));
            // TLC: B's evaluation error on x = 0, before A fails on x = 2
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["error"]["invariant"], "B", "{at}: {v}");
            assert_eq!(crate::harness::continued_counts(&v), (1, 1, 1), "{at}: {v}");
            assert!(v["trace"].is_null(), "{at}: {v}");
            assert_eq!(v["prints"], json!([]), "{at}: {v}");
        }
    }
}

#[test]
fn one_worker_under_a_view_stops_on_the_first_failure_in_tlc_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "ViewQueueFailure",
        VIEW_QUEUE_FAILURE_TLA,
        "INIT Init\nNEXT Next\nINVARIANT A B\nVIEW V\nCHECK_DEADLOCK FALSE\n",
    );
    let spill = dir.path().join("spill");
    for backend in BACKENDS {
        let (code, v) = check(
            arg(&tla),
            arg(&cfg),
            backend,
            &["--threads", "1"],
            arg(&spill),
        );
        // TLC -workers 1: B on x = 1, which Left reaches before Right reaches x = 2
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["violation"], json!({"property": "B"}), "{backend}: {v}");
        assert_eq!(trace_xs(&v), [json!(0), json!(1)], "{backend}: {v}");
    }
}
