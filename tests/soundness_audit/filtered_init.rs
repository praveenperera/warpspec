//! An Init that ranges over a filter of a large record set, as `can \in {c \in Can : P(c)}`
//! does over the 9,006,001 cans of `CoffeeCan3000Beans`. The generator keeps the members the
//! filter keeps as one Init branch, filtered once, where it used to walk the record set again
//! for each enumeration of Init and fork a branch per member. Its initial states must still be
//! TLC's, in TLC's order: the counts of a passing check, with or without a CONSTRAINT, the
//! first initial state an invariant fails on, and, where the predicate raises an error on a
//! later member, the invariant TLC reports on an earlier initial state or else TLC's error
//! evaluating Init
//!
//! Each verdict is TLC 2026.12.01's (`-workers 1`)

use std::path::Path;

use serde_json::{Value, json};

use crate::evaluation_order::{Decline, assert_declined, forces_compiled};
use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// 301 * 301 cans, of which the 45,150 holding 1 to 300 beans are initial states
const FILTERED_INIT_TLA: &str = "---- MODULE FilteredInit ----
EXTENDS Naturals
CONSTANT N
VARIABLE can
Can == [black : 0..N, white : 0..N]
Init == can \\in {c \\in Can : c.black + c.white \\in 1..N}
Count == can.black + can.white
Next == \\/ /\\ Count > 1 /\\ can.black >= 1 /\\ can' = [can EXCEPT !.black = @ - 1]
        \\/ /\\ Count > 1 /\\ can.white >= 2 /\\ can' = [can EXCEPT !.black = @ + 1, !.white = @ - 2]
        \\/ /\\ Count = 1 /\\ UNCHANGED can
TypeOK == can \\in Can
Small == Count < 5
Keep == can.black # 1
====
";

/// The filter keeps `white < 3` until the first can with 2 black beans, where its predicate
/// divides by zero
const FILTERED_INIT_ERROR_TLA: &str = "---- MODULE FilteredInitError ----
EXTENDS Naturals
CONSTANT N
VARIABLE can
Can == [black : 0..N, white : 0..N]
Init == can \\in {c \\in Can : IF c.black = 2 THEN 1 \\div (c.white - c.white) = 0 ELSE c.white < 3}
Next == UNCHANGED can
Inv == can.white # 1
====
";

/// The storage modes a check runs in: exact, `--compact` with room for every state, and
/// `--spill`, spilling everything past its first flush
fn storage(spill: &str) -> [Vec<&str>; 3] {
    [
        vec![],
        vec!["--compact", "2^14", "--skip-liveness"],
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

/// The exit code and report of `warpspec check --json` on one worker under `backend` with
/// `extra`, from an empty spill directory
fn check(
    dir: &Path,
    (name, tla): (&str, &str),
    cfg: &str,
    backend: &str,
    extra: &[&str],
) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let _ = std::fs::remove_dir_all(dir.join("spill"));
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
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

/// Each state's `can` along the report's trace
fn trace_cans(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .map(|t| t.iter().map(|s| s["vars"]["can"].clone()).collect())
        .unwrap_or_default()
}

#[test]
fn a_filtered_record_set_init_counts_what_tlc_counts() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    for (cfg, want, bounded) in [
        // TLC: 45,450 distinct of 135,451 generated, depth 1
        (
            "CONSTANT N = 300\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            (45_450, 135_451, 1),
            false,
        ),
        // TLC: 45,150 distinct of 134,853 generated, depth 1, the CONSTRAINT pruning the
        // successors with one black bean
        (
            "CONSTANT N = 300\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTRAINT Keep\n",
            (45_150, 134_853, 1),
            true,
        ),
    ] {
        for backend in BACKENDS {
            for mode in storage(arg(&spill)) {
                let at = format!("{backend} {mode:?} {cfg:?}");
                let (code, v) = check(
                    dir.path(),
                    ("FilteredInit", FILTERED_INIT_TLA),
                    cfg,
                    backend,
                    &mode,
                );
                if bounded && (forces_compiled(backend) || !mode.is_empty()) {
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert_eq!(v["error"]["kind"], "capacity", "{at}: {v}");
                    assert_eq!(
                        v["error"]["message"], "an assignment's members of 45450 is too large",
                        "{at}: {v}"
                    );
                    for part in ["stats", "compiled_bfs", "stopped_bfs", "violation", "trace"] {
                        assert!(v[part].is_null(), "{at}: {part}: {v}");
                    }
                } else {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    assert_eq!(v["violation"], Value::Null, "{at}: {v}");
                    assert_eq!(counts(&v), want, "{at}: {v}");
                    assert!(v["trace"].is_null(), "{at}: {v}");
                }
            }
        }
    }
}

#[test]
fn a_filtered_record_set_init_fails_on_the_first_state_tlc_lists() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    for backend in BACKENDS {
        for mode in storage(arg(&spill)) {
            let at = format!("{backend} {mode:?}");
            let (code, v) = check(
                dir.path(),
                ("FilteredInit", FILTERED_INIT_TLA),
                "CONSTANT N = 300\nINIT Init\nNEXT Next\nINVARIANT TypeOK Small\n",
                backend,
                &mode,
            );
            // TLC: Small is violated by the initial state [black |-> 0, white |-> 5]
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"], json!({"property": "Small"}), "{at}: {v}");
            assert_eq!(
                trace_cans(&v),
                [json!({"black": 0, "white": 5})],
                "{at}: {v}"
            );
        }
    }
}

#[test]
fn a_filter_predicate_error_on_a_later_member_stops_where_tlc_stops() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let why =
        Decline::Generation("unsupported feature: a large initial filter with non-scalar work");
    for (cfg, check_inv) in [
        (
            "CONSTANT N = 300\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            true,
        ),
        (
            "CONSTANT N = 300\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            false,
        ),
    ] {
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(
                dir.path(),
                ("FilteredInitError", FILTERED_INIT_ERROR_TLA),
                cfg,
                backend,
                &[],
            );
            let at = format!("{backend} {cfg:?}");
            if forces_compiled(backend) {
                assert_declined(&at, code, &v, why);
            } else if check_inv {
                // TLC checks Inv before the filter visits the member that raises the error.
                assert_eq!(code, Some(12), "{at}: {v}");
                assert_eq!(v["violation"], json!({"property": "Inv"}), "{at}: {v}");
                assert_eq!(
                    trace_cans(&v),
                    [json!({"black": 0, "white": 1})],
                    "{at}: {v}"
                );
                for totals in ["stats", "compiled_bfs", "stopped_bfs"] {
                    assert!(v[totals].is_null(), "{at}: {totals}: {v}");
                }
            } else {
                assert_eq!(code, Some(75), "{at}: {v}");
                assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
                assert_eq!(counts(&v), (6, 6, 1), "{at}: {v}");
                assert!(v["trace"].is_null(), "{at}: {v}");
            }
        }
    }
}
