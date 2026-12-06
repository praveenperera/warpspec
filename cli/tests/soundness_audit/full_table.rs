//! A fixed table that fills mid-level: every check after the fill comes later in TLC's order
//! than every check before it, so a failure found after the fill decides the level only where
//! none came before it, and an exact, compact or spilling search on one worker reports TLC's
//! first failure rather than the one a level with room would rank first

use std::path::Path;

use serde_json::Value;

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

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
