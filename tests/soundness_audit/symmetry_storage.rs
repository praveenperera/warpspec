//! Under a SYMMETRY with an invariant the permutation does not keep, the exact, `--compact`
//! and `--spill` searches give TLC's verdict, or stop on a full table, however tight the
//! table: a successor a full buffer dropped never makes a later copy of its orbit look new,
//! and a full buffer never hides a violation the search had kept

use std::path::Path;

use serde_json::Value;

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// Init's successors are 5 states of one shape, each breaking Inv. TLC (2026.11.28,
/// `-workers 1`): Inv is violated (exit 12) on the trace (i = 0, p = a), (i = 1, p = b)
const WIDE_INVALID: &str = "---- MODULE OrbitWideInvalid ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES i, p
TypeOK == i \\in 0..5 /\\ p \\in {a, b}
Init == i = 0 /\\ p = a
Next == i = 0 /\\ i' \\in 1..5 /\\ p' = b
Inv == p = a
Perms == Permutations({a, b})
====
";

/// (2, 3, b) is a SYMMETRY copy of (2, 3, a), which the first initial state reaches first, so
/// TLC never checks it and Inv, which it breaks, holds. TLC (2026.11.28, `-workers 1`): no
/// error, 5 distinct states, 6 generated, depth 2
const OVERFLOW_ORBIT: &str = "---- MODULE OverflowOrbit ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES q, i, p
TypeOK == /\\ q \\in 0..2 /\\ i \\in 0..3 /\\ p \\in {a, b}
Init == /\\ q \\in 0..1 /\\ i = 0 /\\ p = a
Wide == /\\ q = 0 /\\ q' = 2 /\\ i' \\in 1..3 /\\ p' = a
Copy == /\\ q = 1 /\\ q' = 2 /\\ i' = 3 /\\ p' = b
Next == Wide \\/ Copy
Inv == p = a
Perms == Permutations({a, b})
====
";

const CFG: &str = "CONSTANTS a = a\n          b = b\nINIT Init\nNEXT Next\nSYMMETRY Perms\nINVARIANT TypeOK\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// The table sizes each storage mode runs under: the default, and tables so small a level
/// overflows them
const SLOTS: [&[&str]; 3] = [&[], &["--slots", "4"], &["--slots", "2", "--threads", "1"]];

/// How a check may end
#[derive(Debug, PartialEq)]
enum End {
    Ok((u64, u64, u64)),
    Violates(String, Vec<Value>),
    Full,
}

fn end(code: Option<i32>, v: &Value) -> End {
    match (code, v["result"].as_str()) {
        (Some(0), Some("ok")) => End::Ok(counts(v)),
        (Some(12), Some("violation")) => End::Violates(
            v["violation"]["property"]
                .as_str()
                .expect("a property")
                .to_string(),
            v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {v}"))
                .iter()
                .map(|s| s["vars"].clone())
                .collect(),
        ),
        (Some(1), Some("stopped")) if v["error"]["kind"] == "capacity" => End::Full,
        _ => panic!("an unexpected end ({code:?}): {v}"),
    }
}

/// Every (backend, storage, slots) check of `tla`, with how it ended
fn checks(dir: &Path, name: &str, tla: &str) -> Vec<(String, End)> {
    let (spec, conf) = write_spec(dir, name, tla, CFG);
    let spill = dir.join("spill");
    let mut out = Vec::new();
    for b in BACKENDS {
        for (storage, flags) in [
            ("exact", vec![]),
            ("compact", vec!["--compact", "64"]),
            (
                "spill",
                vec![
                    "--compact",
                    "64",
                    "--spill",
                    arg(&spill),
                    "--spill-ram",
                    "0",
                ],
            ),
        ] {
            for slots in SLOTS {
                let _ = std::fs::remove_dir_all(&spill);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend_from_slice(&flags);
                args.extend_from_slice(slots);
                let o = run(&args);
                let v = json(&o);
                out.push((format!("{b} {storage} {slots:?}"), end(o.status.code(), &v)));
            }
        }
    }
    out
}

/// The exact and compact searches report TLC's violation and trace under every table size.
/// The spill tier may stop on a full table instead, as it cannot tell a dropped successor's
/// orbit from a new one, but it never passes
#[test]
fn a_full_table_hides_no_violation() {
    let dir = tempfile::tempdir().expect("temp dir");
    let want = End::Violates(
        "Inv".into(),
        vec![
            serde_json::json!({"i": 0, "p": "a"}),
            serde_json::json!({"i": 1, "p": "b"}),
        ],
    );
    for (what, got) in checks(dir.path(), "OrbitWideInvalid", WIDE_INVALID) {
        if what.contains("spill") && !what.ends_with("[]") {
            assert!(got == want || got == End::Full, "{what}: {got:?}");
        } else {
            assert_eq!(got, want, "{what}");
        }
    }
}

/// No storage mode takes the copy of a dropped successor for a new orbit and reports the
/// violation TLC never checks: each passes with TLC's counts or stops on the full table,
/// and the default table passes
#[test]
fn a_dropped_successor_makes_no_copy_look_new() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (what, got) in checks(dir.path(), "OverflowOrbit", OVERFLOW_ORBIT) {
        if what.ends_with("[]") {
            assert_eq!(got, End::Ok((5, 6, 2)), "{what}");
        } else {
            assert!(
                got == End::Ok((5, 6, 2)) || got == End::Full,
                "{what}: {got:?}"
            );
        }
    }
}
