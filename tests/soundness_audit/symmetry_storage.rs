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

#[test]
fn a_view_can_leave_a_stored_action_function_unbuilt() {
    use crate::gen_error_class::Answer;
    use crate::harness::AUTO_COLD;
    use crate::support::check;

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Guard {
        Ambiguous,
        Stored,
        Value,
    }

    let dir = tempfile::tempdir().unwrap();
    let cfg =
        "CONSTANTS p1 = p1 p2 = p2\nINIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
    let alternatives = r"TRUE \/ TRUE";
    for (name, view, body, kind) in [
        ("Hidden", Some("x"), alternatives, Guard::Ambiguous),
        ("Partial", Some("<<a, x>>"), alternatives, Guard::Ambiguous),
        ("ValueGuard", Some("x"), alternatives, Guard::Value),
        ("OnePath", Some("x"), "TRUE", Guard::Stored),
        ("FullKey", Some("<<x, f>>"), alternatives, Guard::Stored),
        ("FullState", None, alternatives, Guard::Stored),
    ] {
        let key = view.unwrap_or("x");
        let guard = if kind == Guard::Value {
            "f[{}] = TRUE"
        } else {
            "f[{}]"
        };
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS p1, p2
VARIABLES a, f, x
Perms == Permutations({{p1, p2}})
Init == a \in {{p1, p2}} /\ x = 0 /\ f = [S \in SUBSET {{1}} |-> {body}]
Next == x < 3 /\ {guard} /\ x' = x + 1 /\ UNCHANGED <<a, f>>
View == {key}
===="
        );
        let config = if view.is_some() {
            format!("{cfg}VIEW View\n")
        } else {
            cfg.to_owned()
        };
        let (tla, config) = write_spec(dir.path(), name, &tla, &config);
        for backend in ["jit", "rustc", AUTO_COLD, "interp"] {
            let compiled = matches!(backend, "jit" | "rustc");
            // the interpreter can only evaluate the stored guard as a value
            if !compiled && kind == Guard::Stored {
                continue;
            }
            for (compact, spill) in [(false, false), (true, false), (false, true), (true, true)] {
                if !compiled && (compact || spill) {
                    continue;
                }
                let mut options = Vec::new();
                if compact {
                    options.extend(["--compact", "16"].map(String::from));
                }
                if spill {
                    let path = dir.path().join(format!("{name}-{backend}-{compact}"));
                    options.extend(["--spill", arg(&path), "--spill-ram", "0"].map(String::from));
                }
                let (code, v) = check(&tla, &config, backend, &options);
                let at = format!("{name} {backend} {options:?}");
                if !(kind == Guard::Ambiguous || view.is_some() && compact) {
                    Answer::new(0, (4, 5, 4)).assert(&at, code, &v);
                    assert_eq!(v["stats"]["init_generated"], 2, "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    if compiled {
                        assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
                    }
                    continue;
                }
                // TLC generates eight states here and five after renaming a and f
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                if compiled {
                    assert_eq!(v["error"]["kind"], "generation", "{at}: {v}");
                    assert!(v["cpu_backend"].is_null(), "{at}: {v}");
                }
                for key in [
                    "stats",
                    "violation",
                    "trace",
                    "lasso_trace",
                    "compiled_bfs",
                    "stopped_bfs",
                ] {
                    assert!(v[key].is_null(), "{at}: {v}");
                }
                assert_eq!(v["prints"], serde_json::json!([]), "{at}: {v}");
            }
        }
    }
}
