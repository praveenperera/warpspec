//! What TLC does with the cfg's PROPERTIES before it computes any state. Setting up the
//! liveness checks (`Liveness.astToLive`) evaluates each constant part of a temporal formula
//! once, so a false Assert there stops TLC with exit 255 and no state, never an invariant
//! violation or a deadlock the search would meet first. Sorting the conjuncts by level
//! (`processConfigProps`) unfolds a call first, so a call that is a state predicate is named
//! by the operator called

use std::path::Path;
use std::process::Command;

use serde_json::json;

use crate::harness::{cache_dir, generator, json, run, stdout};
use crate::support::{BACKENDS, arg, write_spec};

/// The specs whose PROPERTY holds a false constant Assert, and TLC 2.19's answer for each:
/// exit 255 with "The first argument of Assert evaluated to FALSE" before any state. Without
/// it the search would stop on Inv at x = 2 (exit 12), on the deadlock at x = 1 (exit 11), or
/// pass
const SETUP: [(&str, &str); 3] = [
    (
        "SourceBadThenInv",
        r#"---- MODULE SourceBadThenInv ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Goal == <>[](x # 1 \/ Assert(FALSE,"expanded"))
Inv == x # 2
====
"#,
    ),
    (
        "ImplicitDeadlock",
        r#"---- MODULE ImplicitDeadlock ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Goal == <>[](x # 1 \/ Assert(FALSE,"deadlock atom"))
Inv == TRUE
====
"#,
    ),
    (
        "StartupAtomPass",
        r#"---- MODULE StartupAtomPass ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Goal == <>[](x # 1 \/ Assert(FALSE,"constant atom at startup"))
Inv == TRUE
====
"#,
    ),
];

const SETUP_CFG: &str = "INIT Init\nNEXT Next\nPROPERTY Goal\nINVARIANT Inv\n";

/// TLC stops each with exit 255 as it sets up the liveness checks, on both CPU backends, in
/// memory and with the liveness graph spilled, with no trace and no search
#[test]
fn a_false_constant_in_a_property_stops_before_the_search() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS {
        for (name, tla) in SETUP {
            let (p, f) = write_spec(dir.path(), name, tla, SETUP_CFG);
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                let mut args = vec![
                    "check",
                    arg(&p),
                    arg(&f),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{name} {b} {extra:?}: {v}");
                assert_eq!(out.status.code(), Some(255), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert_eq!(v["error"]["kind"], "temporal_evaluation", "{at}");
                assert_eq!(v["error"]["property"], "Goal", "{at}");
                assert!(v["violation"].is_null(), "{at}");
                assert!(v["trace"].as_array().is_none_or(Vec::is_empty), "{at}");
                assert!(v["runner"]["stopped_bfs"].is_null(), "{at}");
            }
        }
    }
}

/// `Drop(a, b) == a` called with a state predicate is that predicate, which TLC checks on
/// the initial states as `Drop` (exit 13, "Property Drop is violated by the initial state",
/// x = 0)
const NAMED: &str = r"---- MODULE BareGuardArgs ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Drop(a,b) == a
Property == Drop(x = 1, x' = 0)
====
";

const NAMED_CFG: &str = "INIT Init\nNEXT Next\nPROPERTY Property\n";

/// `warpspec tlc` on `name` in `dir`, on `backend`
fn tlc(dir: &Path, name: &str, backend: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["tlc", "-workers", "1", name])
        .env("WARPSPEC_GEN", generator())
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_CPU_BACKEND", crate::harness::cpu_backend(backend))
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(dir)
        .output()
        .expect("run warpspec tlc")
}

/// TLC names the property `Drop`, in `check --json` in memory and spilled and as
/// `warpspec tlc`, on both CPU backends
#[test]
fn a_property_call_is_named_by_the_operator_it_unfolds_to() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let (p, f) = write_spec(dir.path(), "BareGuardArgs", NAMED, NAMED_CFG);
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
            let mut args = vec![
                "check",
                arg(&p),
                arg(&f),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ];
            args.extend(extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("{b} {extra:?}: {v}");
            assert_eq!(out.status.code(), Some(13), "{at}");
            assert_eq!(v["violation"]["kind"], "initial", "{at}");
            assert_eq!(v["violation"]["property"], "Drop", "{at}");
            let trace: Vec<_> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {at}"))
                .iter()
                .map(|s| s["vars"].clone())
                .collect();
            assert_eq!(trace, [json!({"x": 0})], "{at}");
        }
        let out = tlc(dir.path(), "BareGuardArgs", b);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(13), "{b}: {text}");
        assert!(
            text.contains("Error: Property Drop is violated by the initial state:\nx = 0\n"),
            "{b}: {text}"
        );
    }
}
