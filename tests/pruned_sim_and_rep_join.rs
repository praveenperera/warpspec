#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};
use serde_json::Value;
use std::{fs, path::Path};

const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &[AUTO_COLD, "jit", "rustc", "interp"],
    fast: &[AUTO_COLD, "jit", "interp"],
};

fn check(spec: &Path, backend: &str, extra: &[&str], exit: i32) -> Value {
    let mut args = vec![
        "check",
        spec.to_str().unwrap(),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend_from_slice(extra);
    let output = run(&args);
    let v = json(&output);
    assert_eq!(output.status.code(), Some(exit), "{args:?}: {v}");
    assert_eq!(v["exit_code"], exit, "{v}");
    if backend != AUTO_COLD {
        assert_eq!(v["cpu_backend"], backend, "{v}");
    }
    v
}

#[test]
fn simulation_checks_the_invariant_before_pruning() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("LaterPrunedErr.tla");
    fs::write(
        &spec,
        r#"---- MODULE LaterPrunedErr ----
EXTENDS Integers, TLC, FiniteSets
VARIABLES x, y
Init == x = 0 /\ y = {}
Next == x' = x + 1 /\ y' = {}
Inv == x < 3 \/ 1 \in ({0} \X {0})
Keep == x < 3
====
"#,
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\nCONSTRAINT Keep\n",
    )
    .unwrap();
    for backend in BACKENDS {
        for (mode, threads, replay) in [
            ("--simulate", "1", None),
            ("--simulate", "4", Some("7")),
            ("--generate", "1", None),
        ] {
            let mut args = vec![mode, "--seed", "1", "--threads", threads];
            if let Some(id) = replay {
                args.extend(["--replay", id]);
            }
            let v = check(&spec, backend, &args, 76);
            assert_eq!(v["result"], "error", "{v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{v}");
            let sim = &v["simulation"];
            assert_eq!(sim["init_generated"], 1, "{v}");
            assert_eq!(sim["init"], 1, "{v}");
            assert_eq!(sim["states_generated"], 4, "{v}");
            assert_eq!(sim["traces_completed"], 0, "{v}");
            assert_eq!(
                sim["failing_trace"],
                if replay.is_some() { 7 } else { 0 },
                "{v}"
            );
            let trace = v["trace"].as_array().unwrap();
            assert_eq!(trace.len(), 4);
            for (i, state) in trace.iter().enumerate() {
                assert_eq!(state["tla"]["x"], i.to_string(), "{v}");
                assert_eq!(state["tla"]["y"], "{}", "{v}");
                assert_eq!(state["pruned"].as_bool().unwrap_or(false), i == 3, "{v}");
                if i > 0 {
                    assert_eq!(state["action"], "Next", "{v}");
                }
            }
        }
    }
}

#[test]
fn empty_sets_join_in_records_and_functions_in_both_orders() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("EmptyJoins.tla");
    fs::write(
        &spec,
        r#"---- MODULE EmptyJoins ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
A == [n |-> x, v |-> {}]
B == [n |-> x, v |-> {x = 0}]
C == [n |-> x, v |-> {x}]
F == [i \in 0..x |-> {}]
G == [i \in 0..x |-> {i = x}]
Inv == A # B /\ B # A /\ A # C /\ C # A /\ F # G /\ G # F
====
"#,
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in BACKENDS {
        let v = check(&spec, backend, &[], 0);
        assert_eq!(v["result"], "ok", "{v}");
        assert_eq!(counts(&v), (3, 3, 3));
        assert!(v["trace"].is_null() && v["error"].is_null(), "{v}");
    }
}
