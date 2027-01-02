//! Constant predicates selected by the cfg and startup values reached by the search.

#[path = "support/harness.rs"]
mod harness;

use harness::{counts, json, warpspec};
use serde_json::{Value, json};

fn check(body: &str, cfg: &str, backend: &str, code: i32) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("M.tla");
    std::fs::write(
        &spec,
        format!("---- MODULE M ----\nEXTENDS Naturals, FiniteSets, Sequences, TLC\n{body}\n====\n"),
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{cfg}\n"),
    )
    .unwrap();
    let out = warpspec(&[
        "check",
        "--cpu",
        "--threads",
        "1",
        "--cpu-backend",
        backend,
        "--json",
    ])
    .arg(spec)
    .output()
    .unwrap();
    let report = json(&out);
    assert_eq!(out.status.code(), Some(code), "{report}");
    assert_eq!(report["exit_code"], code, "{report}");
    report
}

fn invariant(expr: &str, cfg: &str, code: i32) -> Value {
    let body = format!(
        r#"VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
S == 1..8
Placeholder == TRUE
Inv == {expr}"#
    );
    let report = check(&body, cfg, "interp", code);
    assert_eq!(report["cpu_backend"], "interp", "{report}");
    report
}

const REPLACED: &str = "CONSTANT Placeholder <- Inv\nINVARIANT Placeholder";

#[test]
fn constant_invariants_keep_startup_and_per_state_prints() {
    for (expr, cfg, prints) in [
        (
            r"Cardinality({k \in S : k + 1 > 1}) = 8",
            REPLACED,
            json!([]),
        ),
        (r#"PrintT("tick")"#, "INVARIANT Inv", json!([r#""tick""#])),
        (r#"PrintT("tick")"#, REPLACED, json!(vec![r#""tick""#; 4])),
        (
            r"TLCSet(1, 2) /\ PrintT(TLCGet(1))",
            "INVARIANT Inv",
            json!(["2", "2", "2"]),
        ),
    ] {
        let v = invariant(expr, cfg, 0);
        assert_eq!(v["result"], "ok", "{v}");
        assert_eq!(counts(&v), (3, 4, 3), "{v}");
        assert_eq!(v["prints"], prints, "{v}");
    }
}

#[test]
fn constant_error_is_reported_on_the_initial_state() {
    let v = invariant("1 % 0 = 1", "INVARIANT Inv", 75);
    assert_eq!(v["result"], "error", "{v}");
    assert_eq!(v["error"]["kind"], "evaluation");
    assert_eq!(v["error"]["invariant"], "Inv");
    assert_eq!(
        v["stopped_bfs"],
        json!({"generated":1,"distinct":1,"depth":1,"queue":1,"init":null})
    );
}

#[test]
fn only_reached_lazy_startup_values_prevent_compilation() {
    let model = r"VARIABLE n
Init == n = 0
Next == n' = (n + 1) % 5
D == {0,1} \X {0,1}
K == <<n % 2, 1>>
F == [x0 \in {0,1}, x1 \in {0,1} |-> x0 + n]
G == [k \in D |-> k[1] + 1]
H == IF n % 2 = 0 THEN F ELSE G
U == [H EXCEPT ![K] = @ + 1]
Safe == F[n % 2, 1] = n + (n % 2)
UsesG == G[K] = (n % 2) + 1
UsesH == H[K] \in 0..5";
    for invariant in ["INVARIANT Safe", "INVARIANT UsesG"] {
        let compiled = check(model, invariant, "jit", 0);
        assert_eq!(compiled["cpu_backend"], "jit", "{compiled}");
        assert_eq!(compiled["result"], "ok", "{compiled}");
        assert_eq!(counts(&compiled), (5, 6, 5), "{compiled}");
    }

    let stopped = check(model, "INVARIANT UsesH", "jit", 1);
    assert_eq!(stopped["result"], "stopped", "{stopped}");
    assert_eq!(stopped["error"]["kind"], "generation");
    assert_eq!(stopped["error"]["reason"], "unsupported");
    for field in [
        "stats",
        "stopped_bfs",
        "compiled_bfs",
        "violation",
        "trace",
        "runner",
    ] {
        assert!(stopped[field].is_null(), "{stopped}");
    }
    let fallback = check(model, "INVARIANT UsesH", "auto", 0);
    assert_eq!(fallback["cpu_backend"], "interp", "{fallback}");
    assert_eq!(fallback["result"], "ok");
    assert_eq!(counts(&fallback), (5, 6, 5));
}
