#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, warpspec};
use serde_json::{Value, json};
use std::{fs, path::Path};

const CPU: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", AUTO_COLD, "jit", "rustc"],
    fast: &["interp", AUTO_COLD, "jit"],
};

fn check(dir: &Path, body: &str, cfg: &str, backend: &str, exit: i32) -> Value {
    fs::write(
        dir.join("M.tla"),
        format!("---- MODULE M ----\n{body}\n====\n"),
    )
    .unwrap();
    fs::write(
        dir.join("M.cfg"),
        format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"),
    )
    .unwrap();
    let out = warpspec(&[
        "check",
        "M.tla",
        "M.cfg",
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ])
    .current_dir(dir)
    .env("WARPSPEC_CACHE_DIR", harness::cache_dir())
    .output()
    .unwrap();
    let v = json(&out);
    assert_eq!(out.status.code(), Some(exit), "{backend} {body}: {v}");
    assert_eq!(v["exit_code"], exit, "{backend}: {v}");
    if exit == 1 {
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        for k in ["stats", "compiled_bfs", "stopped_bfs", "trace", "violation"] {
            assert!(v[k].is_null(), "{k}: {v}");
        }
    }
    v
}

fn invariant(expr: &str, f: &str, backend: &str, exit: i32) {
    let body = format!(
        r"EXTENDS Integers, TLC, FiniteSets
VARIABLE x
F == {f}
Init == x = 0
Next == UNCHANGED x
Inv == x # 0 \/ ({expr})"
    );
    let dir = tempfile::tempdir().unwrap();
    let v = check(dir.path(), &body, "INVARIANT Inv", backend, exit);
    match exit {
        0 => {
            assert_eq!(v["result"], "ok", "{v}");
            assert_eq!(counts(&v), (1, 2, 1), "{v}");
        }
        75 => initial_error(&v),
        1 => assert_eq!(v["error"]["kind"], "generation", "{v}"),
        _ => panic!("unexpected invariant exit: {exit}"),
    }
}

fn initial_error(v: &Value) {
    assert_eq!(v["error"]["kind"], "evaluation", "{v}");
    assert_eq!(counts(v), (1, 1, 1), "{v}");
    assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{v}");
    assert_eq!(v["trace"][0]["tla"], json!({"x":"0"}), "{v}");
}

const FILTER: &str = r"{<<a,b>> \in {F} : a = 1} = {F}";
const GRAPH: &str = r"[<<a,b>> \in {F} |-> a] = (F :> 1)";
const FUNCTION: &str = r"[i \in 1..2 |-> i]";

#[test]
fn enumerated_tuple_bounds_require_actual_tuples() {
    for expr in [
        FILTER,
        GRAPH,
        r"{a : <<a,b>> \in {F}} = {1}",
        r"\E <<a,b>> \in {F} : a = 1",
        r"\A <<a,b>> \in {F} : a = 1",
    ] {
        for backend in CPU {
            invariant(expr, "<<1,2>>", backend, 0);
            let exit = if matches!(backend, "jit" | "rustc") {
                1
            } else {
                75
            };
            invariant(expr, FUNCTION, backend, exit);
            invariant(expr, r#"[i \in {"a","b"} |-> i]"#, backend, exit);
        }
    }
}

#[test]
fn conversion_and_arity_follow_the_binder() {
    for backend in CPU {
        invariant(r"[<<a,b>> \in {F} |-> a][F] = 1", FUNCTION, backend, 0);
        let choose = r"(CHOOSE <<a,b>> \in {F} : a = 1) = F";
        invariant(choose, FUNCTION, backend, 0);
        invariant(choose, "<<1,2,3>>", backend, 75);
        invariant(r"\A <<a,b>> \in {F} : a = 1", "<<1,2,3>>", backend, 75);
        for expr in [FILTER, GRAPH] {
            invariant(expr, "<<1>>", backend, 75);
        }
    }
    for backend in ["interp", AUTO_COLD] {
        for expr in [FILTER, GRAPH] {
            invariant(expr, "<<1,2,3>>", backend, 0);
        }
        invariant(
            r"{<<a,b>> \in [1..2 -> {1}] : a = 1} = {<<1,1>>}",
            "0",
            backend,
            0,
        );
    }
}

#[test]
fn decoded_domain_search_stops_at_the_first_failing_initial_state() {
    for tuples in [7, 8] {
        let mut bytes = vec![217, 128, 232, 152, 24 + tuples];
        let first = if tuples == 8 { 8 } else { 0 };
        for j in (first..24).chain(0..first) {
            bytes.extend([130, 162, 97, 97, j, 97, 98, 0, 0]);
        }
        for j in 1..=tuples {
            bytes.extend([130, 129, j, j]);
        }
        let data = bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(",");
        for key in ["<<1>>", "IF x = 0 THEN <<1>> ELSE <<2>>", "<<x+1>>"] {
            let body = format!(
                r"EXTENDS Naturals, CBOR
VARIABLE x
Init == x \in {{0,1}}
Next == UNCHANGED x
Inv == x # 0 \/ FromCBOR(<<{data}>>)[{key}] = 1"
            );
            for backend in ["interp", AUTO_COLD] {
                let dir = tempfile::tempdir().unwrap();
                let v = check(
                    dir.path(),
                    &body,
                    "INVARIANT Inv",
                    backend,
                    if tuples == 7 { 0 } else { 75 },
                );
                if tuples == 7 {
                    assert_eq!(counts(&v), (2, 4, 1), "{v}");
                } else {
                    initial_error(&v);
                }
            }
        }
    }
}

#[test]
fn difference_lists_the_left_operand_and_tests_the_right() {
    for backend in ["interp", AUTO_COLD] {
        for (expr, exit) in [
            (r"Cardinality((SUBSET {0}) \ {{}}) = 1", 0),
            (r"Cardinality(((SUBSET {0}) \ {{}}) \X {1}) = 1", 0),
            (r"Cardinality((SUBSET {0}) \ SUBSET Nat) = 0", 0),
            (r"Cardinality((SUBSET {0}) \ ({0} \X {0})) = 1", 75),
        ] {
            invariant(expr, "0", backend, exit);
        }
    }
}

#[test]
fn only_reached_lazy_factors_raise_during_admission() {
    let cap = r"((SUBSET {0}) \cap ({0} \X {0}))";
    let diff = r"((SUBSET {0}) \ ({0} \X {0}))";
    let product = format!(r"{{1}} \X {cap}");
    let difference_product = format!(r"{{1}} \X {diff}");
    let empty = format!(r"{{}} \X {cap}");
    for (set, keep, cfg, exit, distinct) in [
        (diff, "x' = 1", "ACTION_CONSTRAINT Keep", 75, 1),
        (diff, "x = 0", "CONSTRAINT Keep", 0, 1),
        (cap, "TRUE", "", 75, 1),
        (&product, "TRUE", "", 75, 1),
        (&difference_product, "TRUE", "", 75, 1),
        (&product, "x = 0", "CONSTRAINT Keep", 0, 1),
        (&empty, "TRUE", "", 0, 2),
        (cap, r"y = {} /\ x = 0", "CONSTRAINT Keep", 75, 1),
        (cap, "x = 0", "CONSTRAINT Keep\nINVARIANT Inv", 12, 1),
    ] {
        let body = format!(
            r"EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = {{}}
Next == x = 0 /\ x' = 1 /\ y' = {set}
Keep == {keep}
Inv == x = 0"
        );
        for backend in ["interp", AUTO_COLD] {
            let dir = tempfile::tempdir().unwrap();
            let v = check(dir.path(), &body, cfg, backend, exit);
            assert_eq!(counts(&v), (distinct, 2, distinct), "{v}");
            if exit == 0 {
                assert_eq!(v["result"], "ok", "{v}");
            } else {
                if exit == 75 {
                    assert_eq!(v["error"]["kind"], "next_evaluation", "{v}");
                } else {
                    assert_eq!(v["violation"]["property"], "Inv", "{v}");
                    assert_eq!(v["trace_rebuild"], "null_successor", "{v}");
                }
                assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{v}");
                assert_eq!(v["trace"][0]["tla"], json!({"x":"0","y":"{}"}), "{v}");
            }
        }
    }
}

#[cfg(unix)]
#[test]
fn startup_processes_run_in_assumptions_but_not_substitutions_or_init() {
    for (prep, init, cfg, exit, writes) in [
        ("Run", "x = C", "CONSTANT C <- Prep", 1, false),
        ("Run", "x = 0", "CONSTANT C <- Prep", 1, false),
        ("Run", "x = Prep", "CONSTANT C = 1", 1, false),
        (
            r#"IF FALSE THEN Run ELSE "idle""#,
            "x = C",
            "CONSTANT C <- Prep",
            0,
            false,
        ),
        ("Run", "x = 0", "CONSTANT C = 1", 0, true),
    ] {
        let assume = if writes { r#"ASSUME Prep # """# } else { "" };
        let body = format!(
            r#"EXTENDS Naturals, TLC, IOUtils
CONSTANT C
VARIABLE x
Run == IOExec(<<"/bin/sh", "-c", "echo ran >> marker; echo done">>).stdout
Prep == {prep}
{assume}
Init == {init}
Next == x' = x"#
        );
        for backend in ["interp", AUTO_COLD] {
            let dir = tempfile::tempdir().unwrap();
            let v = check(dir.path(), &body, cfg, backend, exit);
            let marker = dir.path().join("marker");
            if writes {
                assert_eq!(fs::read_to_string(marker).unwrap(), "ran\n");
            } else {
                assert!(!marker.exists(), "{v}");
            }
            if exit == 0 {
                assert_eq!(counts(&v), (1, 2, 1), "{v}");
            } else {
                let kind = if init == "x = Prep" && backend == "interp" {
                    "runner"
                } else {
                    "generation"
                };
                assert_eq!(v["error"]["kind"], kind, "{v}");
                assert_eq!(v["prints"], json!([]), "{v}");
            }
        }
    }
}
