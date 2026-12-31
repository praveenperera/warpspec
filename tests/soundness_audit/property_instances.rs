//! Property checks across substituted module boundaries, compared with single-worker TLC

use crate::harness::{closing, counts, json, run};
use crate::support::{BACKENDS, Tlc, arg, assert_report, write_spec};
use serde_json::{Value, json};

fn check(main: &str, base: &str, cfg: &str, code: i32, verify: impl Fn(&Value)) {
    check_each(main, base, cfg, |backend, exit, v| {
        assert_eq!(exit, Some(code), "{backend}: {v}");
        verify(&v);
    });
}

fn check_each(main: &str, base: &str, cfg: &str, verify: impl Fn(&str, Option<i32>, Value)) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("Base.tla"), base).unwrap();
    std::fs::write(
        dir.path().join("Vars.tla"),
        "---- MODULE Vars ----\nVARIABLE x\n====\n",
    )
    .unwrap();
    let (spec, cfg) = write_spec(dir.path(), "Main", main, cfg);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        verify(backend, out.status.code(), json(&out));
    }
}

#[test]
fn a_parameterized_call_under_substitution_stays_temporal() {
    check_each(
        r"---- MODULE Main ----
EXTENDS Naturals
VARIABLE s
I == INSTANCE Base
Init == s = 0
Next == IF s < 8 THEN s' = s + 1 ELSE s' = 0
RECURSIVE Good(_)
Good(n) == IF n = 5 THEN FALSE ELSE IF n = 0 THEN TRUE ELSE Good(n-1)
Prop == I!Double(Good, s)
Tautology == (s = s) ~> (s = s)
====",
        r"---- MODULE Base ----
VARIABLE s
Box(op(_), a) == [](op(a))
Double(op(_), a) == Box(op, a)
====",
        "INIT Init\nNEXT Next\nPROPERTY Prop\nPROPERTY Tautology\n",
        |backend, code, v| {
            // compiled liveness takes no operator as an atom's parameter
            if matches!(backend, "jit" | "rustc") {
                assert_report(backend, code, v, &Tlc::Unsupported);
                return;
            }
            assert_eq!(code, Some(12), "{backend}: {v}");
            assert_eq!(
                v["violation"],
                json!({"kind":"safety_temporal","property":"Prop"})
            );
            assert_eq!(counts(&v), (7, 7, 7));
            assert_eq!(closing(&v)["queue"], 1);
            let values: Vec<_> = v["trace"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| s["vars"]["s"].as_i64().unwrap())
                .collect();
            assert_eq!(values, [0, 1, 2, 3, 4, 5]);
        },
    );
}

#[test]
fn an_initial_predicate_keeps_its_source_name() {
    check(
        r"---- MODULE Main ----
VARIABLE x
I == INSTANCE Base WITH goal <- TRUE
Init == x = FALSE
Next == UNCHANGED x
Prop == I!Spec
====",
        r"---- MODULE Base ----
VARIABLE x
CONSTANT goal
Matches(a) == x = a
Start == Matches(goal)
Spec == Start /\ [][UNCHANGED x]_x
====",
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        13,
        |v| {
            assert_eq!(v["violation"], json!({"kind":"initial","property":"Start"}));
            // TLC closes with no counts
            for totals in ["stats", "stopped_bfs", "compiled_bfs"] {
                assert!(v[totals].is_null(), "{totals}: {v}");
            }
            assert_eq!(v["trace"][0]["vars"], json!({"x": false}));
        },
    );
}

#[test]
fn a_boxed_predicate_keeps_its_source_name() {
    check(
        r"---- MODULE Main ----
VARIABLE x
I == INSTANCE Base WITH goal <- TRUE
Init == x = FALSE
Next == UNCHANGED x
Prop == I!Spec
====",
        r"---- MODULE Base ----
VARIABLE x
CONSTANT goal
Matches(a) == x = a
Start == Matches(goal)
Spec == []Start
====",
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
        12,
        |v| {
            assert_eq!(v["violation"]["property"], "Start");
            assert_eq!(v["trace"][0]["vars"], json!({"x": false}));
            assert_eq!(v["trace"].as_array().unwrap().len(), 1);
        },
    );
}

#[test]
fn a_local_copy_keeps_the_action_replaced_at_the_root() {
    check(
        r"---- MODULE Main ----
EXTENDS Base
Replacement == LET B == INSTANCE Base IN B!Next \/ x' = TRUE
====",
        r"---- MODULE Base ----
EXTENDS Vars
Next == x' = FALSE
Spec == x = FALSE /\ [][Next]_x
Inv == x = FALSE
====",
        "SPECIFICATION Spec\nINVARIANT Inv\nCONSTANT Next <- Replacement\n",
        12,
        |v| {
            assert_eq!(v["violation"]["property"], "Inv");
            assert!(v["stats"].is_null());
            let totals = if v["cpu_backend"] == "interp" {
                &v["stopped_bfs"]
            } else {
                &v["compiled_bfs"]
            };
            assert_eq!(totals["distinct"], 2);
            assert_eq!(totals["generated"], 3);
            assert_eq!(totals["depth"], 2);
            assert_eq!(v["trace"][0]["vars"], json!({"x": false}));
            assert_eq!(v["trace"][1]["vars"], json!({"x": true}));
        },
    );
}
