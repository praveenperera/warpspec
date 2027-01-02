//! Applied functions retain their lexical frame and TLC's evaluation control

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};
use serde_json::json;

const SPEC: &str = r#"---- MODULE Applied ----
EXTENDS Integers, Sequences
VARIABLE x
Variant(tag, value) == [t \in {tag} |-> value]
Get(tag, v, other) == IF tag \in DOMAIN v THEN v[tag] ELSE other
V == Get("A", Variant("B", CASE FALSE -> <<1>>), <<1,2,3>>)
Init == x = EXPR
Next == UNCHANGED x
Correct == x = 3
===="#;

#[test]
fn applied_let_domain_defers_entries_but_an_ordinary_value_does_not() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Applied.tla");
    std::fs::write(
        dir.path().join("Applied.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Correct\n",
    )
    .unwrap();
    for (expr, exit) in [
        (r"LET r[t \in {V}] == Len(t) IN r[<<1,2,3>>]", 0),
        (r"LET r[t \in {Len(V)}] == t IN r[3]", 0),
        (r"LET r == [t \in {V} |-> Len(t)] IN r[<<1,2,3>>]", 0),
        (
            r"LET r[t \in {V}] == Len(t) IN LET key == <<1,2,3>> IN r[key]",
            0,
        ),
        ("Len(V)", 75),
    ] {
        std::fs::write(&spec, SPEC.replace("EXPR", expr)).unwrap();
        for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc", "interp"]) {
            let out = run(&[
                "check",
                spec.to_str().unwrap(),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(exit), "{backend} {expr}: {v}");
            assert_eq!(v["exit_code"], exit);
            assert!(v["trace"].is_null());
            if exit == 0 {
                assert_eq!(v["result"], "ok");
                assert_eq!(counts(&v), (1, 2, 1));
                assert_eq!(v["stats"]["init"], 1);
                assert!(v["error"].is_null());
                if matches!(backend, "jit" | "rustc") {
                    assert_eq!(v["cpu_backend"], backend);
                }
            } else {
                assert_eq!(v["error"]["kind"], "init_evaluation");
                assert_eq!(counts(&v), (0, 0, 0));
                assert_eq!(v["prints"], json!([]));
            }
        }
    }
}

fn check_compiled(source: &str, cfg: &str, expected: (u64, u64, u64)) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Applied.tla");
    std::fs::write(&spec, source).unwrap();
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            spec.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend} {source}: {v}");
        assert_eq!(v["exit_code"], 0);
        assert_eq!(v["cpu_backend"], backend);
        assert_eq!(v["result"], "ok");
        assert_eq!(counts(&v), expected);
        assert!(v["trace"].is_null() && v["error"].is_null());
    }
}

#[test]
fn applied_domains_read_state_parameters_bound_values_and_startup_values() {
    for action in [
        r"x' = [i \in DOMAIN s |-> s[i]][1]",
        r"x' = Op(s)[1]",
        r"\E v \in {<<3, 4>>} : x' = Pick(v)[1]",
    ] {
        let source = format!(
            r"---- MODULE Applied ----
EXTENDS Naturals
VARIABLES s, x
Init == s = <<3, 4>> /\ x = 0
Op(m) == IF 1 \in DOMAIN m THEN m ELSE <<0>>
Saved == <<1, 2>>
Pick(m) == CASE DOMAIN Saved = DOMAIN m -> m
Next == UNCHANGED s /\ {action}
Correct == x \in {{0, 3}}
===="
        );
        check_compiled(
            &source,
            "INIT Init\nNEXT Next\nINVARIANT Correct\n",
            (2, 3, 2),
        );
    }
}

#[test]
fn function_set_membership_does_not_split_on_the_range() {
    for range in ["0..n", "{0, n}"] {
        let source = format!(
            r"---- MODULE Applied ----
EXTENDS Naturals
VARIABLES n, f
Init == n = 0 /\ f = <<0>>
Next == f \in [{{1}} -> {range}] /\ n < 65 /\ n' = n + 1 /\ UNCHANGED f
===="
        );
        check_compiled(
            &source,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (66, 66, 66),
        );
    }
}

#[test]
fn issue_200_let_tuple_in_guard_and_assignment() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("TupleLet.tla");
    std::fs::write(
        &spec,
        r#"---- MODULE TupleLet ----
VARIABLE y
Init == y = 0
Next == LET a == <<0>> IN IF y = 0 /\ a[1] = 0 THEN y' = 1 ELSE y' = a[1]
TypeOK == y \in {0, 1}
===="#,
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
    )
    .unwrap();
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let out = run(&[
            "check",
            spec.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["exit_code"], 0);
        assert_eq!(v["result"], "ok");
        assert_eq!(counts(&v), (2, 3, 2));
        assert_eq!(v["stats"]["init"], 1);
        assert!(v["trace"].is_null() && v["error"].is_null());
        if backend != AUTO_COLD {
            assert_eq!(v["cpu_backend"], backend);
        }
    }
}
