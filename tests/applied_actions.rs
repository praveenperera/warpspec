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
        for backend in [AUTO_COLD, "jit", "rustc", "interp"] {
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
