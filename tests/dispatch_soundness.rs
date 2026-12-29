#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, warpspec};
use serde_json::{Value, json};
use std::{fs, path::Path};

fn check(dir: &Path, body: &str, cfg: &str, cpu: &str, options: &[&str], exit: i32) -> Value {
    fs::write(
        dir.join("M.tla"),
        format!("---- MODULE M ----\n{body}\n====\n"),
    )
    .unwrap();
    fs::write(dir.join("M.cfg"), format!("INIT Init\nNEXT Next\n{cfg}\n")).unwrap();
    let out = warpspec(&[
        "check",
        "M.tla",
        "--cpu",
        "--cpu-backend",
        cpu,
        "--threads",
        "1",
        "--json",
    ])
    .current_dir(dir)
    .args(options)
    .output()
    .unwrap();
    let v = json(&out);
    assert_eq!(out.status.code(), Some(exit), "{cpu} {options:?}: {v}");
    if exit == 1 {
        assert_eq!(v["result"], "stopped", "{v}");
        assert_ne!(v["cpu_backend"], "interp", "{v}");
        for field in ["stats", "trace", "violation", "simulation"] {
            assert!(v[field].is_null(), "{field}: {v}");
        }
    }
    v
}

#[test]
fn a_declined_initial_check_respects_the_requested_engine() {
    let dir = tempfile::tempdir().unwrap();
    for (body, cfg, total) in [
        (
            r#"EXTENDS TLC
VARIABLE x
Init == x = 0 /\ Assert(FALSE, "bad")
Next == UNCHANGED x"#,
            "",
            0,
        ),
        (
            r#"EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x
ASSUME TLCSet(1, 1)
Left == IF TLCSet(1, x) THEN {} ELSE {}
Right == IF TLCGet(1) = x THEN Nat ELSE {"a"}
Inv == "a" \in (Left \cup Right)"#,
            "INVARIANT Inv",
            1,
        ),
    ] {
        for cpu in ["jit", "rustc"] {
            for flags in [&[][..], &["--compact", "32", "--skip-liveness"]] {
                let v = check(dir.path(), body, cfg, cpu, flags, 1);
                assert_eq!(v["error"]["reason"], "unsupported", "{v}");
                assert!(v["tier0"].is_null(), "{v}");
            }
        }
        for cpu in ["auto", "interp"] {
            let v = check(dir.path(), body, cfg, cpu, &[], 75);
            assert_eq!(v["cpu_backend"], "interp");
            assert_eq!(v["result"], "error");
            assert_eq!(counts(&v), (total, total, total));
            if total == 1 {
                assert_eq!(v["trace"].as_array().unwrap().len(), 1);
                assert_eq!(v["trace"][0]["vars"]["x"], 0);
            } else {
                assert!(v["trace"].is_null());
            }
        }
    }
}

const STRINGS: &str = r#"EXTENDS Naturals, Sequences, SequencesExt, TLC
VARIABLE x
Init == x = "z" \o "1"
Next == x' = "a" \o "1"
Order(s) == SetToSeq({s \o "1", "z" \o "1"})"#;

#[test]
fn postconditions_use_the_search_string_order_or_stop_before_printing() {
    let dir = tempfile::tempdir().unwrap();
    let body = format!("{STRINGS}\nPost == PrintT(<<TLCGet(\"config\").mode, Order(\"a\")>>)");
    let cfg = "POSTCONDITION Post";
    for (mode, name) in [
        (&[][..], "bfs"),
        (
            &[
                "--simulate",
                "--num-traces",
                "1",
                "--depth",
                "3",
                "--seed",
                "1",
            ],
            "simulate",
        ),
    ] {
        for cpu in ["jit", "rustc"] {
            let v = check(dir.path(), &body, cfg, cpu, mode, 1);
            assert_eq!(v["error"]["reason"], "unsupported", "{v}");
            assert_eq!(
                v["postcondition"]["checked"][0]["outcome"], "refused",
                "{v}"
            );
            assert_eq!(v["postcondition"]["printed"], json!([]));
        }
        for cpu in ["auto", AUTO_COLD, "interp"] {
            let v = check(dir.path(), &body, cfg, cpu, mode, 0);
            assert_eq!(v["cpu_backend"], "interp");
            if mode.is_empty() {
                assert_eq!(counts(&v), (2, 3, 2));
            }
            assert_eq!(
                v["postcondition"]["printed"],
                json!([format!(r#"<<"{name}", <<"z1", "a1">>>>"#)])
            );
        }
    }
    for cpu in ["jit", "rustc"] {
        let numeric = format!("{STRINGS}\nPost == TLCGet(\"distinct\") = 2 /\\ PrintT(2)");
        let v = check(dir.path(), &numeric, cfg, cpu, &[], 0);
        assert_eq!(v["cpu_backend"], cpu);
        assert_eq!(counts(&v), (2, 3, 2));
        assert_eq!(v["postcondition"]["printed"], json!(["2"]));
    }
}

#[test]
fn aliases_cannot_reconstruct_string_ranks_from_a_partial_trace() {
    let dir = tempfile::tempdir().unwrap();
    let body = format!(
        "{STRINGS}\nInv == x = \"z\" \\o \"1\"\nRow == [x |-> x, ordered |-> Order(\"a\")]"
    );
    let cfg = "INVARIANT Inv\nALIAS Row";
    for cpu in ["jit", "rustc"] {
        let v = check(dir.path(), &body, cfg, cpu, &[], 1);
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
    }
    let v = check(dir.path(), &body, cfg, "auto", &[], 12);
    assert_eq!(v["cpu_backend"], "interp");
    assert_eq!(v["violation"]["property"], "Inv");
    assert_eq!(counts(&v), (2, 2, 2));
    assert_eq!(v["trace"].as_array().unwrap().len(), 2);
    for (i, x) in ["z1", "a1"].into_iter().enumerate() {
        assert_eq!(
            v["trace"][i]["vars"],
            json!({"x": x, "ordered": ["z1", "a1"]})
        );
    }
}

#[test]
fn automatic_integer_overflow_reuses_startup_but_respects_explicit_limits() {
    let body = r#"EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME PrintT("begin") /\ CSVWrite("%1$s", <<1>>, "events.csv")
Init == x = 0
Next == x < 40 /\ x' = x + 1
Post == TLCGet("distinct") = 41 /\ PrintT("done") /\ CSVWrite("%1$s", <<2>>, "events.csv")"#;
    let cfg = "CHECK_DEADLOCK FALSE\nPOSTCONDITION Post";
    for (cpu, flags, exit) in [
        (AUTO_COLD, &["--no-auto-widen"][..], 0),
        ("jit", &["--no-auto-widen"], 1),
        ("rustc", &["--no-auto-widen"], 1),
        ("auto", &["--no-auto-widen", "--int-bits", "5"], 1),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let v = check(dir.path(), body, cfg, cpu, flags, exit);
        let rows = fs::read_to_string(dir.path().join("events.csv")).unwrap();
        if exit == 0 {
            assert_eq!(v["prints"], json!([r#""begin""#, r#""done""#]));
            assert_eq!(v["cpu_backend"], "interp");
            assert_eq!(v["tier0"]["outcome"], "fallback");
            assert_eq!(counts(&v), (41, 41, 41));
            assert_eq!(v["postcondition"]["printed"], json!([r#""done""#]));
            assert_eq!(rows, "1\n2\n");
        } else {
            assert_eq!(v["prints"], json!([r#""begin""#]));
            assert_eq!(v["error"]["kind"], "encoding_overflow");
            assert_eq!(v["error"]["cause"]["kind"], "int");
            assert_eq!(rows, "1\n");
        }
    }
}
