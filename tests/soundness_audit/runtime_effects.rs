//! TLC finishes Init or the current parent before honoring a stop request

use crate::harness::{AUTO_COLD, counts};
use crate::support::{check, modes, tlc, write_spec};
use std::fs;

const CFG: &str =
    "INIT Init NEXT Next INVARIANT Inv CONSTRAINT C ACTION_CONSTRAINT A CHECK_DEADLOCK FALSE";

#[test]
fn stop_between_dequeues() {
    for (pre, init, next, inv, constraint, action, totals) in [
        (
            "Stop == StopNow\nASSUME Stop",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            (8, 5, 0, 3),
        ),
        (
            "ASSUME StopNow",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            (2, 2, 2, 1),
        ),
        ("", "StopNow", "TRUE", "TRUE", "TRUE", "TRUE", (2, 2, 2, 1)),
        ("", "TRUE", "StopNow", "TRUE", "TRUE", "TRUE", (4, 3, 2, 2)),
        (
            "",
            "TRUE",
            "TRUE",
            "x > 0 \\/ StopNow",
            "TRUE",
            "TRUE",
            (2, 2, 2, 1),
        ),
        (
            "",
            "TRUE",
            "TRUE",
            "x < 2 \\/ StopNow",
            "TRUE",
            "TRUE",
            (4, 3, 2, 2),
        ),
        (
            "",
            "TRUE",
            "TRUE",
            "TRUE",
            "x < 2 \\/ StopNow",
            "TRUE",
            (4, 3, 2, 2),
        ),
        (
            "",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            "x' < 2 \\/ StopNow",
            (4, 3, 2, 2),
        ),
        (
            "ASSUME TLCSet(\"exit\", FALSE) /\\ TLCSet(\"exit\", 1)",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            (8, 5, 0, 3),
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spec = format!(
            r#"---- MODULE Main ----
EXTENDS Naturals, TLC
VARIABLE x
{pre}
Init == x \in {{0,1}} /\ {init}
Next == x < 3 /\ x' \in {{x+1,x+2}} /\ {next}
Inv == PrintT(x) /\ ({inv})
C == {constraint}
A == {action}
====
"#
        )
        .replace("StopNow", r#"TLCSet("exit", TRUE)"#);
        let (tla, cfg) = write_spec(dir.path(), "Main", &spec, CFG);
        let (generated, distinct, queue, depth) = totals;
        for backend in [AUTO_COLD, "interp"] {
            for extra in [vec![], vec!["--continue".into()]] {
                let (code, v) = check(&tla, &cfg, backend, &extra);
                assert_eq!(code, Some(0), "{spec} {v}");
                assert_eq!(counts(&v), (distinct, generated, depth), "{spec} {v}");
                assert_eq!(v["stats"]["queue"], queue);
                assert_eq!(
                    v["prints"],
                    serde_json::json!((0..distinct).map(|x| x.to_string()).collect::<Vec<_>>())
                );
                assert!(v["trace"].is_null());
            }
        }
        let (code, text) = tlc(dir.path(), "interp", &["Main"]);
        assert_eq!(code, Some(0), "{text}");
        assert!(text.contains(&format!("{generated} states generated, {distinct} distinct states found, {queue} states left on queue.")),"{text}");
    }
}

#[test]
fn ordered_files() {
    for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().display();
        let spec = format!(
            r#"---- MODULE Main ----
EXTENDS Naturals, TLC, Json, CSV, CBOR
VARIABLE x
Log(i) == CSVWrite("%s", <<i>>, "{path}/order.csv") /\ JsonSerialize("{path}/out.json", <<i>>) /\ CBORSerialize("{path}/out.cbor", <<i>>) /\ CSVWriteRecord([v |-> i], ",", FALSE, "{path}/records.csv")
Init == x \in {{0,1}} /\ Log(x)
Next == x < 2 /\ ((x' = x+1 /\ Log(x'+10)) \/ (x' = x+2 /\ Log(x'+20)))
Inv == Log(x+30)
====
"#
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            "Main",
            &spec,
            "INIT Init NEXT Next INVARIANT Inv CHECK_DEADLOCK FALSE",
        );
        for extra in modes(dir.path(), backend).into_iter().rev() {
            let (code, v) = check(&tla, &cfg, backend, &extra);
            if extra.is_empty() && matches!(backend, AUTO_COLD | "interp") {
                assert_eq!(code, Some(0), "{v}");
                assert_eq!(counts(&v), (4, 6, 2));
                assert_eq!(v["stats"]["queue"], 0);
                assert!(v["trace"].is_null());
                for name in ["order.csv", "records.csv"] {
                    assert_eq!(
                        fs::read(dir.path().join(name)).unwrap(),
                        b"0\n30\n1\n31\n11\n22\n32\n12\n23\n33\n"
                    );
                }
                assert_eq!(fs::read(dir.path().join("out.json")).unwrap(), b"[33]");
                assert_eq!(
                    fs::read(dir.path().join("out.cbor")).unwrap(),
                    [0x81, 0x18, 0x21]
                );
            } else {
                assert_eq!(code, Some(1), "{backend} {extra:?} {v}");
                assert_eq!(v["result"], "stopped");
                for name in ["order.csv", "records.csv", "out.json", "out.cbor"] {
                    assert!(!dir.path().join(name).exists());
                }
            }
        }
    }
}

#[test]
fn finish_the_parent_and_report_deadlock() {
    for (next, code, totals) in [
        (
            r#"(x' = 2 /\ TLCSet("exit", TRUE)) \/ x' = 3"#,
            0,
            (4, 4, 3, 2),
        ),
        (
            r#"x = 0 /\ TLCSet("exit", TRUE) /\ x' = 1 /\ FALSE"#,
            11,
            (2, 2, 1, 1),
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spec = format!(
            r#"---- MODULE Main ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {{0,1}}
Next == {next}
====
"#
        );
        write_spec(dir.path(), "Main", &spec, "INIT Init NEXT Next");
        let (generated, distinct, queue, depth) = totals;
        for backend in [AUTO_COLD, "interp"] {
            for args in [&["Main"][..], &["-continue", "Main"]] {
                let (exit, text) = tlc(dir.path(), backend, args);
                assert_eq!(exit, Some(code), "{text}");
                assert!(text.contains(&format!("{generated} states generated, {distinct} distinct states found, {queue} states left on queue.")),"{text}");
                assert!(
                    text.contains(&format!(
                        "The depth of the complete state graph search is {depth}."
                    )),
                    "{text}"
                );
                if code == 11 {
                    assert!(
                        text.contains("Deadlock reached") && text.contains("x = 0"),
                        "{text}"
                    );
                } else {
                    assert!(!text.contains("State 1:"));
                }
            }
        }
    }
}
