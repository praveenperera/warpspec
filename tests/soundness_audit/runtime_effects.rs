//! TLC finishes Init or the current parent before honoring a stop request

use crate::evaluation_order::{Decline, assert_declined};
use crate::gen_error_class::{Answer, forced};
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
        if queue > 0 {
            for backend in ["jit", "rustc"] {
                let (code, v) = check(&tla, &cfg, backend, &[]);
                assert_eq!(code, Some(1), "{backend} {spec} {v}");
                assert_eq!(v["result"], "stopped");
                assert!(v["stats"].is_null());
            }
        }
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

#[test]
fn trace_recovery_never_commits_a_partial_file() {
    for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
        for extra in [vec![], vec!["--continue".into()]] {
            let dir = tempfile::tempdir().unwrap();
            let file = dir.path().join("log.csv");
            fs::write(&file, "before\n").unwrap();
            let spec = format!(
                r#"---- MODULE Main ----
EXTENDS Naturals, TLC, CSV
VARIABLE x
Init == x = 0 /\ CSVWrite("i%s", <<x>>, "{0}")
Next == x < 3 /\ x' = x + 1 /\ CSVWrite("n%s", <<x'>>, "{0}")
Inv == x # 2
====
"#,
                file.display()
            );
            let (tla, cfg) = write_spec(
                dir.path(),
                "Main",
                &spec,
                "INIT Init NEXT Next INVARIANT Inv",
            );
            let (code, v) = check(&tla, &cfg, backend, &extra);
            assert_eq!(code, Some(1), "{v}");
            assert_eq!(v["result"], "stopped");
            assert_eq!(fs::read(&file).unwrap(), b"before\n");
        }
    }
}

#[test]
fn incomplete_liveness_graph_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "Main",
        r#"---- MODULE Main ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == (x < 3 /\ x' = x + 1 /\ (x = 0 => TLCSet("exit", TRUE))) \/ (x = 3 /\ x' = 0)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == <>(x = 3)
====
"#,
        "SPECIFICATION Spec PROPERTY Prop",
    );
    for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        if forced(backend) {
            assert_declined(
                backend,
                code,
                &v,
                Decline::Runner("unsupported construct in compiled model"),
            );
            continue;
        }
        assert_eq!(code, Some(1), "{v}");
        assert_eq!(v["result"], "stopped");
        assert!(
            v["error"]["message"].as_str().unwrap().contains("TLCSet"),
            "{v}"
        );
    }
}

#[test]
fn view_and_constraints_keep_duplicate_successor_order() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("log.csv");
    let spec = format!(
        r#"---- MODULE Main ----
EXTENDS Naturals, TLC, CSV
VARIABLE x, y
L(t, v) == CSVWrite("%s%s", <<t, v>>, "{}")
Init == x \in {{0,1}} /\ y = 0 /\ L("i", x)
Next == \/ x < 3 /\ x' \in {{x+1, x+2}} /\ y' = y /\ L("n", x')
        \/ x < 3 /\ x' = x /\ y' = 1 - y /\ L("s", x')
Inv == L("v", x)
C == L("c", x) /\ x < 4
A == L("a", x') /\ TRUE
View == x
====
"#,
        file.display()
    );
    let (tla, cfg) = write_spec(dir.path(), "Main", &spec, &format!("{CFG} VIEW View"));
    let expected = "i0 c0 v0 i1 c1 v1 n1 c1 a1 n2 c2 a2 v2 s0 c0 a0 n2 c2 a2 n3 c3 a3 v3 s1 c1 a1 n3 c3 a3 n4 c4 v4 s2 c2 a2"
        .split_whitespace().map(|s|format!("\"{}\"{}\n",&s[..1],&s[1..])).collect::<String>();
    for backend in [AUTO_COLD, "interp"] {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(counts(&v), (4, 11, 2));
        assert_eq!(fs::read_to_string(&file).unwrap(), expected);
        fs::remove_file(&file).unwrap();
    }
}

#[test]
fn cached_settings_do_not_change_the_checker() {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "Main",
        r#"---- MODULE Main ----
EXTENDS Naturals, TLC
VARIABLE x
Stop == TLCSet("exit", TRUE)
SetKey == TLCSet("s:k", 1)
ASSUME Stop /\ TLCSet("s:k", 2) /\ SetKey /\ TLCGet("s:k") = 2
Init == x \in {0,1}
Next == x < 3 /\ x' \in {x+1,x+2}
Inv == x < 5
====
"#,
        "INIT Init NEXT Next INVARIANT Inv CHECK_DEADLOCK FALSE",
    );
    for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(counts(&v), (5, 8, 3));
        assert_eq!(v["stats"]["queue"], 0);
    }
}

#[test]
fn an_invariant_reads_the_pending_replacement() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("state.json");
    fs::write(&file, "[9]").unwrap();
    let spec = format!(
        r#"---- MODULE Main ----
EXTENDS Naturals, Json
VARIABLE x
Init == x = 0 /\ JsonSerialize("{0}", <<x>>)
Next == x' = x
Inv == JsonDeserialize("{0}") = <<x>>
====
"#,
        file.display()
    );
    let (tla, cfg) = write_spec(
        dir.path(),
        "Main",
        &spec,
        "INIT Init NEXT Next INVARIANT Inv",
    );
    for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        if matches!(backend, AUTO_COLD | "interp") {
            assert_eq!(code, Some(0), "{v}");
            assert_eq!(counts(&v), (1, 2, 1));
            assert!(v["trace"].is_null());
            assert_eq!(fs::read(&file).unwrap(), b"[0]");
            fs::write(&file, "[9]").unwrap();
        } else {
            assert_eq!(code, Some(1), "{v}");
            assert_eq!(v["result"], "stopped");
            assert_eq!(fs::read(&file).unwrap(), b"[9]");
        }
    }
}

#[test]
fn check_destinations_before_the_first_write() {
    for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
        for create in [false, true] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().display();
            let file = dir.path().join("ok.csv");
            fs::write(&file, "before\n").unwrap();
            let first = if create {
                format!(r#"JsonSerialize("{path}/new/out.json", <<x>>)"#)
            } else {
                format!(r#"CSVWrite("%s", <<x>>, "{path}/ok.csv")"#)
            };
            let spec = format!(
                r#"---- MODULE Main ----
EXTENDS Naturals, TLC, CSV, Json
VARIABLE x
Init == x = 0 /\ {first}
Next == x = 0 /\ x' = 1 /\ CSVWrite("%s", <<x'>>, "{path}/new/x.csv")
====
"#
            );
            let (tla, cfg) = write_spec(
                dir.path(),
                "Main",
                &spec,
                "INIT Init NEXT Next CHECK_DEADLOCK FALSE",
            );
            let (code, v) = check(&tla, &cfg, backend, &[]);
            assert_eq!(fs::read(&file).unwrap(), b"before\n");
            if create && [AUTO_COLD, "interp"].contains(&backend) {
                assert_eq!(code, Some(0), "{v}");
                assert_eq!(counts(&v), (2, 2, 2));
                assert_eq!(fs::read(dir.path().join("new/out.json")).unwrap(), b"[0]");
                assert_eq!(fs::read(dir.path().join("new/x.csv")).unwrap(), b"1\n");
            } else {
                assert_eq!(code, Some(1), "{v}");
                assert_eq!(v["result"], "stopped");
                assert!(!dir.path().join("new").exists());
            }
        }
    }
}

#[test]
fn next_retries_numeric_settings_and_keeps_named_settings() {
    for named in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let (definitions, guard) = if named {
            (
                "SetKey == TLCSet(\"s:k\", 1)\nASSUME TLCSet(\"s:k\", 2)",
                r#"SetKey /\ TLCGet("s:k") = 2 /\ "#,
            )
        } else {
            ("", "")
        };
        let spec = format!(
            r#"---- MODULE Main ----
EXTENDS Naturals, TLC
VARIABLE x
N == TLCSet(1, 5)
{definitions}
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ {guard}TLCSet(1, 0) /\ N /\ TLCGet(1) = 5
====
"#
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            "Main",
            &spec,
            "INIT Init NEXT Next CHECK_DEADLOCK FALSE",
        );
        for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("named {named} on {backend}");
            if forced(backend) {
                // the compiled search fixes no order for a register's reads
                let why = if named {
                    Decline::Runner("unsupported construct in compiled model")
                } else {
                    Decline::Effects
                };
                assert_declined(&at, code, &v, why);
            } else {
                Answer::new(0, (3, 3, 3)).assert(&at, code, &v);
                assert_eq!(v["stats"]["queue"], 0);
            }
        }
    }
}

/// Specs whose search prints or reads the registers Init set, but writes none. TLC 2026.11.28
/// with one worker answers each alike: Inv fails on x = 2 (exit 12) with 3 states generated,
/// 3 distinct, depth 3, and the trace x = 0, 1, 2; a spec that prints prints "init", 3 and 4
/// as it searches, and again each time it rebuilds the trace
const PRINTS: &str = r#"---- MODULE PrintSteps ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ PrintT("init")
Next == x < 3 /\ PrintT(x + 3) /\ x' = x + 1
Inv == x < 2
====
"#;

const PRINT_READS: &str = r#"---- MODULE PrintReads ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 3) /\ PrintT("init")
Next == x < 3 /\ PrintT(x + TLCGet(1)) /\ x' = x + 1
Inv == x < 2
====
"#;

const READS: &str = r#"---- MODULE ReadOnly ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 3)
Next == x < 3 /\ x' = x + TLCGet(1) - 2
Inv == x < 2
====
"#;

/// Every CPU backend gives TLC's verdict, counts, trace and prints for a search that prints or
/// reads registers without writing one, or stops with no part of an answer
#[test]
fn prints_and_reads_answer_as_tlc_or_stop() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let xs = |v: &serde_json::Value| -> Vec<serde_json::Value> {
        v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("a trace: {v}"))
            .iter()
            .map(|s| s["vars"]["x"].clone())
            .collect()
    };
    let printed: Vec<&str> = ["\"init\"", "3", "4"].repeat(3);
    for (name, tla, prints) in [
        ("PrintSteps", PRINTS, printed.clone()),
        ("PrintReads", PRINT_READS, printed),
        ("ReadOnly", READS, vec![]),
    ] {
        let (tla, cfg) = write_spec(dir.path(), name, tla, cfg);
        for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
            let (code, v) = check(&tla, &cfg, backend, &["--threads".into(), "1".into()]);
            if matches!(backend, AUTO_COLD | "interp") {
                assert_eq!(code, Some(12), "{name} {backend}: {v}");
                assert_eq!(v["result"], "violation", "{name} {backend}: {v}");
                assert_eq!(counts(&v), (3, 3, 3), "{name} {backend}: {v}");
                assert_eq!(xs(&v), [0, 1, 2], "{name} {backend}: {v}");
                assert_eq!(
                    v["prints"],
                    serde_json::json!(prints),
                    "{name} {backend}: {v}"
                );
            } else {
                // the compiled backends do not run these effects yet
                assert_eq!(code, Some(1), "{name} {backend}: {v}");
                assert_eq!(v["result"], "stopped", "{name} {backend}: {v}");
                assert!(
                    v["stats"].is_null() && v["trace"].is_null(),
                    "{name} {backend}: {v}"
                );
                assert_eq!(v["prints"], serde_json::json!([]), "{name} {backend}: {v}");
            }
        }
    }
}
