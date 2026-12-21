//! One signed integer policy from config loading through trace and postcondition evaluation

use serde_json::Value;
use std::{fs, process::Command};

#[derive(Clone, Copy, Debug)]
enum Site {
    Assume,
    Init,
    Next,
    Invariant,
    Alias,
    Post,
}

fn model(site: Site, expr: &str, expected: i64) -> (String, String) {
    let mut init = "x = 0".to_owned();
    let mut next = "UNCHANGED x".to_owned();
    let mut cfg = "INIT Init\nNEXT Next\n".to_owned();
    // keep the oracle itself in range so TLC reaches the operator under test
    let check = |value: &str| {
        format!(
            r"(({value}) \div 10 = {} /\ ({value}) % 10 = {})",
            expected.div_euclid(10),
            expected.rem_euclid(10)
        )
    };
    let body = match site {
        Site::Assume => format!("K == {expr}\nASSUME {}", check("K")),
        Site::Init => {
            init = format!("x = ({expr})");
            cfg.push_str("INVARIANT Inv\n");
            format!("Inv == {}", check("x"))
        }
        Site::Next => {
            next = format!("x' = ({expr})");
            cfg.push_str("INVARIANT Inv\n");
            format!("Inv == x = 0 \\/ {}", check("x"))
        }
        Site::Invariant => {
            cfg.push_str("INVARIANT Inv\n");
            format!("Inv == x = 0 /\\ {}", check(expr))
        }
        Site::Alias => {
            cfg.push_str("INVARIANT Inv\nALIAS Show\n");
            format!("Inv == x = 1\nShow == [value |-> x + ({expr})]")
        }
        Site::Post => {
            cfg.push_str("POSTCONDITION Done\n");
            format!("Done == TLCGet(\"distinct\") = 1 /\\ {}", check(expr))
        }
    };
    (
        format!(
            "---- MODULE Policy ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == {init}\nNext == {next}\n{body}\n====\n"
        ),
        cfg,
    )
}

fn run(tla: &str, cfg: &str, math: i32, tlc: i32, verify: impl Fn(&Value)) {
    check_modes(tla, cfg, math, tlc, None, verify);
}

fn check_modes(
    tla: &str,
    cfg: &str,
    math: i32,
    tlc: i32,
    forced: Option<(i32, i32)>,
    verify: impl Fn(&Value),
) {
    each_mode(tla, cfg, tlc, |backend, compat, v| {
        let required = matches!(backend, "jit" | "rustc");
        let (math, tlc) = if required {
            forced.unwrap_or((math, tlc))
        } else {
            (math, tlc)
        };
        let code = if compat { tlc } else { math };
        assert_eq!(v["exit_code"], code, "{backend} {tla} {cfg} {v}");
        if code == 1 {
            unsupported(v);
        } else if !compat {
            if required && code == 0 {
                assert_eq!(v["cpu_backend"], backend, "{v}");
            }
            verify(v);
        }
    });
}

fn unsupported(v: &Value) {
    assert_eq!(v["result"], "stopped", "{v}");
    for field in ["stats", "trace", "violation", "compiled_bfs", "stopped_bfs"] {
        assert!(v[field].is_null(), "{v}");
    }
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
}

fn each_mode(tla: &str, cfg: &str, tlc: i32, verify: impl Fn(&str, bool, &Value)) {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("Policy.tla"), tla).unwrap();
    fs::write(dir.path().join("Policy.cfg"), cfg).unwrap();
    for backend in ["interp", "jit", "rustc", "auto"] {
        for compat in [false, true] {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
            cmd.current_dir(dir.path()).args([
                "check",
                "Policy.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            if compat {
                cmd.arg("--tlc-ints");
            }
            let out = cmd.output().unwrap();
            let v: Value = serde_json::from_slice(&out.stdout)
                .unwrap_or_else(|_| panic!("{cmd:?}: {}", String::from_utf8_lossy(&out.stderr)));
            assert_eq!(v["exit_code"], out.status.code().unwrap(), "{cmd:?} {v}");
            verify(backend, compat, &v);
        }
    }
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args(["tlc", "Policy"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(tlc), "{tla} {cfg} {out:?}");
}

fn counts(v: &Value, distinct: u64) {
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], distinct, "{v}");
    assert_eq!(v["stats"]["generated"], distinct + 1, "{v}");
    assert_eq!(v["stats"]["depth"], distinct, "{v}");
}

#[test]
fn wide_values_and_machine_limits() {
    for (expr, expected) in [
        ("2147483647 + 1", Some(2147483648)),
        ("-2147483648 - 1", Some(-2147483649)),
        ("100000 * 100000", Some(10000000000)),
        ("2^31", Some(2147483648)),
        ("9223372036854775807 + 1", None),
    ] {
        for site in [
            Site::Init,
            Site::Next,
            Site::Invariant,
            Site::Assume,
            Site::Post,
            Site::Alias,
        ] {
            let (tla, cfg) = model(site, expr, expected.unwrap_or(0));
            let alias = matches!(site, Site::Alias);
            let math = if expected.is_none() {
                1
            } else if alias {
                12
            } else {
                0
            };
            let tlc = if matches!(expr, "-2147483648 - 1" | "9223372036854775807 + 1") {
                255
            } else {
                match site {
                    Site::Alias => 12,
                    Site::Post | Site::Assume => 10,
                    Site::Init | Site::Invariant => 75,
                    Site::Next => 255,
                }
            };
            let forced = match site {
                Site::Init | Site::Next => Some((1, tlc)),
                Site::Invariant => Some((1, if tlc == 75 { 1 } else { tlc })),
                Site::Assume | Site::Post | Site::Alias => None,
            };
            check_modes(&tla, &cfg, math, tlc, forced, |v| {
                if alias {
                    assert_eq!(v["trace"][0]["vars"]["value"], expected.unwrap(), "{v}");
                } else {
                    counts(v, if matches!(site, Site::Next) { 2 } else { 1 });
                }
            });
        }
    }
}

#[test]
fn configuration_and_unused_module_literals() {
    for n in [
        "2147483648",
        "-2147483649",
        "9223372036854775807",
        "-9223372036854775808",
        "9223372036854775808",
        "-9223372036854775809",
    ] {
        check_modes(
            "---- MODULE Policy ----\nCONSTANT K\nVARIABLE x\nInit == x = K\nNext == UNCHANGED x\n====\n",
            &format!("INIT Init\nNEXT Next\nCONSTANT K = {n}\n"),
            if n.parse::<i64>().is_ok() { 0 } else { 1 },
            255,
            Some((1, 255)),
            |v| counts(v, 1),
        );
    }
    for (n, exit) in [("2147483648", 0), ("9223372036854775808", 1)] {
        run(
            &format!(
                "---- MODULE Policy ----\nVARIABLE x\nUnused == {n}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
            ),
            "INIT Init\nNEXT Next\n",
            exit,
            255,
            |v| counts(v, 1),
        );
    }
}

#[test]
fn dynamic_next_respects_the_requested_backend() {
    check_modes(
        "---- MODULE Policy ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 2147483647\nNext == x' = IF x = 2147483647 THEN x + 1 ELSE x\nInv == x >= 2147483647\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        0,
        255,
        Some((1, 255)),
        |v| counts(v, 2),
    );
}

#[test]
fn runtime_integer_limits_in_next_and_invariant() {
    for (site, next, inv, tlc, distinct, generated, depth) in [
        (
            Site::Next,
            "IF x > 2147483647 THEN x ELSE IF x = 0 THEN 0 ELSE x + 1",
            "x >= 0",
            255,
            3,
            5,
            2,
        ),
        (Site::Invariant, "x", r"x = 0 \/ (x + 1) > 0", 75, 2, 4, 1),
    ] {
        let tla = format!(
            "---- MODULE Policy ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in {{0, 2147483647}}\nNext == x' = {next}\nInv == {inv}\n====\n"
        );
        each_mode(
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            tlc,
            |backend, compat, v| {
                let forced = matches!(backend, "jit" | "rustc");
                let invariant = matches!(site, Site::Invariant);
                if forced {
                    // a compile-time decline would leave the backend unset
                    assert_eq!(v["cpu_backend"], backend, "{v}");
                }
                if forced && (!compat || invariant) {
                    assert_eq!(v["exit_code"], 1, "{v}");
                    if invariant && !compat {
                        assert_eq!(v["result"], "stopped", "{v}");
                        assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
                        assert_eq!(v["error"]["invariant"], "Inv", "{v}");
                        assert_eq!(v["compiled_bfs"]["distinct"], 2, "{v}");
                        assert_eq!(v["trace"][0]["vars"]["x"], i32::MAX, "{v}");
                    } else {
                        // forced runners cannot replay an initial invariant evaluation error
                        unsupported(v);
                    }
                    return;
                }
                if compat {
                    assert_eq!(v["exit_code"], tlc, "{v}");
                    assert_eq!(v["result"], "error", "{v}");
                    assert_eq!(
                        v["error"]["kind"],
                        if invariant {
                            "evaluation"
                        } else {
                            "int_overflow"
                        },
                        "{v}"
                    );
                    assert_eq!(v["stats"]["distinct"], 2, "{v}");
                    assert_eq!(
                        v["stats"]["generated"],
                        if invariant { 2 } else { 3 },
                        "{v}"
                    );
                    return;
                }
                assert_eq!(v["exit_code"], 0, "{v}");
                assert_eq!(v["result"], "ok", "{v}");
                assert_eq!(v["stats"]["distinct"], distinct, "{v}");
                assert_eq!(v["stats"]["generated"], generated, "{v}");
                assert_eq!(v["stats"]["depth"], depth, "{v}");
            },
        );
    }
}

fn java_check(module: &str, expr: &str, compat: bool, code: i32) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let tla = format!(
        "---- MODULE Policy ----\nEXTENDS Integers, {module}\nVARIABLE x\nInit == x = ({expr})\nNext == UNCHANGED x\n====\n"
    );
    fs::write(dir.path().join("Policy.tla"), &tla).unwrap();
    fs::write(dir.path().join("Policy.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir.path())
        .args(["check", "Policy.tla", "--json"]);
    if compat {
        cmd.arg("--tlc-ints");
    }
    let out = cmd.output().unwrap();
    assert_eq!(out.status.code(), Some(code), "{tla} {out:?}");
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["exit_code"], code, "{v}");
    if code == 1 {
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        for key in ["stats", "trace", "violation", "simulation"] {
            assert!(v[key].is_null(), "{v}");
        }
        assert!(!dir.path().join("out.bin").exists());
    }
    v
}

#[test]
fn bitwise_operands_must_fit_java_integers() {
    for expr in [
        "(2147483647 + 1) & (2147483647 + 1)",
        "4294967296 & 4294967296",
        "0 | 4294967296",
        "(2147483647 + 1) ^^ 1",
        "Not(4294967296)",
        "shiftR(4294967296, 1)",
        "shiftR(1, 4294967296)",
    ] {
        java_check("Bitwise", expr, false, 1);
    }
    counts(&java_check("Bitwise", "2147483647 & 1", false, 0), 1);
}

#[test]
fn java_formats_refuse_wide_integers() {
    for (module, expr) in [
        ("TLCExt", "TLCFP(2147483647 + 1)"),
        (
            "IOUtils",
            r#"IOSerialize(2147483647 + 1, "out.bin", FALSE)"#,
        ),
        ("IOUtils", r#"IOSerialize(1..4294967296, "out.bin", FALSE)"#),
        ("IOUtils", r#"atoi("4294967296")"#),
        ("CBOR", "ToCBOR(2147483647 + 1)"),
        (
            "SVG",
            "PointOnLine([x |-> 2147483647 + 1, y |-> 0], [x |-> 0, y |-> 0], 2)",
        ),
    ] {
        java_check(module, expr, false, 1);
    }
}

#[test]
fn wide_fingerprint_interval_has_a_policy_specific_outcome() {
    let expr = "TLCFP(0..2147483647)";
    java_check("TLCExt", expr, false, 1);
    let v = java_check("TLCExt", expr, true, 75);
    assert_eq!(v["result"], "error", "{v}");
    assert_eq!(v["stats"]["generated"], 0, "{v}");
}

#[test]
fn wide_operands_do_not_wrap() {
    for expr in ["-K", "K - 1", "K * (-1)", "K \\div (-1)", "2^63"] {
        run(
            &format!(
                "---- MODULE Policy ----\nEXTENDS Integers\nCONSTANT K\nVARIABLE x\nInit == x = 0\nNext == x' = ({expr})\n====\n"
            ),
            "INIT Init\nNEXT Next\nCONSTANT K = -9223372036854775808\n",
            1,
            255,
            |_| panic!("overflow produced an answer"),
        );
    }
    check_modes(
        r"---- MODULE Policy ----
EXTENDS Integers, FiniteSets
CONSTANT K
VARIABLE x
ASSUME /\ K \in Int
       /\ K \div 3 = -3074457345618258603
       /\ K % 3 = 1
       /\ Cardinality(0..2147483647) = 2147483648
       /\ 1^9223372036854775807 = 1
Init == x = K
Next == UNCHANGED x
====",
        "INIT Init\nNEXT Next\nCONSTANT K = -9223372036854775808\n",
        0,
        255,
        Some((1, 255)),
        |v| counts(v, 1),
    );
}
