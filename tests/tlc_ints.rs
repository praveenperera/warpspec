//! `--tlc-ints` end to end: TLC's 32-bit integer errors, reported with TLC's message and exit
//! code by `warpspec check --tlc-ints` on the Cranelift JIT and the rustc runner, and by
//! `warpspec tlc`, on the models in `tests/specs/tlc_ints`
//!
//! The exit codes and messages in `CASES` are TLC's (2026.12.01, rev faafd17). `the_errors_are_tlcs`
//! runs TLC on every case and checks them

#[path = "support/harness.rs"]
mod harness;
#[path = "support/live_tlc.rs"]
mod live_tlc;

use std::process::{Command, Output};

use harness::{AUTO_COLD, counts, json, repo, run, stdout};

const DIR: &str = "tests/specs/tlc_ints";

/// One model: its module and cfg, TLC's exit code, the report's `error.kind` and what TLC's
/// error says, if the check fails
struct Case {
    spec: &'static str,
    cfg: &'static str,
    exit: i32,
    error: Option<Error>,
}

/// A failed check's error
struct Error {
    /// The JSON report's `error.kind`
    kind: &'static str,
    /// What an overflow was computing, the JSON report's `error.computing`
    computing: Option<&'static str>,
    /// TLC's message, which TLC and `warpspec tlc` print
    message: &'static str,
}

const fn case(cfg: &'static str, exit: i32, error: Option<Error>) -> Case {
    Case {
        spec: "Overflow",
        cfg,
        exit,
        error,
    }
}

const fn overflow(computing: &'static str, message: &'static str) -> Option<Error> {
    Some(Error {
        kind: "int_overflow",
        computing: Some(computing),
        message,
    })
}

const CASES: &[Case] = &[
    // in an action, TLC's general error
    case(
        "Add",
        255,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    case(
        "Sub",
        255,
        overflow("-2147483648-1", "Overflow when computing -2147483648-1"),
    ),
    case(
        "Mul",
        255,
        overflow("100000*100000", "Overflow when computing 100000*100000"),
    ),
    case("Pow", 255, overflow("2^31", "Overflow when computing 2^31")),
    case(
        "Pow63",
        255,
        overflow("2^63", "Overflow when computing 2^63"),
    ),
    case(
        "Neg",
        255,
        overflow("--2147483648", "Overflow when computing --2147483648"),
    ),
    case(
        "Div",
        255,
        overflow(
            "-2147483648 \\div -1",
            "Overflow when computing -2147483648 \\div -1",
        ),
    ),
    case(
        "ZeroPow",
        255,
        Some(Error {
            kind: "int_error",
            computing: None,
            message: "0^0 is undefined.",
        }),
    ),
    case(
        "NegExp",
        255,
        Some(Error {
            kind: "int_error",
            computing: None,
            message: "The second argument of ^ should be a natural number, but instead it is:\n-1",
        }),
    ),
    // in the second action of a composition and a branch the level picks (in an
    // ACTION_CONSTRAINT, see `an_overflow_in_an_action_constraint_is_tlcs_error`)
    case(
        "Cdot",
        255,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    case(
        "Level",
        255,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    // computing the initial states, including an invariant or a property on one
    case(
        "InitOver",
        75,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    case(
        "InvInit",
        75,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    case(
        "PropInit",
        75,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    ),
    // an invariant or a property on a state the search reached
    case(
        "InvLater",
        76,
        overflow(
            "2147483647+1",
            "Evaluating invariant Inv failed.\nOverflow when computing 2147483647+1",
        ),
    ),
    case(
        "PropLater",
        76,
        overflow(
            "2147483647+1",
            "Evaluating invariant Prop failed.\nOverflow when computing 2147483647+1",
        ),
    ),
    // within TLC's integers, past warpspec's default room
    case("Count", 0, None),
    // a numeral past TLC's integers, in a definition nothing uses or in the cfg
    Case {
        spec: "Big",
        cfg: "Big",
        exit: 255,
        error: Some(Error {
            kind: "number_too_big",
            computing: None,
            message: "TLC can't handle a number this big.\n2147483648",
        }),
    },
    Case {
        spec: "BigCfg",
        cfg: "BigCfg",
        exit: 255,
        error: Some(Error {
            kind: "number_too_big",
            computing: None,
            message: "TLC threw an unexpected exception.",
        }),
    },
];

fn spec(c: &Case) -> String {
    format!("{DIR}/{}.tla", c.spec)
}

fn cfg(c: &Case) -> String {
    format!("{DIR}/{}.cfg", c.cfg)
}

/// `warpspec check --tlc-ints --json` on the CPU backend `backend`, with `extra` flags
fn check(c: &Case, backend: &str, extra: &[&str]) -> Output {
    let mut args = vec![
        "check",
        "--cpu",
        "--cpu-backend",
        backend,
        "--tlc-ints",
        "--json",
    ];
    args.extend(extra);
    let (spec, cfg) = (spec(c), cfg(c));
    args.splice(1..1, [spec.as_str(), cfg.as_str()]);
    run(&args)
}

/// TLC counts (distinct, generated, depth) and the integer in each trace state, none where a
/// check on an initial state fails to evaluate, which TLC reports without a trace
fn expected(cfg: &str) -> ((u64, u64, u64), &'static [i32]) {
    match cfg {
        "Count" => ((101, 101, 101), &[]),
        "InitOver" => ((0, 0, 0), &[]),
        "Level" | "InvLater" | "PropLater" => ((2, 2, 2), &[i32::MAX - 1, i32::MAX]),
        "Cdot" => ((1, 2, 1), &[i32::MAX]),
        "Constr" => ((1, 2, 1), &[i32::MAX, i32::MAX]),
        "Add" => ((1, 1, 1), &[i32::MAX]),
        "InvInit" | "PropInit" => ((1, 1, 1), &[]),
        "Neg" | "Sub" | "Div" => ((1, 1, 1), &[i32::MIN]),
        "Mul" => ((1, 1, 1), &[100000]),
        "Pow" | "Pow63" | "NegExp" | "ZeroPow" => ((1, 1, 1), &[0]),
        _ => panic!("no TLC search for {cfg}"),
    }
}

fn assert_check(c: &Case, backend: &str, extra: &[&str]) {
    let out = check(c, backend, extra);
    let v = json(&out);
    let at = format!("{} on {backend}: {v}", c.cfg);
    assert_eq!(out.status.code(), Some(c.exit), "{at}");
    assert_eq!(v["exit_code"], c.exit, "{at}");
    let (totals, trace) = expected(c.cfg);
    assert_eq!(counts(&v), totals, "{at}");
    assert!(v["auto_widen"].is_null(), "{at}");
    if trace.is_empty() || extra.contains(&"--no-trace") {
        assert!(v["trace"].is_null(), "{at}");
    } else {
        let states = v["trace"].as_array().unwrap_or_else(|| panic!("{at}"));
        assert_eq!(states.len(), trace.len(), "{at}");
        for (state, x) in states.iter().zip(trace) {
            assert_eq!(state["vars"]["x"], *x, "{at}");
        }
        if c.cfg == "Constr" {
            assert_eq!(states[1]["action"], "Stay");
            assert_eq!(states[1]["pruned"], true);
        }
    }
    if let Some(e) = &c.error {
        let site = match c.cfg {
            "InitOver" => "init",
            "InvInit" | "PropInit" | "InvLater" | "PropLater" => "invariant",
            _ => "next",
        };
        assert_eq!(v["result"], "error", "{at}");
        assert_eq!(v["error"]["kind"], e.kind, "{at}");
        assert_eq!(v["error"]["site"], site, "{at}");
        assert_eq!(v["error"]["computing"].as_str(), e.computing, "{at}");
        let message = e
            .computing
            .map(|x| format!("Overflow when computing {x}"))
            .unwrap_or_else(|| e.message.to_owned());
        assert_eq!(v["error"]["message"], message, "{at}");
        match c.cfg {
            "InvInit" | "InvLater" => assert_eq!(v["error"]["invariant"], "Inv"),
            "PropInit" | "PropLater" => assert_eq!(v["error"]["invariant"], "Prop"),
            "InitOver" => {
                assert_eq!(
                    harness::closing(&v).get("init"),
                    Some(&serde_json::Value::Null),
                    "{at}"
                );
            }
            "Cdot" => assert_eq!(v["error"]["action"], "CdotNext"),
            "Constr" => assert_eq!(v["error"]["action"], "Stay"),
            action => assert_eq!(v["error"]["action"], action, "{at}"),
        }
    } else {
        assert_eq!(v["result"], "ok");
        assert!(v["error"].is_null());
    }
}

#[test]
fn arithmetic_errors_are_not_layout_failures() {
    for c in CASES.iter().filter(|c| c.spec == "Overflow") {
        for backend in [AUTO_COLD, "interp"] {
            assert_check(c, backend, &[]);
        }
        // the compiler keeps no level of a step for `TLCGet`
        if c.cfg != "Level" {
            for backend in crate::harness::active_backends(&["jit", "rustc"]) {
                assert_check(c, backend, &[]);
            }
        }
    }
}

#[test]
fn no_trace_keeps_the_error_and_counts() {
    let constraint = case(
        "Constr",
        255,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    );
    for backend in [AUTO_COLD, "interp"] {
        assert_check(&constraint, backend, &[]);
        assert_check(&constraint, backend, &["--no-trace"]);
    }
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        assert_check(&CASES[0], backend, &["--no-trace", "--no-auto-widen"]);
    }
}

#[test]
fn an_oversized_numeral_is_a_startup_error_before_layout() {
    let schema = serde_json::from_str(include_str!("../docs/schema/check-v1.json")).unwrap();
    let validator = jsonschema::draft202012::new(&schema).unwrap();
    for c in CASES.iter().filter(|c| c.spec != "Overflow") {
        for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
            let out = check(c, backend, &[]);
            let v = json(&out);
            validator.validate(&v).unwrap();
            assert_eq!(out.status.code(), Some(c.exit), "{v}");
            assert_eq!(v["result"], "error");
            assert_eq!(v["exit_code"], 255);
            assert_eq!(v["error"]["kind"], "number_too_big");
            assert_eq!(v["error"]["numeral"], "2147483648");
            assert_eq!(
                v["error"]["site"],
                if c.spec == "Big" { "spec" } else { "cfg" }
            );
            assert_eq!(v["error"].get("invariant"), Some(&serde_json::Value::Null));
            assert!(
                v["error"]["message"]
                    .as_str()
                    .unwrap()
                    .starts_with(c.error.as_ref().unwrap().message)
            );
            assert!(v["stats"].is_null() && v["trace"].is_null());
        }
    }
}

#[test]
fn full_width_sequence_values_keep_tlc_counts() {
    for (name, totals, backends) in [
        ("Log", (4, 4, 4), &[AUTO_COLD, "interp", "jit", "rustc"][..]),
        ("WideFallback", (1, 2, 1), &[AUTO_COLD, "interp"][..]),
    ] {
        for backend in crate::harness::active_backends(backends) {
            let out = run(&[
                "check",
                &format!("{DIR}/{name}.tla"),
                "--cpu",
                "--cpu-backend",
                backend,
                "--tlc-ints",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{v}");
            assert_eq!(counts(&v), totals);
            assert!(v["error"].is_null() && v["trace"].is_null());
        }
    }
}

#[test]
fn warpspec_tlc_uses_tlcs_integers() {
    for c in CASES.iter().filter(|c| c.spec == "Overflow") {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-config", &format!("{}.cfg", c.cfg), c.spec])
            .env("WARPSPEC_NO_GPU", "1")
            .current_dir(repo().join(DIR))
            .output()
            .unwrap();
        let text = format!("{}{}", stdout(&out), String::from_utf8_lossy(&out.stderr));
        assert_eq!(out.status.code(), Some(c.exit), "{text}");
        let ((distinct, generated, _), trace) = expected(c.cfg);
        assert!(
            text.contains(&format!(
                "{generated} states generated, {distinct} distinct states found"
            )),
            "{text}"
        );
        if let Some(error) = &c.error {
            for line in error.message.lines() {
                assert!(text.contains(line), "{line}: {text}");
            }
        }
        // TLC prints no behavior when evaluation fails during initial state generation
        if c.exit == 75 {
            assert!(!text.contains("State 1:"), "{text}");
            continue;
        }
        for x in trace {
            assert!(text.contains(&format!("x = {x}")), "{text}");
        }
    }
}

<<<<<<< HEAD
/// `warpspec tlc` on `cfg` of Overflow, and what it prints
fn tlc(cfg: &str, flags: &[&str]) -> (Option<i32>, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("tlc")
        .args(flags)
        .args(["-config", &format!("{cfg}.cfg"), "Overflow"])
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(repo().join(DIR))
        .output()
        .unwrap();
    (out.status.code(), stdout(&out))
}

/// TLC overflows in the ACTION_CONSTRAINT `x' + 1 > 0` on the successor x = 2147483647, traces
/// it as Stay's error and counts that successor
#[test]
fn an_overflow_in_an_action_constraint_is_tlcs_error() {
    let (code, text) = tlc("Constr", &[]);
    assert_eq!(code, Some(255), "{text}");
    let stay = "<Stay line 23, col 9 to line 23, col 19 of module Overflow>";
    assert!(
        text.contains(&format!(
            "Error: Overflow when computing 2147483647+1\n\
             Error: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 2147483647\n\n\
             State 2: {stay}\nx = 2147483647\n"
        )),
        "{text}"
    );
    assert!(
        text.contains("2 states generated, 1 distinct states found"),
        "{text}"
    );
    // a compiled search, which keeps no trace here, gives the same error and counts
    let constr = case(
        "Constr",
        255,
        overflow("2147483647+1", "Overflow when computing 2147483647+1"),
    );
    assert_check(&constr, "jit", &["--no-trace"]);
}

/// The frames TLC (2026.11.28) prints for each error under `-tool`: its general error holds an
/// overflow computing the initial states, the invariant's error holds it on a later state, and
/// in an action it stands alone
#[test]
fn tool_frames_the_overflow_as_tlc_does() {
    let frame = |code: u16, class: u8, text: &str| {
        format!("@!@!@STARTMSG {code}:{class} @!@!@\n{text}\n@!@!@ENDMSG {code} @!@!@\n")
    };
    let says = "Overflow when computing 2147483647+1";
    let nested = frame(2178, 0, says);
    let nested = nested.trim_end();
    let initial = frame(1000, 1, nested);
    let later = |name: &str| {
        frame(
            2111,
            1,
            &format!("Evaluating invariant {name} failed.\n{nested}"),
        )
    };
    let exponent = "The second argument of ^ should be a natural number, but instead it is:\n-1";
    for (cfg, exit, want) in [
        ("InitOver", 75, initial.clone()),
        ("InvInit", 75, initial.clone()),
        ("PropInit", 75, initial),
        ("InvLater", 76, later("Inv")),
        ("PropLater", 76, later("Prop")),
        ("Add", 255, frame(2178, 1, says)),
        ("Constr", 255, frame(2178, 1, says)),
        ("ZeroPow", 255, frame(2180, 1, "0^0 is undefined.")),
        ("NegExp", 255, frame(2169, 1, exponent)),
    ] {
        let (code, text) = tlc(cfg, &["-tool"]);
        assert_eq!(code, Some(exit), "{cfg}: {text}");
        assert!(text.contains(&want), "{cfg}: want\n{want}\nin\n{text}");
    }
}

/// TLC's jar, when it is at hand
fn tlc_jar() -> Option<PathBuf> {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("tools/tla2tools.jar"));
    let java = Command::new("java").arg("-version").output();
    (jar.is_file() && java.is_ok_and(|o| o.status.success())).then_some(jar)
}

||||||| 3e86a7b80
/// TLC's jar, when it is at hand
fn tlc_jar() -> Option<PathBuf> {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("tools/tla2tools.jar"));
    let java = Command::new("java").arg("-version").output();
    (jar.is_file() && java.is_ok_and(|o| o.status.success())).then_some(jar)
}

=======
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
#[test]
fn the_errors_are_tlcs() {
    let Some(jar) = live_tlc::jar() else {
        return;
    };
    let meta = tempfile::tempdir().expect("a temporary directory");
    std::thread::scope(|s| {
        let runs: Vec<_> = CASES
            .iter()
            .map(|c| {
                let (jar, meta) = (jar, meta.path());
                s.spawn(move || {
                    // TLC composes actions under the property its own tests set
                    let out = Command::new("java")
                        .arg("-Dtlc2.tool.impl.Tool.cdot=true")
                        .arg("-cp")
                        .arg(jar)
                        .args(["tlc2.TLC", "-noGenerateSpecTE", "-workers", "1", "-metadir"])
                        .arg(meta.join(c.cfg))
                        .args(["-config", &format!("{}.cfg", c.cfg)])
                        .arg(format!("{DIR}/{}", c.spec))
                        .current_dir(repo())
                        .output()
                        .expect("run TLC");
                    (c, out)
                })
            })
            .collect();
        for r in runs {
            let (c, out) = r.join().expect("TLC finished");
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(c.exit), "TLC {}: {text}", c.cfg);
            if let Some(e) = &c.error {
                assert!(
                    text.contains(&format!("Error: {}", e.message)),
                    "TLC {}: {text}",
                    c.cfg
                );
            }
        }
    });
}

#[test]
fn wide_sequence_in_an_arena_keeps_full_width_counters() {
    for backend in ["interp", AUTO_COLD] {
        let out = run(&[
            "check",
            &format!("{DIR}/WideLift.tla"),
            &format!("{DIR}/WideLift.cfg"),
            "--cpu",
            "--cpu-backend",
            backend,
            "--tlc-ints",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        assert_eq!(counts(&v), (3, 3, 3));
        let states = v["trace"].as_array().unwrap();
        assert_eq!(states.len(), 3);
        for (i, state) in states.iter().enumerate() {
            assert_eq!(state["vars"]["x"], i * 1024, "{backend}: {v}");
        }
        assert_eq!(states[2]["vars"]["log"][1]["e"], 1024, "{backend}: {v}");
    }
}

#[test]
fn a_fault_before_the_first_state_does_not_repeat_startup() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("InitialFault.tla");
    std::fs::write(
        &spec,
        r#"---- MODULE InitialFault ----
EXTENDS Integers, TLC
VARIABLE x
ASSUME PrintT("startup")
Init == x = 2147483647 + 1
Next == UNCHANGED x
===="#,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("InitialFault.cfg"),
        "INIT Init\nNEXT Next\n",
    )
    .unwrap();
    for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc", "interp"]) {
        let out = run(&[
            "check",
            spec.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--tlc-ints",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "{v}");
        assert_eq!(v["error"]["kind"], "int_overflow");
        assert_eq!(v["error"]["site"], "init");
        assert_eq!(
            v["error"]["message"],
            "Overflow when computing 2147483647+1"
        );
        assert_eq!(v["prints"], serde_json::json!([r#""startup""#]));
        assert_eq!(counts(&v), (0, 0, 0));
        assert!(v["trace"].is_null());
    }
}

#[test]
fn wide_fallback_keeps_tlc_counts_on_jit() {
    for backend in [AUTO_COLD, "interp", "jit"] {
        let out = run(&[
            "check",
            &format!("{DIR}/WideFallback.tla"),
            &format!("{DIR}/WideFallback.cfg"),
            "--cpu",
            "--cpu-backend",
            backend,
            "--tlc-ints",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["exit_code"], 0, "{backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
        assert!(
            v["error"].is_null() && v["trace"].is_null(),
            "{backend}: {v}"
        );
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "{backend}: {v}");
        }
    }
}

#[test]
fn no_trace_keeps_add_and_inv_later_verdicts_on_jit() {
    for name in ["Add", "InvLater"] {
        let c = CASES.iter().find(|c| c.cfg == name).unwrap();
        for backend in [AUTO_COLD, "interp", "jit"] {
            assert_check(c, backend, &["--no-trace"]);
            if backend == "jit" {
                let v = json(&check(c, backend, &["--no-trace"]));
                assert_eq!(v["cpu_backend"], "jit", "{name}: {v}");
            }
        }
    }
}
