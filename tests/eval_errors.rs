//! Errors TLC raises evaluating a spec, told apart from a value outside the state encoding: a
//! false Assert computing a successor or in a `[][A]_v` conjunct (TLC's exit 14, or under
//! `-simulate` and `-dfid` 255 for a successor and 13 for the conjunct), an error computing an
//! initial state (75) and any other error in a `[][A]_v` conjunct (75 for TLC's core
//! evaluator, 255 for a standard module), each with its own JSON kind, message and trace

#[path = "support/harness.rs"]
mod harness;
#[path = "support/pipeline.rs"]
mod pipeline;

use std::process::{Command, Output};

use serde_json::Value;
use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};

use harness::{json, repo, run, stdout};

const ERRORS: &str = "tests/specs/tlc/Errors.tla";

fn check(cfg: &str) -> (Output, Value) {
    let cfg = format!("tests/specs/tlc/{cfg}");
    let out = run(&["check", ERRORS, &cfg, "--cpu", "--json"]);
    let v = json(&out);
    (out, v)
}

#[test]
fn check_rejects_malformed_reports() {
    let mut out = run(&[
        "check",
        "tests/specs/tier0/SymView.tla",
        "--cpu",
        "--cpu-backend",
        harness::AUTO_COLD,
        "--json",
    ]);
    let report = json(&out);
    assert_eq!(out.status.code(), Some(0), "{report}");
    assert_eq!(report["result"], "ok");
    assert_eq!(harness::counts(&report), (101, 101, 101));

    for bad in ["", "{", "{}", "null", "[]", r#"{"result":"ok"} {}"#] {
        out.stdout = bad.as_bytes().to_vec();
        assert!(
            std::panic::catch_unwind(|| json(&out)).is_err(),
            "accepted {bad:?}"
        );
    }
}

/// The values of `x` along the report's trace
fn xs(v: &Value) -> Vec<i64> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect()
}

#[test]
fn a_false_assert_in_next_is_no_encoding_overflow() {
    let (out, v) = check("ErrorsNextAssert.cfg");
    assert_eq!(out.status.code(), Some(14), "{v}");
    assert_eq!(v["exit_code"], 14);
    assert_eq!(v["error"]["kind"], "assert", "{v}");
    assert_eq!(v["error"]["action"], "NextAssert", "{v}");
    assert_eq!(v["error"]["hint"], Value::Null, "{v}");
    assert_eq!(
        v["error"]["message"],
        "The first argument of Assert evaluated to FALSE; the second argument was:\n\"x too big\""
    );
    // TLC's behavior up to the state whose successor fails the Assert
    assert_eq!(xs(&v), [0, 1, 2]);
    assert!(!v.to_string().contains("--int-bits"), "{v}");
}

/// The runner names how a successor failed whether or not it prints the trace that leads to it
#[test]
fn trace_settings_leave_the_failure_as_it_is() {
    for flags in [
        &["--no-trace"][..],
        &["--trace-limit", "1"],
        &["--no-trace", "--tlc-ints"],
        // the other searches name the failure without a trace too
        &["--no-trace", "--dfid", "5"],
        &["--no-trace", "--simulate", "--seed", "1"],
        &["--no-trace", "--continue", "--no-deadlock"],
    ] {
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let out = run(&[
                &[
                    "check",
                    ERRORS,
                    "tests/specs/tlc/ErrorsNextAssert.cfg",
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--json",
                ][..],
                flags,
            ]
            .concat());
            let v = json(&out);
            let at = format!("{flags:?} {backend}");
            // TLC's simulator and -dfid exit 255 for any error computing a successor
            let other = flags.iter().any(|f| *f == "--dfid" || *f == "--simulate");
            assert_eq!(
                out.status.code(),
                Some(if other { 255 } else { 14 }),
                "{at}: {v}"
            );
            assert_eq!(v["error"]["kind"], "assert", "{at}: {v}");
            assert_eq!(v["error"]["hint"], Value::Null, "{at}: {v}");
        }
    }
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let base = [
            "check",
            ERRORS,
            "tests/specs/tlc/ErrorsNextAssert.cfg",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ];
        // TLC -continue prints the Assert, then finds x = 2, whose successor raised before
        // Next generated any, deadlocked, and stops there with exit 11
        let out = run(&[&base[..], &["--no-trace", "--continue"]].concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(11), "{backend}: {v}");
        assert_eq!(v["result"], "deadlock", "{backend}: {v}");
        assert_eq!(v["error"], Value::Null, "{backend}: {v}");
        assert_eq!(v["error_before_stop"]["kind"], "assert", "{backend}: {v}");
        assert_eq!(
            v["error_before_stop"]["hint"],
            Value::Null,
            "{backend}: {v}"
        );
        assert_eq!(v["trace"], Value::Null, "{backend}: {v}");
        assert_eq!(
            v["compiled_bfs"],
            serde_json::json!({"depth": 3, "generated": 3, "distinct": 3, "queue": 0, "init": 1, "init_generated": 1}),
            "{backend}: {v}"
        );
        // the stop's trace has 3 states: --trace-limit hides a longer trace than it allows and
        // keeps TLC's exit code and totals either way
        for (limit, shown) in [("1", None), ("3", Some(3))] {
            let out = run(&[&base[..], &["--continue", "--trace-limit", limit]].concat());
            let v = json(&out);
            let at = format!("{backend} --trace-limit {limit}: {v}");
            assert_eq!(out.status.code(), Some(11), "{at}");
            assert_eq!(v["result"], "deadlock", "{at}");
            assert_eq!(v["error"], Value::Null, "{at}");
            assert_eq!(v["error_before_stop"]["kind"], "assert", "{at}");
            assert_eq!(v["trace"].as_array().map(Vec::len), shown, "{at}");
            assert_eq!(
                v["compiled_bfs"],
                serde_json::json!({"depth": 3, "generated": 3, "distinct": 3, "queue": 0, "init": 1, "init_generated": 1}),
                "{at}"
            );
        }
    }
}

/// A false Assert keeps its kind wherever TLC evaluates it: on a step to a successor the
/// CONSTRAINT prunes and before a later Append past a sequence's capacity, as TLC 2026.12.01
/// exits 14 for each (in a CONSTRAINT, see `an_error_a_constraint_may_raise_is_tier_0s`); TLC
/// 2026.11.28's simulator files one in a `[][A]_v` conjunct with liveness, exit 13
#[test]
fn an_assert_is_one_wherever_tlc_evaluates_it() {
    let tlc = |f: &str| format!("tests/specs/tlc/{f}");
    for (spec, cfg, flags, kind) in [
        ("PrunedAssert.tla", None, &[][..], "action_property_assert"),
        // a simulation checks the step to the pruned successor as the search does, and only the
        // interpreter walks one with a property
        (
            "PrunedAssert.tla",
            None,
            &["--simulate", "--seed", "1"],
            "action_property_assert",
        ),
        (
            "Errors.tla",
            Some("ErrorsActionAssert.cfg"),
            &["--simulate", "--seed", "1"],
            "action_property_assert",
        ),
        ("CutOrder.tla", None, &[], "assert"),
        ("CutOrder.tla", None, &["--int-bits", "32"], "assert"),
    ] {
        for backend in
            crate::harness::active_backends(&["jit", "rustc", "interp", harness::AUTO_COLD])
        {
            let spec = tlc(spec);
            let cfg = cfg.map(tlc);
            let mut args = vec!["check", &spec];
            args.extend(cfg.as_deref());
            args.extend(["--cpu", "--cpu-backend", backend, "--json"]);
            args.extend(flags);
            let out = run(&args);
            let v = json(&out);
            let simulated = flags.contains(&"--simulate");
            if simulated && matches!(backend, "jit" | "rustc") {
                assert_eq!(out.status.code(), Some(1), "{args:?}: {v}");
                assert_eq!(v["result"], "stopped", "{args:?}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{args:?}: {v}");
                assert_eq!(v["trace"], Value::Null, "{args:?}: {v}");
                continue;
            }
            assert_eq!(
                out.status.code(),
                Some(if simulated { 13 } else { 14 }),
                "{args:?}: {v}"
            );
            assert_eq!(v["error"]["kind"], kind, "{args:?}: {v}");
            if simulated {
                assert_eq!(xs(&v), [0, 1, 2], "{args:?}: {v}");
            }
        }
    }
}

/// An error a CONSTRAINT or ACTION_CONSTRAINT raises is TLC's exit 14 with TLC's trace, whose
/// last state is the successor the constraint pruned, on every CPU backend that compiles the
/// constraint; a cold check's tier 0 answers it, and Next's own error beside such a constraint
#[test]
fn an_error_a_constraint_may_raise_is_tier_0s() {
    /// What raised a case's error
    #[derive(Clone, Copy, PartialEq)]
    enum Raiser {
        Constraint,
        /// A constraint whose operators only the interpreter runs
        InterpretedConstraint,
        Next,
    }
    /// A spec, its cfg, the Assert's second argument, TLC's trace of x and what raised the error
    type Case<'a> = (&'a str, Option<&'a str>, &'a str, &'a [i64], Raiser);
    let tlc = |f: &str| format!("tests/specs/tlc/{f}");
    let cases: [Case; 4] = [
        // an Assert in a CONSTRAINT that runs TLC's operators as the CPU explores
        (
            "RuntimeAssert.tla",
            None,
            "state check",
            &[0, 1],
            Raiser::InterpretedConstraint,
        ),
        (
            "ConstraintAssert.tla",
            Some("ConstraintAssertState.cfg"),
            "state check",
            &[0, 1, 2],
            Raiser::Constraint,
        ),
        (
            "ConstraintAssert.tla",
            Some("ConstraintAssertStep.cfg"),
            "step check",
            &[0, 1, 2],
            Raiser::Constraint,
        ),
        // Next's own Assert, beside a CONSTRAINT that could divide by zero but never does
        (
            "NextAssertBesideConstraint.tla",
            None,
            "next check",
            &[0, 1],
            Raiser::Next,
        ),
    ];
    let expect = |args: &[&str], out: &Output, v: &Value, message: &str, trace: &[i64], pruned| {
        assert_eq!(out.status.code(), Some(14), "{args:?}: {v}");
        assert_eq!(v["exit_code"], 14, "{args:?}: {v}");
        assert_eq!(v["error"]["kind"], "assert", "{args:?}: {v}");
        assert_eq!(v["error"]["action"], "Next", "{args:?}: {v}");
        assert_eq!(
            v["error"]["message"],
            format!(
                "The first argument of Assert evaluated to FALSE; the second argument was:\n\"{message}\""
            ),
            "{args:?}: {v}"
        );
        assert_eq!(xs(v), trace, "{args:?}: {v}");
        let last = v["trace"].as_array().and_then(|t| t.last());
        let pruned = if pruned {
            Value::Bool(true)
        } else {
            Value::Null
        };
        assert_eq!(last.map(|s| &s["pruned"]), Some(&pruned), "{args:?}: {v}");
    };
    for (spec, cfg, message, trace, raiser) in cases {
        // the trace ends on the successor a constraint pruned, marked as such
        let pruned = raiser != Raiser::Next;
        let spec = tlc(spec);
        let cfg = cfg.map(tlc);
        let mut args = vec!["check", &spec];
        args.extend(cfg.as_deref());
        args.extend(["--cpu", "--json"]);
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let args = [&args[..], &["--cpu-backend", backend]].concat();
            let out = run(&args);
            let v = json(&out);
            if raiser == Raiser::InterpretedConstraint {
                assert_eq!(out.status.code(), Some(1), "{args:?}: {v}");
                assert_eq!(v["result"], "stopped", "{args:?}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{args:?}: {v}");
                assert_eq!(v["trace"], Value::Null, "{args:?}: {v}");
                continue;
            }
            expect(&args, &out, &v, message, trace, pruned);
            assert_eq!(v["cpu_backend"], backend, "{args:?}: {v}");
        }
        // the bound keeps the check from racing the generator
        let args = [&args[..], &["--no-cache"]].concat();
        let out = harness::tier0(&args)
            .env("WARPSPEC_TIER0_MAX_MS", "600000")
            .output()
            .expect("run warpspec");
        let v = json(&out);
        expect(&args, &out, &v, message, trace, pruned);
        assert_eq!(v["cpu_backend"], "interp", "{args:?}: {v}");
        let how = v["tier0"]["outcome"].as_str();
        match raiser {
            Raiser::Constraint | Raiser::Next => {
                assert_eq!(how, Some("checked"), "{args:?}: {v}");
            }
            // the compiler's refusal can arrive before or after the interpreter's answer
            Raiser::InterpretedConstraint => {
                assert!(matches!(how, Some("checked" | "fallback")), "{args:?}: {v}");
            }
        }
    }
}

/// OpenIntLimit's `y` passes the 5 bits an open integer has, with and without
/// `--no-auto-widen`, before TLC's violation in the 51st state. EncodingOverflow's `x` reaches
/// 40, which its guard proves, so every engine holds it
#[test]
fn an_encoding_overflow_stops_only_a_forced_compiled_check() {
    let check = |spec: &str, backend: &str, tier0: &str, flags: &[&str]| {
        let spec = format!("tests/specs/{spec}.tla");
        let out = harness::warpspec(&["check", &spec, "--cpu", "--json", "--cpu-backend", backend])
            .args(flags)
            .env("WARPSPEC_TIER0", tier0)
            .output()
            .expect("run warpspec");
        let v = json(&out);
        (out, v)
    };
<<<<<<< 8a7564f476a9cb68fcb3bd866ccadc7956451f6e
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (out, v) = check(backend, "off");
        assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{backend}: {v}");
        assert_eq!(
            v["error"]["cause"],
            serde_json::json!({"kind": "int", "at": "x", "detail": "needs 6 integer bits, has 5"}),
            "{backend}: {v}"
        );
        assert_eq!(v["stats"], Value::Null, "{backend}: {v}");
        assert_eq!(v["trace"], Value::Null, "{backend}: {v}");
    }
    for backend in ["interp", "auto"] {
        let (out, v) = check(backend, "off");
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(harness::counts(&v), (41, 41, 41), "{backend}: {v}");
||||||| 7e32ce302
    for backend in ["jit", "rustc"] {
        let (out, v) = check(backend, "off");
        assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{backend}: {v}");
        assert_eq!(
            v["error"]["cause"],
            serde_json::json!({"kind": "int", "at": "x", "detail": "needs 6 integer bits, has 5"}),
            "{backend}: {v}"
        );
        assert_eq!(v["stats"], Value::Null, "{backend}: {v}");
        assert_eq!(v["trace"], Value::Null, "{backend}: {v}");
    }
    for backend in ["interp", "auto"] {
        let (out, v) = check(backend, "off");
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(harness::counts(&v), (41, 41, 41), "{backend}: {v}");
=======
    for flags in [&[][..], &["--no-auto-widen"]] {
        for backend in ["jit", "rustc"] {
            let (out, v) = check("OpenIntLimit", backend, "off", flags);
            assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
            assert_eq!(v["result"], "stopped", "{backend}: {v}");
            assert_eq!(v["error"]["kind"], "encoding_overflow", "{backend}: {v}");
            assert_eq!(v["stats"], Value::Null, "{backend}: {v}");
            assert_eq!(v["violation"], Value::Null, "{backend}: {v}");
            assert_eq!(v["trace"], Value::Null, "{backend}: {v}");
        }
        for (backend, tier0) in [("interp", "off"), ("auto", "off"), ("auto", "on")] {
            let (out, v) = check("OpenIntLimit", backend, tier0, flags);
            assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
            assert_eq!(harness::counts(&v), (51, 51, 51), "{backend}: {v}");
        }
        for backend in ["jit", "rustc", "interp", "auto"] {
            let (out, v) = check("EncodingOverflow", backend, "off", flags);
            assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
            assert_eq!(v["result"], "ok", "{backend}: {v}");
            assert_eq!(harness::counts(&v), (41, 41, 41), "{backend}: {v}");
        }
>>>>>>> 91f62232cf46e4e0d27d8b655573aaa8b28a7d88
    }
}

#[test]
fn an_error_computing_an_initial_state_exits_75() {
    for (cfg, why) in [
        (
            "ErrorsInitAssert.cfg",
            "The first argument of Assert evaluated to FALSE; the second argument was:\n\"no initial state\"",
        ),
        ("ErrorsInitDiv.cfg", "The second argument of \\div is 0."),
    ] {
        let (out, v) = check(cfg);
        assert_eq!(out.status.code(), Some(75), "{cfg}: {v}");
        assert_eq!(v["result"], "error", "{cfg}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{cfg}: {v}");
        assert_eq!(v["error"]["message"], why, "{cfg}: {v}");
    }
}

#[test]
fn an_action_property_error_stops_with_its_trace() {
    // a false Assert on the step to x = 2: TLC's exit 14
    let (out, v) = check("ErrorsActionAssert.cfg");
    assert_eq!(out.status.code(), Some(14), "{v}");
    assert_eq!(v["error"]["kind"], "action_property_assert", "{v}");
    assert_eq!(v["error"]["property"], "ActAssert", "{v}");
    assert_eq!(xs(&v), [0, 1, 2]);

    // a division by zero on the step from x = 1: TLC's exit 255
    let (out, v) = check("ErrorsActionDiv.cfg");
    assert_eq!(out.status.code(), Some(255), "{v}");
    assert_eq!(v["error"]["kind"], "action_property_evaluation", "{v}");
    assert_eq!(v["error"]["property"], "ActDiv", "{v}");
    assert_eq!(xs(&v), [0, 1, 2]);
}

#[test]
fn tlc_frames_the_errors_with_tlcs_codes() {
    let frame_of = |cfg: &str, spec: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-tool", "-config", cfg, spec])
            .env("WARPSPEC_NO_GPU", "1")
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        stdout(&out)
    };
    let frame = |cfg: &str| frame_of(cfg, "tests/specs/tlc/Errors");
    // the behavior up to a step to a successor the CONSTRAINT prunes ends in that successor,
    // as TLC prints it
    let pruned = frame_of(
        "tests/specs/tlc/PrunedAssert.cfg",
        "tests/specs/tlc/PrunedAssert",
    );
    assert!(
        pruned.contains(
            "@!@!@STARTMSG 2121:1 @!@!@\nThe behavior up to this point is:\n@!@!@ENDMSG 2121 @!@!@"
        ),
        "{pruned}"
    );
    for (i, x) in [(1, 0), (2, 1), (3, 2)] {
        let action = if i == 1 {
            "Initial predicate"
        } else {
            "Next line 7, col 9 to line 7, col 27 of module PrunedAssert"
        };
        let state = format!("@!@!@STARTMSG 2217:4 @!@!@\n{i}: <{action}>\nx = {x}\n");
        assert!(pruned.contains(&state), "{state:?} in:\n{pruned}");
    }
    // TLC's EC.TLC_VALUE_ASSERT_FAILED, then the behavior
    let next = frame("ErrorsNextAssert.cfg");
    assert!(
        next.contains(
            "@!@!@STARTMSG 2132:1 @!@!@\nThe first argument of Assert evaluated to FALSE"
        ),
        "{next}"
    );
    assert!(next.contains("@!@!@STARTMSG 2121:1 @!@!@"), "{next}");
    // TLC's EC.TLC_ACTION_PROPERTY_EVALUATION_FAILED
    let action = frame("ErrorsActionAssert.cfg");
    assert!(
        action.contains("@!@!@STARTMSG 2113:1 @!@!@\nEvaluating action property ActAssert failed.\n@!@!@STARTMSG 2132:0 @!@!@\nThe first argument of Assert evaluated to FALSE; the second argument was:\n\"x' = 2\"\n@!@!@ENDMSG 2132 @!@!@\n@!@!@ENDMSG 2113 @!@!@"),
        "{action}"
    );
    assert!(action.contains("@!@!@STARTMSG 2121:1 @!@!@"), "{action}");
    // the totals TLC closes with, as it ends with them after any error
    for frame in [
        "@!@!@STARTMSG 2190:0 @!@!@\nFinished computing initial states: 1 distinct state generated",
        "@!@!@STARTMSG 2199:0 @!@!@\n3 states generated, 3 distinct states found, 0 states left on queue.",
        "@!@!@STARTMSG 2194:0 @!@!@\nThe depth of the complete state graph search is 3.",
    ] {
        assert!(action.contains(frame), "{frame:?} in:\n{action}");
    }
    let div = frame("ErrorsActionDiv.cfg");
    assert!(
        div.contains("@!@!@STARTMSG 2199:0 @!@!@\n3 states generated, 3 distinct states found, 0 states left on queue."),
        "{div}"
    );
}

#[test]
fn unreachable_i64_min_div_and_mod_neg_one_compile_and_check_cleanly() {
    let dir = tempfile::tempdir().expect("tempdir");
    let cases = [
        (
            "DivConstNegOne",
            r#"---- MODULE DivConstNegOne ----
EXTENDS Integers
VARIABLES x, flag, out
Init == x = 1073741824 /\ flag = 0 /\ out = 0
Next ==
    /\ x' = x
    /\ flag' = flag
    /\ out' = IF flag = 1 THEN (((x * x) * (-8)) \div (-1)) ELSE 0
====
"#,
        ),
        (
            "ModConstNegOne",
            r#"---- MODULE ModConstNegOne ----
EXTENDS Integers
VARIABLES x, flag, out
Init == x = 1073741824 /\ flag = 0 /\ out = 0
Next ==
    /\ x' = x
    /\ flag' = flag
    /\ out' = IF flag = 1 THEN (((x * x) * (-8)) % (-1)) ELSE 0
====
"#,
        ),
        (
            "DivVarNegOne",
            r#"---- MODULE DivVarNegOne ----
EXTENDS Integers
VARIABLES x, d, flag, out
Init == x = 1073741824 /\ d = -1 /\ flag = 0 /\ out = 0
Next ==
    /\ x' = x
    /\ d' = d
    /\ flag' = flag
    /\ out' = IF flag = 1 THEN (((x * x) * (-8)) \div d) ELSE 0
====
"#,
        ),
        (
            "ModVarNegOne",
            r#"---- MODULE ModVarNegOne ----
EXTENDS Integers
VARIABLES x, d, flag, out
Init == x = 1073741824 /\ d = -1 /\ flag = 0 /\ out = 0
Next ==
    /\ x' = x
    /\ d' = d
    /\ flag' = flag
    /\ out' = IF flag = 1 THEN (((x * x) * (-8)) % d) ELSE 0
====
"#,
        ),
    ];

    for (name, spec_src) in cases {
        let spec_path = dir.path().join(format!("{name}.tla"));
        let cfg_path = dir.path().join(format!("{name}.cfg"));
        let cfg = "INIT Init\nNEXT Next\n";
        std::fs::write(&spec_path, spec_src).expect("write spec");
        std::fs::write(&cfg_path, cfg).expect("write cfg");

        let fixture = pipeline::Fixture::load(name, spec_src, cfg).unwrap();
        let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let package = fixture
            .compile(request, Default::default())
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        let lir = package.lir().expect("verdict module");
        let rust = warpspec_lir::rust_emit::emit_rust(lir).expect("Rust code generation");
        assert!(!rust.trim().is_empty(), "{name}: empty Rust source");
        let lower = |dialect| warpspec_lir::lower_module(lir.clone(), name, dialect).unwrap();
        let cuda_lowered = lower(warpspec_lir::Dialect::Cuda);
        let msl = lower(warpspec_lir::Dialect::Msl);
        assert_eq!(msl.meta().words as u64, lir.meta.words);
        let cuda_model =
            warpspec_cuda::Model::from_runnable(&cuda_lowered.into_runnable()).unwrap();
        let kernels = warpspec_cuda::compile_direct(&cuda_model, "sm_89", None)
            .unwrap_or_else(|e| panic!("{name}: direct PTX lowering failed: {e}"));
        assert!(kernels.ptx().is_some());

        let compiled = warpspec_cranelift::CompiledModel::compile(lir)
            .unwrap_or_else(|e| panic!("{name}: Cranelift JIT compile failed: {e}"));
        let counts = warpspec_cranelift::bfs::search(&compiled);
        assert_eq!(
            counts,
            warpspec_cranelift::bfs::Counts {
                distinct: 1,
                generated: 2,
                depth: 1,
                stop: None,
            },
            "{name}: unexpected Cranelift JIT BFS counts"
        );

        // force each compiler so the interpreter cannot mask a failure
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let out = harness::warpspec(&[
                "check",
                spec_path.to_str().expect("spec path"),
                cfg_path.to_str().expect("cfg path"),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .env("WARPSPEC_TIER0", "off")
            .output()
            .expect("run warpspec");
            assert_eq!(
                out.status.code(),
                Some(0),
                "{name} ({backend}): status={:?} stderr={}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            );
            let v = json(&out);
            assert_eq!(v["result"], "ok", "{name} ({backend}): {v}");
            assert_eq!(v["stats"]["distinct"], 1, "{name} ({backend}): {v}");
            assert_eq!(v["stats"]["generated"], 2, "{name} ({backend}): {v}");
            assert_eq!(v["stats"]["depth"], 1, "{name} ({backend}): {v}");
        }
    }
}

#[test]
fn div_and_mod_neg_one_reachable_semantics_match_tlc() {
    let dir = tempfile::tempdir().expect("tempdir");

    // normal `\div (-1)` negates values cleanly on JIT, rustc, interpreter, and cold auto
    let ok_spec = dir.path().join("DivNegOneOk.tla");
    let ok_cfg = dir.path().join("DivNegOneOk.cfg");
    std::fs::write(
        &ok_spec,
        r#"---- MODULE DivNegOneOk ----
EXTENDS Integers
VARIABLES x, y
Init == x \in {-7, -1, 0, 1, 5} /\ y = 0
Next == x' = x /\ y' = x \div (-1)
Inv == y = 0 \/ y = -x
====
"#,
    )
    .expect("write spec");
    std::fs::write(&ok_cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write cfg");
    for (backend, want_engine) in harness::active_rows(
        [
            ("jit", Some("jit")),
            ("rustc", Some("rustc")),
            ("interp", Some("interp")),
            (harness::AUTO_COLD, None),
        ],
        |row| row.0,
    ) {
        let out = harness::warpspec(&[
            "check",
            ok_spec.to_str().expect("spec"),
            ok_cfg.to_str().expect("cfg"),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ])
        .output()
        .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        if let Some(engine) = want_engine {
            assert_eq!(v["cpu_backend"], engine, "{backend}: {v}");
        } else {
            assert!(
                matches!(v["cpu_backend"].as_str(), Some("interp" | "jit")),
                "{backend}: {v}"
            );
        }
        assert_eq!(v["stats"]["distinct"], 9, "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 14, "{backend}: {v}");
    }

    // reachable `x % (-1)` still fails with TLC's module error (exit 255), not a trap
    let mod_err_spec = dir.path().join("ModNegOneErr.tla");
    let mod_err_cfg = dir.path().join("ModNegOneErr.cfg");
    std::fs::write(
        &mod_err_spec,
        r#"---- MODULE ModNegOneErr ----
EXTENDS Integers
VARIABLES x
Init == x = 5
Next == x' = x % (-1)
====
"#,
    )
    .expect("write spec");
    std::fs::write(&mod_err_cfg, "INIT Init\nNEXT Next\n").expect("write cfg");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = harness::warpspec(&[
            "check",
            mod_err_spec.to_str().expect("spec"),
            mod_err_cfg.to_str().expect("cfg"),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ])
        .env("WARPSPEC_TIER0", "off")
        .output()
        .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(255), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{backend}: {v}");
    }
}
