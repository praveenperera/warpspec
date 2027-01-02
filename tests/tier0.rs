//! The tier-0 interpreter end to end: a cold check runs in process with no generator, a
//! search past the interpreter's limits goes to the compiled model, a compiled check that
//! the generator refuses or whose encoding overflows past every widening falls back to the
//! interpreter, and `--cpu-backend interp` forces it
//!
//! The models in `tests/specs/tier0` use what the compiled model cannot hold (LAMBDA,
//! `Seq(Int)`, `SUBSET` of a variable, records of different shapes, domains that grow per
//! key, a counter with no bound) and carry TLC's counts (2026.12.01, rev faafd17)

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;
use std::process::{Command, Output};

use serde_json::Value;

use harness::{ProbeOutrun, counts, json, probe_answered, tier0 as raced, warpspec};

const DIR: &str = "tests/specs/tier0";

fn spec(name: &str) -> String {
    format!("{DIR}/{name}.tla")
}

/// A check with tier 0 on and bounded at ten minutes, which keeps it from racing the generator:
/// the interpreter settles whatever it can, however fast the machine compiles the model
fn tier0(args: &[&str]) -> Command {
    let mut cmd = raced(args);
    cmd.env("WARPSPEC_TIER0_MAX_MS", "600000");
    cmd
}

/// A cold `--cpu --json` check of `name` with tier 0 on and the environment `env`
fn cold(name: &str, env: &[(&str, &str)]) -> Output {
    let s = spec(name);
    let mut cmd = tier0(&["check", &s, "--cpu", "--no-cache", "--json"]);
    cmd.envs(env.iter().copied());
    cmd.output().expect("run warpspec")
}

fn outcome(v: &Value) -> &str {
    v["tier0"]["outcome"].as_str().unwrap_or("none")
}

/// How many native code images the code cache under `dir` holds
fn code_images(dir: &Path) -> usize {
    let Ok(entries) = std::fs::read_dir(dir.join("v1/code")) else {
        return 0;
    };
    entries
        .map(|entry| entry.expect("a cache entry").path())
        .filter(|path| path.extension().is_some_and(|e| e == "wscode"))
        .count()
}

/// Checks that the interpreter gave the answer of a check [`tier0`] bounds: it finished, or the
/// generator compiling beside it declined the model first and left the check to it
fn assert_interpreted(v: &Value, at: &str) {
    assert_eq!(v["cpu_backend"], "interp", "{at}");
    let kind = v["tier0"]["fallback_kind"].as_str();
    assert!(
        matches!(
            (outcome(v), kind),
            ("checked", None) | ("fallback", Some("declined"))
        ),
        "{at}"
    );
}

/// Checks that a run stopped with a typed refusal and no part of an answer
fn assert_refused(out: &Output, v: &Value, at: &str) {
    assert_eq!(out.status.code(), Some(1), "{at}");
    assert_eq!(v["result"], "stopped", "{at}");
    let reason = v["error"]["reason"].as_str();
    assert!(matches!(reason, Some("unsupported" | "unsettled")), "{at}");
    for part in ["stats", "verdict", "violation", "trace", "stopped_bfs"] {
        assert!(v[part].is_null(), "{part}: {at}");
    }
}

/// Models the interpreter checks and the compiled model refuses or cannot hold, with TLC's
/// distinct and generated states and depth
const PASSING: &[(&str, (u64, u64, u64))] = &[
    // LAMBDA arguments, operator parameters, recursion over one, SelectSeq
    ("Lambda", (3, 3, 3)),
    // Seq(Int), Nat, SUBSET of a variable, Nat \ seen
    ("Unbounded", (6, 7, 6)),
    // acc[g][n] with inner domains 1..g
    ("Ledger", (64, 193, 7)),
    // acc[g][n] with inner domains that grow from {}
    ("GrowingDomains", (28, 58, 4)),
    // a variable holding records of different shapes
    ("Messages", (4, 13, 2)),
    // SYMMETRY over a union of Permutations sets, which TLC closes into a group
    ("SymUnion", (4, 7, 3)),
    // the cfg's `Seq <- Short` and `Nat <- Small`, which bound the sequences
    ("StandardReplace", (13, 22, 3)),
    // membership in a filter of a function set, whose P divides by zero on members TLC never
    // tests (TLC 2026.12.07)
    ("LazyFilter", (2, 3, 2)),
    // DyadicRationals!Reduce as TLC's Java computes it, Half(Zero) included (TLC 2026.12.07)
    ("Dyadic", (4, 5, 4)),
    // UndirectedGraphs!ConnectedComponents as TLC's Java computes it, whose definition
    // quantifies over Seq(S) (TLC 2026.12.07)
    ("Components", (4, 9, 3)),
    // a record in no empty domain, an empty bag's, BagRemove's, <<>>'s or 1..0 (TLC
    // 2026.12.07)
    ("EmptyDomain", (2, 3, 2)),
];

#[test]
fn cold_auto_uses_the_default_tier_limits_and_engine() {
    let mut cmd = warpspec(&[
        "check",
        &spec("Lambda"),
        "--cpu",
        "--cpu-backend",
        harness::AUTO_COLD,
        "--json",
    ]);
    for name in [
        "WARPSPEC_CPU_BACKEND",
        "WARPSPEC_TIER0",
        "WARPSPEC_TIER0_RACE",
        "WARPSPEC_TIER0_MAX_STATES",
        "WARPSPEC_TIER0_MAX_MS",
        "WARPSPEC_NO_GPU",
    ] {
        assert!(
            cmd.get_envs()
                .any(|(key, value)| key == name && value.is_none()),
            "{name}"
        );
    }
    let out = cmd.output().unwrap();
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (3, 3, 3));
    probe_answered(&v, ProbeOutrun::Compiled, "Lambda");
}

#[test]
fn a_cold_check_runs_in_process_without_the_generator() {
    let out = cold("Lambda", &[]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(outcome(&v), "checked", "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(counts(&v), (3, 3, 3));
}

#[test]
fn the_interpreter_reaches_tlcs_counts_where_the_compiled_model_cannot() {
    for &(name, want) in PASSING {
        let v = json(&cold(name, &[]));
        assert_eq!(v["result"], "ok", "{name}: {v}");
        assert_interpreted(&v, &format!("{name}: {v}"));
        assert_eq!(counts(&v), want, "{name}");
    }
}

#[test]
fn a_violation_past_the_compiled_encoding_is_tlcs() {
    // on the JIT alone and with no widening the compiled model stops at x = 32 with an
    // encoding overflow
    let s = spec("Runaway");
    let out = warpspec(&[
        "check",
        &s,
        "--cpu-backend",
        "jit",
        "--cpu",
        "--no-cache",
        "--json",
        "--no-auto-widen",
    ])
    .output()
    .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
    for part in ["stats", "verdict", "violation", "trace"] {
        assert!(v[part].is_null(), "{part}: {v}");
    }

    // cold, the interpreter finds TLC's violation; promoted at once, the compiled check
    // overflows, widens and finds it on the JIT, a record of the promotion kept through the
    // reruns, and with widening off falls back to the interpreter
    let promote = ("WARPSPEC_TIER0_MAX_STATES", "1");
    for (env, widen, how, backend, kind) in [
        (None, true, "checked", "interp", Value::Null),
        (Some(promote), true, "promoted", "jit", Value::Null),
        (
            Some(promote),
            false,
            "fallback",
            "interp",
            "encoding".into(),
        ),
    ] {
        let mut cmd = tier0(&["check", &s, "--cpu", "--no-cache", "--json"]);
        cmd.envs(env);
        if !widen {
            cmd.arg("--no-auto-widen");
        }
        let out = cmd.output().expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(outcome(&v), how, "{v}");
        assert_eq!(v["cpu_backend"], backend, "{v}");
        assert_eq!(v["tier0"]["fallback_kind"], kind, "{v}");
        let widenings = v["auto_widen"]["steps"].as_array().map_or(0, Vec::len);
        assert_eq!(widenings > 0, backend == "jit", "{v}");
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 41, "TLC's trace has 41 states");
        assert_eq!(trace[40]["vars"]["x"], 40);
        assert_eq!(trace[40]["vars"]["log"].as_array().map(Vec::len), Some(40));
    }
}

#[test]
fn an_overflow_past_every_widening_falls_back_to_tlcs_verdict() {
    // promoted at once, the compiled check widens --seq-words to 16, the most it gives, and
    // still overflows, so tier 0 checks it; on the JIT alone the overflow stands
    let s = spec("PastRoom");
    for (tier0_on, code, how) in [(true, 12, "fallback"), (false, 1, "none")] {
        let mut cmd = tier0(&["check", &s, "--cpu", "--no-cache", "--json"]);
        cmd.env("WARPSPEC_TIER0_MAX_STATES", "1");
        if !tier0_on {
            cmd.args(["--cpu-backend", "jit"]);
        }
        let out = cmd.output().expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(code), "{v}");
        assert_eq!(outcome(&v), how, "{v}");
        let widened: Vec<Option<u64>> = v["auto_widen"]["steps"]
            .as_array()
            .expect("the widenings")
            .iter()
            .map(|step| step["to"]["seq_words"].as_u64())
            .collect();
        assert_eq!(widened, [Some(4), Some(8), Some(16)], "{v}");
        assert!(
            v["auto_widen"]["refused"]
                .as_str()
                .is_some_and(|r| r.contains("--seq-words is already 16")),
            "{v}"
        );
        if tier0_on {
            assert_eq!(v["cpu_backend"], "interp", "{v}");
            assert_eq!(v["tier0"]["fallback_kind"], "encoding", "{v}");
            assert_eq!(v["violation"]["property"], "Inv", "{v}");
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 41, "TLC's trace has 41 states");
            assert_eq!(trace[40]["vars"]["s"].as_array().map(Vec::len), Some(40));
            assert_eq!(trace[40]["vars"]["s"][39], 2147483647);
        } else {
            assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
        }
    }
}

#[test]
fn a_long_sequence_violates_as_in_tlc_on_every_tier() {
    // cold, promoted at once, and compiled with tier 0 off
    let s = spec("PastWidest");
    let promote = ("WARPSPEC_TIER0_MAX_STATES", "1");
    for (env, how, totals) in [
        (&[][..], None, "stopped_bfs"),
        (&[promote][..], Some("promoted"), "compiled_bfs"),
        (
            &[promote, ("WARPSPEC_TIER0", "off")][..],
            Some("none"),
            "compiled_bfs",
        ),
    ] {
        let mut cmd = tier0(&["check", &s, "--cpu", "--no-cache", "--json"]);
        cmd.envs(env.iter().copied());
        let out = cmd.output().expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{v}");
        match how {
            None => assert_eq!(outcome(&v), "checked", "{v}"),
            Some(how) => {
                assert_eq!(outcome(&v), how, "{v}");
                assert_eq!(v["cpu_backend"], "jit", "{v}");
            }
        }
        for count in ["generated", "distinct", "depth"] {
            assert_eq!(v[totals][count], 111, "{count}: {v}");
        }
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 111, "TLC's trace has 111 states");
        assert_eq!(trace[110]["vars"]["s"].as_array().map(Vec::len), Some(110));
        assert_eq!(trace[110]["vars"]["s"][109], 763);
    }
}

#[test]
fn a_compiled_check_the_generator_refuses_falls_back() {
    // a limit of one state promotes every check, so the compiled model runs first
    let promote = [("WARPSPEC_TIER0_MAX_STATES", "1")];
    for (module, how, kind, backend) in [
        // the generator holds Seq(Int) and Nat
        ("Unbounded", "promoted", None, "jit"),
        // it declines a cfg's `Seq <- Short` and UndirectedGraphs's Java method
        ("StandardReplace", "fallback", Some("declined"), "interp"),
        ("Components", "fallback", Some("declined"), "interp"),
        // the JIT stops at DyadicRationals's Java method
        ("Dyadic", "fallback", Some("unsupported"), "interp"),
    ] {
        let &(name, want) = (PASSING.iter())
            .find(|(name, _)| *name == module)
            .expect("a passing model");
        let v = json(&cold(name, &promote));
        assert_eq!(v["result"], "ok", "{name}: {v}");
        assert_eq!(outcome(&v), how, "{name}: {v}");
        assert_eq!(v["tier0"]["fallback_kind"].as_str(), kind, "{name}: {v}");
        assert_eq!(v["cpu_backend"], backend, "{name}: {v}");
        assert_eq!(counts(&v), want, "{name}");
    }
}

/// A PROPERTY's state predicate fails on an initial state and its `[][A]_v` on a step, as
/// TLC reports them: exit 13, named for the definition the conjunct is the body of. The
/// interpreter alone answers so, and so does whichever tier wins the race of a default check
#[test]
fn property_conjuncts_are_checked_as_tlc_checks_them() {
    let p = spec("Properties");
    for (cfg, kind, name, last) in [
        ("PropertiesAction", "action", "Small", (3, 0)),
        ("PropertiesInitial", "initial", "YZero", (0, 1)),
    ] {
        let cfg = format!("{DIR}/{cfg}.cfg");
        let args = ["check", &p, &cfg, "--cpu", "--no-cache", "--json"];
        for (mut cmd, tiers) in [
            (tier0(&args), &["checked"][..]),
            (raced(&args), &["checked", "fallback", "promoted"]),
        ] {
            let out = cmd.output().expect("run warpspec");
            let v = json(&out);
            assert_eq!(out.status.code(), Some(13), "{cfg}: {v}");
            assert!(tiers.contains(&outcome(&v)), "{cfg}: {v}");
            assert_eq!(v["violation"]["kind"], kind, "{cfg}: {v}");
            assert_eq!(v["violation"]["property"], name, "{cfg}: {v}");
            let trace = v["trace"].as_array().expect("a trace");
            let end = &trace[trace.len() - 1]["vars"];
            assert_eq!(
                (&end["x"], &end["y"]),
                (&last.0.into(), &last.1.into()),
                "{cfg}: {v}"
            );
        }
    }
}

#[test]
fn a_search_past_the_limit_is_promoted_to_the_compiled_model() {
    let v = json(&cold("Ledger", &[("WARPSPEC_TIER0_MAX_STATES", "5")]));
    assert_eq!(outcome(&v), "promoted", "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(counts(&v), (64, 193, 7));
    assert_eq!(v["tier0"]["reason"], "more than 5 distinct states", "{v}");
    assert!(
        v["tier0"]["seconds"].as_f64().is_some_and(|s| s > 0.0),
        "{v}"
    );
}

#[test]
fn forced_interpreter_checks_without_a_limit() {
    // forced, it checks with no limit
    let out = tier0(&[
        "check",
        &spec("Ledger"),
        "--cpu-backend",
        "interp",
        "--json",
    ])
    .env("WARPSPEC_TIER0_MAX_STATES", "5")
    .output()
    .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(counts(&v), (64, 193, 7));
}

/// A cfg replacing a standard operator (`+ <- Left`, `++ <- +`) or replacing by one of
/// another arity (`Id <- Len`, which TLC holds as a Java method whose arity it never checks),
/// or naming a SPECIFICATION the spec lacks beside an INVARIANT TLC checks first, is no cfg
/// error of TLC's: every backend gives TLC's exit, and its counts or its error
#[test]
fn a_cfg_replacing_standard_operators_is_no_cfg_error() {
    enum Tlc {
        Pass((u64, u64, u64)),
        Error(i32, &'static str, &'static str),
    }
    for (spec, cfg, tlc) in [
        ("StandardOverride", "StandardOverride", Tlc::Pass((1, 2, 1))),
        ("CfgSymbols", "CfgSymbolsStandardRhs", Tlc::Pass((3, 4, 3))),
        (
            "StandardAssume",
            "StandardAssume",
            Tlc::Error(
                10,
                "assumption",
                "Assumption line 6, col 8 to line 6, col 16 of module StandardAssume is false",
            ),
        ),
        (
            "InvalidInvariant",
            "InvalidInvariantTemporal",
            Tlc::Error(
                76,
                "invariant_level",
                "The invariant Boxed is not a state predicate (one with no primes or temporal operators).",
            ),
        ),
        (
            "cases/standard_named_rhs_arity/M",
            "cases/standard_named_rhs_arity/M",
            Tlc::Pass((1, 2, 1)),
        ),
    ] {
        let (s, c) = (
            format!("tests/specs/tlc/{spec}.tla"),
            format!("tests/specs/tlc/{cfg}.cfg"),
        );
        for backend in ["interp", "auto", "jit"] {
            let flags = ["--cpu", "--cpu-backend", backend, "--no-cache", "--json"];
            let out = tier0(&[&["check", &s, &c], &flags[..]].concat())
                .output()
                .expect("run warpspec");
            let v = json(&out);
            let at = format!("{cfg} on {backend}: {v}");
            match tlc {
                Tlc::Pass(want) => {
                    assert_eq!(out.status.code(), Some(0), "{at}");
                    assert_eq!(v["result"], "ok", "{at}");
                    assert_eq!(counts(&v), want, "{at}");
                }
                Tlc::Error(code, kind, message) => {
                    assert_eq!(out.status.code(), Some(code), "{at}");
                    assert_eq!(v["error"]["kind"], kind, "{at}");
                    assert_eq!(v["error"]["message"], message, "{at}");
                }
            }
        }
    }
}

/// The invariant excludes 5 from `Nat` under `Nat <- Small`, but Java IsABag accepts a count
/// of 5 (TLC 2026.12.12, exit 0, 4 generated, 3 distinct, depth 3, no trace)
#[test]
fn a_replacement_of_nat_with_bags_in_scope_matches_tlc() {
    let s = spec("StandardReplaceBags");
    for backend in ["interp", "auto", "jit"] {
        let out = tier0(&[
            "check",
            &s,
            "--cpu",
            "--cpu-backend",
            backend,
            "--no-cache",
            "--json",
        ])
        .env("WARPSPEC_TIER0_MAX_MS", "600000")
        .output()
        .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        if backend == "jit" {
            assert!(v["tier0"].is_null(), "{backend}: {v}");
            assert_eq!(v["cpu_backend"], "jit", "{backend}: {v}");
        } else {
            assert_eq!(outcome(&v), "checked", "{backend}: {v}");
            assert_eq!(v["cpu_backend"], "interp", "{backend}: {v}");
        }
        assert_eq!(counts(&v), (3, 4, 3), "{backend}: {v}");
        assert!(v["trace"].is_null(), "{backend}: {v}");
    }
}

/// A cfg value scoped to a module, `X = [M] 5`, reaches M's X and every INSTANCE copy of it
/// whatever the copy substitutes, as TLC gives it (2026.12.07: both cfgs pass, 2 distinct and
/// 3 generated states, where each invariant fails on the other's values)
#[test]
fn a_module_scoped_cfg_value_reaches_every_copy_of_the_definition() {
    let s = format!("{DIR}/Scoped/Scoped.tla");
    for cfg in ["Scoped", "Unscoped"] {
        let c = format!("{DIR}/Scoped/{cfg}.cfg");
        let out = tier0(&["check", &s, &c, "--cpu-backend", "interp", "--json"])
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{cfg}: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "{cfg}");
    }
}

/// TLC 2026.11.28 computes a constant INVARIANT at startup and refuses the cfg where the value
/// is not TRUE, a value that is no Boolean too ("The invariant of Two is equal to 2", exit 151),
/// before it computes a state
#[test]
fn a_constant_invariant_that_is_no_boolean_refuses_the_cfg() {
    let (s, c) = (
        "tests/specs/tlc/cases/invariant_constant_nonbool/M.tla",
        "tests/specs/tlc/cases/invariant_constant_nonbool/M.cfg",
    );
    for backend in ["interp", "auto"] {
        let out = tier0(&[
            "check",
            s,
            c,
            "--cpu",
            "--cpu-backend",
            backend,
            "--no-cache",
            "--json",
        ])
        .output()
        .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(151), "{backend}: {v}");
        let msg = v["error"]["message"].as_str().expect("a message");
        assert!(
            msg.contains("The invariant of Two is equal to 2"),
            "{backend}: {msg}"
        );
    }
    // TLC 2026.11.28 refuses each cfg kind the same way; a body that is a bare numeral is no
    // operator application, which TLC fails on the first state instead (`StateConstraintInt`)
    let dir = tempfile::tempdir().expect("temp dir");
    for (def, entry, want) in [
        (
            "D == 1 + 1",
            "CONSTRAINT D",
            "The constraint of D is equal to 2",
        ),
        (
            "D == 1 + 1",
            "ACTION_CONSTRAINT D",
            "The action constraint of D is equal to 2",
        ),
        (
            "D == 1 + 1",
            "PROPERTY D",
            "The property of D is equal to 2",
        ),
        (
            "D == {1}",
            "INVARIANT D",
            "The invariant of D is equal to {1}",
        ),
        (
            "D == ~TRUE",
            "CONSTRAINT D",
            "The constraint of D is equal to FALSE",
        ),
    ] {
        let tla = dir.path().join("M.tla");
        let cfg = dir.path().join("M.cfg");
        std::fs::write(
            &tla,
            format!(
                "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\n{def}\n====\n"
            ),
        )
        .expect("write the module");
        std::fs::write(&cfg, format!("INIT Init\nNEXT Next\n{entry}\n")).expect("write the cfg");
        for backend in ["interp", "auto"] {
            let out = tier0(&["check"])
                .arg(&tla)
                .arg(&cfg)
                .args(["--cpu", "--cpu-backend", backend, "--no-cache", "--json"])
                .output()
                .expect("run warpspec");
            let v = json(&out);
            assert_eq!(out.status.code(), Some(151), "{entry} on {backend}: {v}");
            assert_eq!(v["error"]["message"], want, "{entry} on {backend}: {v}");
        }
    }
}

#[test]
fn a_warm_cache_runs_the_compiled_model() {
    let dir = harness::target().join("cli-test-tier0-cache");
    let _ = std::fs::remove_dir_all(&dir);
    let s = spec("Ledger");
    let run = |tier0_on: &str| {
        // a cache of its own, which the first run fills
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["check", &s, "--cpu", "--json", "--cache-dir"])
            .arg(&dir)
            .env("WARPSPEC_TIER0", tier0_on)
            .current_dir(harness::repo())
            .output()
            .expect("run warpspec");
        json(&out)
    };
    run("off");
    let v = run("on");
    assert_eq!(v["cache"]["hit"], true, "{v}");
    assert_eq!(outcome(&v), "none", "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// The default backend never runs cargo or rustc: with `CARGO` and `RUSTC` pointing nowhere,
/// no toolchain on `PATH`, and a `cargo` and `rustc` there that record being run, a model the
/// JIT runs, one it cannot (a VIEW), one whose encoding overflows and one both tiers refuse
/// all finish without either
#[cfg(unix)]
#[test]
fn the_default_backend_never_runs_cargo_or_rustc() {
    use std::os::unix::fs::PermissionsExt;

    let dir = harness::target().join("cli-test-no-rust");
    let _ = std::fs::remove_dir_all(&dir);
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).expect("create the fake toolchain's directory");
    let ran = dir.join("ran");
    for tool in ["cargo", "rustc"] {
        let p = bin.join(tool);
        let script = format!("#!/bin/sh\necho {tool} >> '{}'\nexit 1\n", ran.display());
        std::fs::write(&p, script).expect("write a fake tool");
        std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o755))
            .expect("make the fake tool executable");
    }
    // the PATH without any directory that holds a real cargo or rustc
    let path = std::env::var_os("PATH").unwrap_or_default();
    let kept = std::env::split_paths(&path)
        .filter(|d| !d.join("cargo").exists() && !d.join("rustc").exists());
    let path = std::env::join_paths(std::iter::once(bin.clone()).chain(kept)).expect("a PATH");

    let check = |args: &[&str], env: &[(&str, &str)]| {
        let mut cmd = tier0(args);
        cmd.env("PATH", &path)
            .env("CARGO", "/nonexistent/cargo")
            .env("RUSTC", "/nonexistent/rustc")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .envs(env.iter().copied());
        let out = cmd.output().expect("run warpspec");
        (out.status.code(), json(&out))
    };
    let promote = [("WARPSPEC_TIER0_MAX_STATES", "1")];
    // a debug build on a slow runner can pass tier 0's default time limit on these small
    // models, so the checks meant to stay on tier 0 raise it, while the toolchain stays as
    // strict
    let stay = [("WARPSPEC_TIER0_MAX_MS", "600000")];
    let countdown = "tests/specs/Countdown.tla";

    // the JIT, past tier 0's limit
    let ledger = spec("Ledger");
    let (code, v) = check(
        &["check", &ledger, "--cpu", "--no-cache", "--json"],
        &promote,
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(
        (outcome(&v), &v["cpu_backend"]),
        ("promoted", &"jit".into()),
        "{v}"
    );
    assert_eq!(counts(&v), (64, 193, 7));

    // a VIEW, cold on tier 0 and past the limit on the JIT: TLC's counts either way
    let view = "tests/specs/CountdownView.cfg";
    for (env, how, backend) in [
        (&stay[..], "checked", "interp"),
        (&promote[..], "promoted", "jit"),
    ] {
        let (code, v) = check(
            &["check", countdown, view, "--cpu", "--no-cache", "--json"],
            env,
        );
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(
            (outcome(&v), &v["cpu_backend"]),
            (how, &backend.into()),
            "{v}"
        );
        assert_eq!(counts(&v), (2, 3, 2));
    }

    // an encoding overflow: TLC's violation, widened on the JIT, and with widening off from
    // the interpreter
    let runaway = spec("Runaway");
    for (extra, how, backend, kind) in [
        (None, "promoted", "jit", Value::Null),
        (
            Some("--no-auto-widen"),
            "fallback",
            "interp",
            "encoding".into(),
        ),
    ] {
        let mut args = vec!["check", &runaway, "--cpu", "--no-cache", "--json"];
        args.extend(extra);
        let (code, v) = check(&args, &promote);
        assert_eq!(code, Some(12), "{v}");
        assert_eq!(
            (outcome(&v), &v["cpu_backend"]),
            (how, &backend.into()),
            "{v}"
        );
        assert_eq!(v["tier0"]["fallback_kind"], kind, "{v}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(41), "{v}");
    }

    // a variable held as handles into the interned arena, whose members of different kinds the
    // JIT will not order, cold on tier 0 and handed back to it: TLC's counts either way
    for (env, how) in [(&stay[..], "checked"), (&promote[..], "fallback")] {
        let (code, v) = check(
            &[
                "check",
                "specs/regress/InternSym.tla",
                "--cpu",
                "--no-cache",
                "--json",
            ],
            env,
        );
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(outcome(&v), how, "{v}");
        assert_eq!(v["cpu_backend"], "interp", "{v}");
        assert_eq!(counts(&v), (31, 86, 3), "{v}");
    }

    // liveness under a VIEW, on tier 0 and past its limit on the JIT, without reaching for
    // rustc
    let live = "tests/specs/CountdownViewLive.cfg";
    for (env, how, backend) in [
        (&stay[..], "checked", "interp"),
        (&promote[..], "promoted", "jit"),
    ] {
        let (code, v) = check(
            &["check", countdown, live, "--cpu", "--no-cache", "--json"],
            env,
        );
        assert_eq!(code, Some(13), "{v}");
        assert_eq!(outcome(&v), how, "{v}");
        assert_eq!(v["cpu_backend"], backend, "{v}");
        assert_eq!(v["violation"]["property"], "Done", "{v}");
        assert_eq!(counts(&v), (2, 3, 2), "{v}");
    }

    // a SYMMETRY both tiers refuse stops the check before either runs, without reaching for rustc
    let (code, v) = check(
        &[
            "check",
            "crates/interp/tests/specs/NotPerm.tla",
            "--cpu",
            "--no-cache",
            "--json",
        ],
        &[],
    );
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
    assert_eq!(outcome(&v), "none", "{v}");

    assert!(
        !ran.exists(),
        "the default backend ran {}",
        std::fs::read_to_string(&ran).unwrap_or_default()
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// The review repros in `interp/tests/specs` the generator had wrong too: each tier, forced,
/// gives TLC's exit code and the property or error TLC names, so a promoted check agrees
/// with a cold one, or the generator refuses the model
#[test]
fn both_tiers_agree_with_tlc_on_the_review_repros() {
    const SPECS: &str = "crates/interp/tests/specs";
    // (module, cfg, extra flag, TLC's exit, the violated property or the error's text)
    let cases: &[(&str, &str, Option<&str>, i32, &str)] = &[
        ("SelectorReplaced", "SelectorReplaced", None, 12, "Inv"),
        ("PropBox", "PropBox", None, 12, "Safe"),
        ("PropInline", "PropInline", None, 12, "Prop"),
        (
            "MixedProp",
            "MixedProp",
            Some("--skip-liveness"),
            12,
            "Safe",
        ),
        ("AssertMsg", "AssertMsg", None, 75, "Inv"),
        (
            "ConstInit",
            "ConstInit",
            None,
            151,
            "The initial predicate Init cannot be a constant.",
        ),
        (
            "ConstNext",
            "ConstNext",
            None,
            151,
            "The next state action Next cannot be a constant.",
        ),
        (
            "ConstInvBad",
            "ConstInvBad",
            None,
            151,
            "The invariant of Inv is equal to FALSE",
        ),
        ("InitDup", "InitDup", None, 0, ""),
        ("NativeOverride", "NativeOverride", None, 12, "Inv"),
        ("LabelUnusedPass", "LabelUnusedPass", None, 12, "Inv"),
        (
            "AssertNext",
            "AssertNext",
            None,
            14,
            "The first argument of Assert evaluated to FALSE; the second argument was:\n\"bad\"",
        ),
    ];
    for &(module, cfg, flag, code, what) in cases {
        for backend in ["interp", "jit"] {
            let (s, c) = (
                format!("{SPECS}/{module}.tla"),
                format!("{SPECS}/{cfg}.cfg"),
            );
            let mut args = vec!["check", &s, &c, "--cpu", "--no-cache", "--json"];
            args.extend(["--cpu-backend", backend]);
            args.extend(flag);
            let out = tier0(&args).output().expect("run warpspec");
            let v = json(&out);
            let at = format!("{cfg} under {backend}: {v}");
            // the generator refuses a label whose name TLC resolves again at each use
            if (module, backend) == ("LabelUnusedPass", "jit") {
                assert_refused(&out, &v, &at);
                continue;
            }
            assert_eq!(out.status.code(), Some(code), "{at}");
            match code {
                0 => assert_eq!(counts(&v), (3, 8, 1), "{at}"),
                12 => assert_eq!(v["violation"]["property"], what, "{at}"),
                75 => assert_eq!(v["error"]["invariant"], what, "{at}"),
                _ => assert_eq!(v["error"]["message"], what, "{at}"),
            }
        }
    }

    // TLC cannot tell whether `Nat \ Nat` is finite, so Inv fails to evaluate on the initial
    // state (exit 75, 1 generated, 1 distinct, 1 left, depth 1)
    let infinite_diff = format!("{SPECS}/InfiniteDiff.tla");
    for backend in ["auto", "interp"] {
        let mut args = vec!["check", &infinite_diff, "--cpu", "--no-cache", "--json"];
        args.extend(["--cpu-backend", backend]);
        let out = tier0(&args).output().expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "{backend}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{backend}: {v}");
        let stopped =
            ["generated", "distinct", "queue", "depth"].map(|k| v["stopped_bfs"][k].as_u64());
        assert_eq!(stopped, [Some(1); 4], "{backend}: {v}");
        assert_interpreted(&v, &format!("{backend}: {v}"));
    }
}

/// Repros where the interpreter once passed where TLC fails: the default backend, cold, gives
/// TLC's verdict wherever the JIT does, and the interpreter forced gives it or refuses
#[test]
fn every_tier_gives_tlcs_verdict_or_refuses_on_the_r6_repros() {
    const SPECS: &str = "crates/interp/tests/specs";
    // (module, TLC's exit, the violated property or the cfg error, the backends that refuse it)
    let every = &["auto", "interp", "jit"][..];
    let cases: &[(&str, i32, &str, &[&str])] = &[
        // a helper's LOCAL Len, through EXTENDS, a bare INSTANCE and a LOCAL INSTANCE
        ("LocalLen", 12, "Inv", &[]),
        ("LocalLenInst", 12, "Inv", &[]),
        ("LocalInstLen", 12, "Inv", &[]),
        // a function's entries TLC never applies run no TLCSet. The generator refuses one in an
        // invariant, unless an initial state violates it already
        ("LazyFalsePass", 12, "Inv", &[]),
        ("LazyFalseFail", 0, "", &["jit"]),
        // TLC fails to list Nat \ Nat (exit 75)
        ("InfiniteEq", 75, "", every),
        // TLC fails on a local TLAPS's ASSUME (exit 10)
        ("ShadowTlaps/ShadowTlaps", 10, "", every),
        (
            "NoVars",
            151,
            "The initial predicate Init cannot be a constant.",
            &[],
        ),
    ];
    for &(module, code, what, refusing) in cases {
        for backend in ["auto", "interp", "jit"] {
            let (s, c) = (
                format!("{SPECS}/{module}.tla"),
                format!("{SPECS}/{module}.cfg"),
            );
            let args = [
                "check",
                &s,
                &c,
                "--cpu",
                "--no-cache",
                "--json",
                "--cpu-backend",
                backend,
            ];
            let out = tier0(&args).output().expect("run warpspec");
            let v = json(&out);
            let at = format!("{module} under {backend}: {v}");
            if refusing.contains(&backend) {
                assert_refused(&out, &v, &at);
                continue;
            }
            assert_eq!(out.status.code(), Some(code), "{at}");
            match code {
                0 => assert_eq!(counts(&v), (1, 2, 1), "{at}"),
                12 => assert_eq!(v["violation"]["property"], what, "{at}"),
                _ => assert_eq!(v["error"]["message"], what, "{at}"),
            }
            if backend == "auto" && code != 151 {
                assert_interpreted(&v, &at);
            }
        }
    }
}

/// The options either tier would refuse are refused before tier 0 runs, and nothing is
/// written
#[test]
fn tier0_refuses_the_options_the_compiled_tier_refuses() {
    let dir = tempfile::tempdir().expect("temp dir");
    let same = dir.path().join("trace.out");
    let same = same.to_str().expect("utf-8 temp dir");
    let spill = dir.path().join("spill");
    let spill = spill.to_str().expect("utf-8 temp dir");
    let s = spec("Lambda");
    for (extra, why) in [
        (
            vec!["--dump-trace-json", same, "--dump-trace-tla", same],
            "would both be written to",
        ),
        (vec!["--lib", "/nonexistent-lib-dir"], "is not a directory"),
        (vec!["--compact", "1"], "--compact takes 16..=2^32 buckets"),
    ] {
        for backend in ["interp", "auto", "jit"] {
            let mut args = vec!["check", &s, "--cpu", "--no-cache", "--json"];
            args.extend(["--cpu-backend", backend]);
            args.extend(&extra);
            let out = tier0(&args).output().expect("run warpspec");
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{backend} {extra:?}: {v}");
            assert_eq!(v["error"]["kind"], "usage", "{backend} {extra:?}: {v}");
            let message = v["error"]["message"].as_str().expect("a message");
            assert!(message.contains(why), "{backend} {extra:?}: {message}");
            assert!(v["tier0"].is_null(), "{backend} {extra:?}: {v}");
        }
    }
    assert!(!dir.path().join("trace.out").exists());

    // a directory that exists is searched, and a spilled check may skip liveness
    let modules = dir.path().to_str().expect("utf-8 temp dir");
    for extra in [
        &["--lib", modules][..],
        &["--skip-liveness", "--spill", spill],
    ] {
        let out = tier0(&[&["check", &s, "--cpu", "--no-cache", "--json"], extra].concat())
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{extra:?}: {v}");
        assert_eq!(counts(&v), (3, 3, 3), "{extra:?}: {v}");
    }
}

/// What one tier answers on a review repro
#[derive(Clone, Copy, Debug)]
enum Answer {
    /// TLC's pass with its distinct, generated and depth
    Pass((u64, u64, u64)),
    /// TLC's violation of the property, with the trace's values of `x`
    Violation(&'static str, &'static [&'static str]),
    /// TLC's error exit with the trace's values of `x`, `null` for one Next left unassigned
    Error(i32, &'static [&'static str]),
    /// TLC's config error
    Config(&'static str),
    /// a refusal with no part of an answer
    Refused,
}

/// Repros where a tier once answered unlike TLC: each tier gives TLC's exit code, counts or
/// trace, or refuses
/// TLC's split into actions stops at `[A]_x`, so the step it violates `Safe` on is named for
/// Next, the action holding it, on every backend, not for the A inside it
#[test]
fn a_square_action_keeps_the_name_of_the_action_holding_it() {
    let s = "crates/interp/tests/specs/SquareLabel.tla";
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        let out = tier0(&[
            "check",
            s,
            "--cpu",
            "--no-cache",
            "--json",
            "--cpu-backend",
            backend,
        ])
        .output()
        .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["trace"][1]["action"], "Next", "{backend}: {v}");
    }
}

#[test]
fn every_tier_gives_tlcs_verdict_or_refuses_on_the_r9_repros() {
    use Answer::{Config, Error, Pass, Refused, Violation};
    const SPECS: &str = "crates/interp/tests/specs";
    let skip: &[&str] = &["--skip-liveness"];
    let forall = Violation(
        "line 5, col 26 to line 5, col 34 of module SkipForall",
        &["0"],
    );
    let param = Violation("Check", &["0"]);
    let local = Violation("P", &["0"]);
    // (module, extra flags, interp, auto, jit), confirmed with TLC 2026.12.01
    let cases: &[(&str, &[&str], Answer, Answer, Answer)] = &[
        // once every variable is assigned TLC evaluates the rest of Next as a Boolean, so a
        // fork there yields one successor and only the disjuncts up to one that holds run
        (
            "AfterAssigned",
            &[],
            Violation("Inv", &["0", "1", "2"]),
            Violation("Inv", &["0", "1", "2"]),
            Refused,
        ),
        (
            "NextEffectsPass",
            &[],
            Pass((2, 3, 2)),
            Pass((2, 3, 2)),
            Refused,
        ),
        (
            "NextAfterPlain",
            &[],
            Pass((1, 2, 1)),
            Pass((1, 2, 1)),
            Pass((1, 2, 1)),
        ),
        (
            "PlainOr",
            &[],
            Pass((1, 2, 1)),
            Pass((1, 2, 1)),
            Pass((1, 2, 1)),
        ),
        (
            "CompletesForAll",
            &[],
            Pass((1, 2, 1)),
            Pass((1, 2, 1)),
            Pass((1, 2, 1)),
        ),
        (
            "UniversalErr",
            &[],
            Pass((1, 2, 1)),
            Pass((1, 2, 1)),
            Pass((1, 2, 1)),
        ),
        // TLC's split into actions stops at `[A]_x`, so every tier names the step Next
        (
            "SquareLabel",
            &[],
            Violation("Safe", &["0", "1"]),
            Violation("Safe", &["0", "1"]),
            Violation("Safe", &["0", "1"]),
        ),
        // a cfg replacement that reaches itself under UNCHANGED, which TLC overflows its
        // stack on (exit 255), stops every tier cleanly
        ("RecursiveUnchanged", &[], Refused, Refused, Refused),
        // a SYMMETRY member that merges a and b, by which TLC misses Safe's violation on a -> b
        ("NotPerm", &[], Refused, Refused, Refused),
        // TLC still checks these invariants when liveness is skipped
        ("SkipForall", skip, forall, forall, forall),
        ("SkipParam", skip, param, param, param),
        ("SkipLet", skip, local, local, local),
        // a VIEW reads TLCGet("level") of the successor it fingerprints
        (
            "FiniteViewLevel",
            &[],
            Pass((3, 4, 3)),
            Pass((3, 4, 3)),
            Refused,
        ),
        // a constant conjunct of the SPECIFICATION
        (
            "InitSpecFalse",
            &[],
            Config("The spec is trivially false because FALSE is false."),
            Config("The spec is trivially false because FALSE is false."),
            Config("The spec is trivially false because FALSE is false."),
        ),
        (
            "SpecFalseDef",
            &[],
            Config("The spec is trivially false because CF is false."),
            Config("The spec is trivially false because CF is false."),
            Config("The spec is trivially false because CF is false."),
        ),
        (
            "SpecConstant",
            &[],
            Config("The configuration file did not specify the initial state predicate."),
            Config("The configuration file did not specify the initial state predicate."),
            Config("The configuration file did not specify the initial state predicate."),
        ),
        // a constant conjunct TLC reads by its value rather than as an initial predicate, and
        // TLC's order: the INVARIANTs' values, the SPECIFICATION, then the PROPERTYs' values
        (
            "SpecFalseTyped",
            &[],
            Config("The spec is trivially false because CF is false."),
            Config("The spec is trivially false because CF is false."),
            Config("The spec is trivially false because CF is false."),
        ),
        (
            "NoVarFalse",
            &[],
            Config("The spec is trivially false because FALSE is false."),
            Config("The spec is trivially false because FALSE is false."),
            Config("The spec is trivially false because FALSE is false."),
        ),
        (
            "NoVarNoInit",
            &[],
            Pass((0, 0, 0)),
            Pass((0, 0, 0)),
            Pass((0, 0, 0)),
        ),
        (
            "SpecOrderInv",
            &[],
            Config("The invariant of Inv is equal to FALSE"),
            Config("The invariant of Inv is equal to FALSE"),
            Config("The invariant of Inv is equal to FALSE"),
        ),
        (
            "SpecOrderProp",
            &[],
            Config("The spec is trivially false because FALSE is false."),
            Config("The spec is trivially false because FALSE is false."),
            Config("The spec is trivially false because FALSE is false."),
        ),
        (
            "NoInitProp",
            &[],
            Config("The property of P is equal to FALSE"),
            Config("The property of P is equal to FALSE"),
            Config("The property of P is equal to FALSE"),
        ),
        // the cfg cannot name another module's LOCAL definition
        (
            "LocalCfg",
            &[],
            Config(
                "The invariant Hidden specified in the configuration file\nis not defined in the specification.",
            ),
            Config(
                "The invariant Hidden specified in the configuration file\nis not defined in the specification.",
            ),
            Config(
                "The invariant Hidden specified in the configuration file\nis not defined in the specification.",
            ),
        ),
        // TLC traces both failures into the successor and distinguishes division by zero
        // (exit 255) from a non-Boolean constraint (exit 75)
        (
            "ConstraintError",
            &[],
            Error(255, &["0", "1"]),
            Error(255, &["0", "1"]),
            Error(255, &["0", "1"]),
        ),
        (
            "ConstraintFlag",
            &[],
            Error(75, &["0", "1"]),
            Error(75, &["0", "1"]),
            Error(75, &["0", "1"]),
        ),
        // TLC traces the successor Next left incomplete, which the compiled tiers, with no
        // null in a state, refuse
        (
            "ImpliedAssign",
            &[],
            Error(75, &["0", "1", "2", "null"]),
            Error(75, &["0", "1", "2", "null"]),
            Refused,
        ),
        // a cfg value outranks the invariant it names
        (
            "CfgValuedDef",
            &[],
            Pass((1, 2, 1)),
            Pass((1, 2, 1)),
            Pass((1, 2, 1)),
        ),
        // PROPERTIES are checked in the cfg's order, so the first box TLC checks fails
        (
            "PropOrderNamed",
            &[],
            Violation("A", &["0"]),
            Violation("A", &["0"]),
            Violation("A", &["0"]),
        ),
    ];
    for &(module, flags, interp, auto, jit) in cases {
        for (backend, answer) in [("interp", interp), ("auto", auto), ("jit", jit)] {
            let (s, c) = (
                format!("{SPECS}/{module}.tla"),
                format!("{SPECS}/{module}.cfg"),
            );
            let mut args = vec!["check", &s, &c, "--cpu", "--no-cache", "--json"];
            args.extend(["--cpu-backend", backend]);
            args.extend(flags);
            let out = tier0(&args).output().expect("run warpspec");
            let v = json(&out);
            let at = format!("{module} under {backend}: {v}");
            let xs = || -> Vec<String> {
                v["trace"]
                    .as_array()
                    .expect("a trace")
                    .iter()
                    .map(|t| t["tla"]["x"].as_str().expect("x").to_owned())
                    .collect()
            };
            match answer {
                Pass(c) => {
                    assert_eq!(out.status.code(), Some(0), "{at}");
                    assert_eq!(counts(&v), c, "{at}");
                }
                Violation(property, trace) => {
                    assert_eq!(out.status.code(), Some(12), "{at}");
                    assert_eq!(v["violation"]["property"], property, "{at}");
                    assert_eq!(xs(), trace, "{at}");
                }
                Error(code, trace) => {
                    assert_eq!(out.status.code(), Some(code), "{at}");
                    assert_eq!(xs(), trace, "{at}");
                }
                Config(message) => {
                    assert_eq!(out.status.code(), Some(151), "{at}");
                    assert_eq!(v["error"]["message"], message, "{at}");
                }
                Refused => assert_refused(&out, &v, &at),
            }
        }
    }

    // a table --slots fills stops the run, cold or promoted, rather than falling back to an
    // interpreter that ignores the bound
    let s = format!("{SPECS}/SlotsFallback.tla");
    for max in [None, Some("0")] {
        let mut cmd = tier0(&["check", &s, "--cpu", "--no-cache", "--json", "--slots", "1"]);
        if let Some(max) = max {
            cmd.env("WARPSPEC_TIER0_MAX_STATES", max);
        }
        let out = cmd.output().expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{max:?}: {v}");
        assert_eq!(v["error"]["kind"], "capacity", "{max:?}: {v}");
    }

    // --tlc-ints needs no generator on a cold check
    let s = format!("{SPECS}/TlcIntsMissingGen.tla");
    for backend in ["interp", "auto"] {
        let out = tier0(&[
            "check",
            &s,
            "--cpu",
            "--no-cache",
            "--json",
            "--tlc-ints",
            "--cpu-backend",
            backend,
        ])
        .output()
        .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
    }
}

/// Tier 0 keeps every state in memory, so a cold check with `--compact` or `--spill` goes to
/// the compiled tier, which holds the search to the capacity and refuses the bounds it
/// refuses, and `--cpu-backend interp` refuses them
#[test]
fn storage_flags_skip_tier_0() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = spill.to_str().expect("utf-8 temp dir");
    let s = "crates/interp/tests/specs/SpillCapacity.tla";
    // the report's result and error kind, and the distinct states when it passes
    type Want<'a> = (&'a str, Option<&'a str>, Option<u64>);
    // 1000 states of `x' = (x + 1) % 1000`
    let cases: &[(&[&str], Want)] = &[
        (&["--compact", "16"], ("stopped", Some("capacity"), None)),
        (
            &["--compact", "1024", "--spill", spill, "--spill-ram", "0"],
            ("ok", None, Some(1000)),
        ),
    ];
    for (flags, (result, kind, distinct)) in cases {
        for backend in ["auto", "jit"] {
            let mut args = vec![
                "check",
                s,
                "--cpu",
                "--no-cache",
                "--json",
                "--int-bits",
                "12",
            ];
            args.extend(["--cpu-backend", backend]);
            args.extend(*flags);
            let out = tier0(&args).output().expect("run warpspec");
            let v = json(&out);
            let at = format!("{backend} {flags:?}: {v}");
            assert_eq!(v["result"], *result, "{at}");
            assert_eq!(v["error"]["kind"].as_str(), *kind, "{at}");
            assert_eq!(v["stats"]["distinct"].as_u64(), *distinct, "{at}");
            assert!(v["tier0"].is_null(), "{at}");
        }
        let mut args = vec![
            "check",
            s,
            "--cpu",
            "--no-cache",
            "--json",
            "--int-bits",
            "12",
        ];
        args.extend(["--cpu-backend", "interp"]);
        args.extend(*flags);
        let out = tier0(&args).output().expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "interp {flags:?}: {v}");
        assert_refused(&out, &v, &format!("interp {flags:?}: {v}"));
    }
}

/// With neither `--cpu` nor `--gpu`, a cold check of a small model is answered on tier 0
/// before any GPU is chosen, as docs/cli.md says, even where a GPU could run the model
#[test]
fn a_cold_default_check_runs_tier_0_first() {
    // ten states that any backend could hold, so only the default order picks tier 0
    let dir = tempfile::tempdir().expect("a model directory");
    let tla = dir.path().join("Ring.tla");
    std::fs::write(
        &tla,
        "---- MODULE Ring ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 10\n====\n",
    )
    .expect("write the module");
    std::fs::write(dir.path().join("Ring.cfg"), "INIT Init\nNEXT Next\n").expect("write the cfg");
    // a debug build on a loaded runner can pass tier 0's default time limit even here, which
    // would promote by timing rather than by the default backend order under test
    let out = tier0(&["check"])
        .arg(&tla)
        .args(["--no-cache", "--json", "--int-bits", "12"])
        .env("WARPSPEC_TIER0_MAX_MS", "600000")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(outcome(&v), "checked", "{v}");
    assert_eq!(v["backend"], "cpu", "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(v["stats"]["distinct"], 10, "{v}");
}

/// Infinite `\subseteq` left operands (`Nat`, `Int`) and non-enumerable `Seq({})` operations
/// (enumeration, `Cardinality`, equality against `{<<>>}`) that TLC exits 75 on must never
/// report exit-0 success across forced `interp`, cold `auto`, or promoted fallback
#[test]
fn non_enumerable_subseteq_and_seq_empty_never_report_false_success() {
    // `Cardinality(Seq({}))` is TLC's size() of a set it cannot count, which every tier
    // raises as TLC does (exit 75)
    let s = "crates/interp/tests/specs/SeqEmptyCard.tla";
    for (backend, env) in [
        ("interp", None),
        ("auto", None),
        ("auto", Some(("WARPSPEC_TIER0_MAX_STATES", "0"))),
    ] {
        let mut cmd = tier0(&[
            "check",
            s,
            "--cpu",
            "--cpu-backend",
            backend,
            "--no-cache",
            "--json",
        ]);
        cmd.envs(env);
        let out = cmd.output().expect("run warpspec");
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(75),
            "SeqEmptyCard {backend} {env:?}: {v}"
        );
        assert_eq!(
            v["error"]["kind"], "evaluation",
            "SeqEmptyCard {backend} {env:?}: {v}"
        );
    }
    // `Seq({}) = {<<>>}` compares TLC's Java set with a listed one, which stops TLC on the
    // initial state (exit 75, 1 generated, 1 distinct)
    let s = "crates/interp/tests/specs/SeqEmptyEq.tla";
    for (backend, env) in [
        ("interp", None),
        ("auto", None),
        ("auto", Some(("WARPSPEC_TIER0_MAX_STATES", "0"))),
    ] {
        let args = ["check", s, "--cpu", "--no-cache", "--json"];
        let out = tier0(&[&args[..], &["--cpu-backend", backend]].concat())
            .envs(env)
            .output()
            .expect("run warpspec");
        let v = json(&out);
        let at = format!("SeqEmptyEq {backend} {env:?}: {v}");
        assert_eq!(out.status.code(), Some(75), "{at}");
        assert_eq!(v["error"]["kind"], "evaluation", "{at}");
        assert_eq!(v["error"]["invariant"], "Inv", "{at}");
        assert_eq!(
            v["error"]["message"],
            "Attempted to compare overridden value Seq({}) with non-overridden value:\n{<<>>}",
            "{at}"
        );
        let totals =
            ["generated", "distinct", "queue", "depth"].map(|k| v["stopped_bfs"][k].as_u64());
        assert_eq!(totals, [Some(1); 4], "{at}");
    }
    // exit 75, counts and traces match TLC: the subset checks fail at x = 0, SeqEmptyInit
    // before any state. "TLC encountered the non-enumerable set" is warpspec's wording
    for (name, set) in [
        ("NatSubsetInt", Some("Nat")),
        ("NatSubsetNat", Some("Nat")),
        ("IntSubsetInt", Some("Int")),
        ("SeqEmptyInit", None),
    ] {
        let s = format!("crates/interp/tests/specs/{name}.tla");
        for (backend, env) in [
            ("interp", None),
            ("auto", None),
            ("auto", Some(("WARPSPEC_TIER0_MAX_STATES", "0"))),
        ] {
            let out = tier0(&[
                "check",
                &s,
                "--cpu",
                "--cpu-backend",
                backend,
                "--no-cache",
                "--json",
            ])
            .envs(env)
            .output()
            .expect("run warpspec");
            let v = json(&out);
            let at = format!("{name} {backend} {env:?}: {v}");
            assert_eq!(out.status.code(), Some(75), "{at}");
            let totals =
                ["generated", "distinct", "queue", "depth"].map(|k| v["stopped_bfs"][k].as_u64());
            if let Some(set) = set {
                assert_eq!(v["error"]["kind"], "evaluation", "{at}");
                assert_eq!(v["error"]["invariant"], "Inv", "{at}");
                assert_eq!(
                    v["error"]["message"],
                    format!("TLC encountered the non-enumerable set {set}"),
                    "{at}"
                );
                assert_eq!(totals, [Some(1); 4], "{at}");
                assert_eq!(v["trace"].as_array().expect("trace").len(), 1, "{at}");
                assert_eq!(v["trace"][0]["tla"]["x"], "0", "{at}");
            } else {
                assert_eq!(v["error"]["kind"], "init_evaluation", "{at}");
                assert_eq!(
                    v["error"]["message"], "TLC encountered the non-enumerable set Seq({})",
                    "{at}"
                );
                assert_eq!(totals, [Some(0); 4], "{at}");
                assert!(v["trace"].is_null(), "{at}");
            }
        }
    }
}

/// The r12 repros on tier 0, alone and as a cold check runs it: TLC's exit, trace and the
/// totals it closes with, which the JSON report carries as `stopped_bfs` after a failure
#[test]
fn tier0_gives_tlcs_verdict_trace_and_totals_on_the_r12_repros() {
    const SPECS: &str = "crates/interp/tests/specs";
    // (module, exit, the trace's states as `var=value` joined by spaces, then generated,
    // distinct, left on the queue and depth after a failure), TLC 2026.11.28
    type Case = (
        &'static str,
        i32,
        &'static [&'static str],
        Option<(u64, u64, u64, u64)>,
    );
    let cases: &[Case] = &[
        // a nested ENABLED reads its own witness, so Test holds and x = 0 deadlocks
        ("NestedEnabledArg", 11, &["x=0"], Some((1, 1, 0, 1))),
        ("NestedEnabledLet", 11, &["x=0"], Some((1, 1, 0, 1))),
        ("NestedEnabledLetDirect", 11, &["x=0"], Some((1, 1, 0, 1))),
        ("NestedEnabledPartial", 11, &["x=0"], Some((1, 1, 0, 1))),
        // TLCEval lists 1..2, which a state keeps as written
        ("ForceInterval", 12, &["x=0"], None),
        ("KeepInterval", 12, &["x=1..2"], None),
        (
            "IntervalTrace",
            12,
            &["x=1..2", "x=1..3"],
            Some((2, 2, 0, 2)),
        ),
        ("ViolationCounts", 12, &["x=0", "x=1"], Some((2, 2, 0, 2))),
        ("QueueViol", 12, &["x=0", "x=10"], Some((4, 4, 2, 2))),
    ];
    for &(module, code, trace, stopped) in cases {
        for backend in ["interp", "auto"] {
            let s = format!("{SPECS}/{module}.tla");
            let out = tier0(&[
                "check",
                &s,
                "--cpu",
                "--no-cache",
                "--json",
                "--cpu-backend",
                backend,
            ])
            .output()
            .expect("run warpspec");
            let v = json(&out);
            let at = format!("{module} under {backend}: {v}");
            assert_eq!(out.status.code(), Some(code), "{at}");
            assert_interpreted(&v, &at);
            let states: Vec<String> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|t| {
                    let tla = t["tla"].as_object().expect("the state's values");
                    tla.iter()
                        .map(|(k, x)| format!("{k}={}", x.as_str().expect("TLA+ text")))
                        .collect::<Vec<_>>()
                        .join(" ")
                })
                .collect();
            assert_eq!(states, trace, "{at}");
            let b = &v["stopped_bfs"];
            if let Some((generated, distinct, queue, depth)) = stopped {
                let n = |k: &str| b[k].as_u64();
                assert_eq!(
                    (n("generated"), n("distinct"), n("queue"), n("depth")),
                    (Some(generated), Some(distinct), Some(queue), Some(depth)),
                    "{at}"
                );
            }
        }
    }

    // an initial state that violates the invariant stops Init, after which TLC prints no
    // totals
    let s = format!("{SPECS}/InitViol.tla");
    let out = tier0(&["check", &s, "--cpu", "--no-cache", "--json"])
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert!(v["stopped_bfs"].is_null(), "{v}");

    // an invariant that fails to evaluate on the second initial state stops with every
    // initial state kept so far still queued, the failing one included
    let s = format!("{SPECS}/InitInvErr.tla");
    let out = tier0(&[
        "check",
        &s,
        "--cpu",
        "--no-cache",
        "--json",
        "--cpu-backend",
        "interp",
    ])
    .output()
    .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(75), "{v}");
    let b = &v["stopped_bfs"];
    let n = |k: &str| b[k].as_u64();
    assert_eq!(
        (n("generated"), n("distinct"), n("queue"), n("depth")),
        (Some(2), Some(2), Some(2), Some(1)),
        "{v}"
    );

    // `0 \notin {1, TRUE}` is TLC's error (exit 75), as TLC compares 0 with 1 and then TRUE:
    // tier 0 raises it, and a cold check hands it to the compiled pipeline, which agrees
    let s = format!("{SPECS}/TypedSetTail.tla");
    for backend in ["interp", "auto"] {
        let out = tier0(&[
            "check",
            &s,
            "--cpu",
            "--no-cache",
            "--json",
            "--cpu-backend",
            backend,
        ])
        .output()
        .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{backend}: {v}");
        assert_eq!(v["trace"][0]["vars"]["x"], 0, "{backend}: {v}");
    }
}

/// TLC's closing totals after a failure are tier 0's alone: a compiled search's counts, which
/// are TLC's where it replays the failing level on one worker and may otherwise be those as the
/// failing level started, the JSON report carries apart as `compiled_bfs`, never as
/// `stopped_bfs`
#[test]
fn stopped_bfs_holds_only_tlcs_totals_at_the_failure() {
    let s = "crates/interp/tests/specs/TraceOrder.tla";
    let totals = |b: &serde_json::Value| {
        let n = |k: &str| b[k].as_u64();
        (n("generated"), n("distinct"), n("queue"), n("depth"))
    };
    // (backend, environment, whether tier 0 answers), TLC 2026.11.28 closing with 3
    // generated, 3 distinct, 1 left on the queue at depth 2
    type Env = &'static [(&'static str, &'static str)];
    let runs: &[(&str, Env, bool)] = &[
        ("interp", &[], true),
        ("auto", &[], true),
        ("auto", &[("WARPSPEC_TIER0_MAX_STATES", "0")], false),
        ("jit", &[], false),
    ];
    for &(backend, env, tier0_answers) in runs {
        let out = tier0(&[
            "check",
            s,
            "--cpu",
            "--no-cache",
            "--json",
            "--cpu-backend",
            backend,
        ])
        .envs(env.iter().copied())
        .output()
        .expect("run warpspec");
        let v = json(&out);
        let at = format!("{backend} {env:?}: {v}");
        assert_eq!(out.status.code(), Some(12), "{at}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}");
        if tier0_answers {
            assert_eq!(
                totals(&v["stopped_bfs"]),
                (Some(3), Some(3), Some(1), Some(2)),
                "{at}"
            );
            assert!(v["compiled_bfs"].is_null(), "{at}");
        } else {
            assert!(v["stopped_bfs"].is_null(), "{at}");
            // the in-memory search replays the failing level, so its counts are TLC's too
            assert_eq!(
                totals(&v["compiled_bfs"]),
                (Some(3), Some(3), Some(1), Some(2)),
                "{at}"
            );
        }
    }
}

/// Division by zero in Next or VIEW exits 255 in tier 0 (matching TLC's module EvalException),
/// and an incomplete successor counts once in `stopped_bfs.generated` without entering the
/// distinct set or the queue
#[test]
fn tier0_successor_fault_exit_codes_and_incomplete_counts_match_tlc() {
    let totals = |b: &serde_json::Value| {
        let n = |k: &str| b[k].as_u64();
        (n("generated"), n("distinct"), n("queue"), n("depth"))
    };
    let trace_x = |v: &serde_json::Value| -> Vec<String> {
        v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|t| t["tla"]["x"].as_str().expect("x").to_owned())
            .collect()
    };

    // DivNext under interp: TLC exits 255, traces x = 0, closes with 1 generated, 1 distinct, 0 queue
    let out = tier0(&[
        "check",
        "crates/interp/tests/specs/DivNext.tla",
        "--cpu",
        "--no-cache",
        "--json",
        "--cpu-backend",
        "interp",
    ])
    .output()
    .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(255), "{v}");
    assert_eq!(trace_x(&v), ["0"], "{v}");
    assert_eq!(
        totals(&v["stopped_bfs"]),
        (Some(1), Some(1), Some(0), Some(1)),
        "{v}"
    );

    // DivInView under interp, cold auto and promoted to the JIT: exit 255, 2/1/0
    for (backend, env, stopped) in [
        ("interp", None, "stopped_bfs"),
        ("auto", None, "stopped_bfs"),
        (
            "auto",
            Some(("WARPSPEC_TIER0_MAX_STATES", "0")),
            "compiled_bfs",
        ),
    ] {
        let mut cmd = tier0(&[
            "check",
            "crates/interp/tests/specs/DivInView.tla",
            "--cpu",
            "--no-cache",
            "--json",
            "--cpu-backend",
            backend,
        ]);
        if let Some((k, val)) = env {
            cmd.env(k, val);
        }
        let out = cmd.output().expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(255), "{backend} {env:?}: {v}");
        assert_eq!(trace_x(&v), ["0"], "{backend} {env:?}: {v}");
        assert_eq!(
            totals(&v[stopped]),
            (Some(2), Some(1), Some(0), Some(1)),
            "{backend} {env:?}: {v}"
        );
    }

    // IncompleteNext under interp and auto fallback: exit 75, trace x=0 -> x=null, 2/1/0
    for backend in ["interp", "auto"] {
        let out = tier0(&[
            "check",
            "crates/interp/tests/specs/IncompleteNext.tla",
            "--cpu",
            "--no-cache",
            "--json",
            "--cpu-backend",
            backend,
        ])
        .output()
        .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "{backend}: {v}");
        assert_eq!(trace_x(&v), ["0", "null"], "{backend}: {v}");
        assert_eq!(
            totals(&v["stopped_bfs"]),
            (Some(2), Some(1), Some(0), Some(1)),
            "{backend}: {v}"
        );
    }
}

#[test]
fn a_module_exception_in_next_keeps_tlcs_exit_code_on_every_auto_path() {
    // DivNext's `x \div 0` is TLC's standard-module exception: exit 255, the trace x = 0, and
    // 1 generated, 1 distinct, 0 queued, depth 1. A cold check keeps the interpreter's
    // verdict, and the compiled runners, which tell a standard module's error apart, give the
    // same on a promoted or warm one
    let spec = "crates/interp/tests/specs/DivNext.tla";
    let check = |extra: &[&str], env: &[(&str, &str)], dir: &std::path::Path| {
        let mut args = vec!["check", spec, "--cpu", "--json"];
        args.extend_from_slice(extra);
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(&args)
            .arg("--cache-dir")
            .arg(dir)
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_CACHE_DIR")
            .envs(env.iter().copied())
            .current_dir(harness::repo())
            .output()
            .expect("run warpspec");
        (out.status.code(), json(&out))
    };
    let tlcs = |at: &str, code: Option<i32>, v: &Value, tier0: &str| {
        assert_eq!(code, Some(255), "{at}: {v}");
        assert_eq!(outcome(v), tier0, "{at}: {v}");
        // the compiled runner's totals where it ran, else tier 0's
        let b = if v["runner"].is_object() {
            &v["runner"]["stopped_bfs"]
        } else {
            &v["stopped_bfs"]
        };
        let n = |k: &str| b[k].as_u64();
        assert_eq!(
            (n("generated"), n("distinct"), n("queue"), n("depth")),
            (Some(1), Some(1), Some(0), Some(1)),
            "{at}: {v}"
        );
        let xs: Vec<&str> = v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| s["tla"]["x"].as_str().expect("x"))
            .collect();
        assert_eq!(xs, ["0"], "{at}: {v}");
    };
    let dir = harness::target().join("cli-test-tier0-divnext");
    let _ = std::fs::remove_dir_all(&dir);
    // a debug build on a slow runner can outlast tier 0's default head start
    let stay = [("WARPSPEC_TIER0_MAX_MS", "600000")];
    for backend in ["interp", "auto"] {
        let (code, v) = check(&["--no-cache", "--cpu-backend", backend], &stay, &dir);
        tlcs(&format!("cold {backend}"), code, &v, "checked");
    }
    // with the default head start whichever tier wins the race gives the same
    let (code, v) = check(&["--no-cache"], &[], &dir);
    let won = outcome(&v).to_owned();
    assert!(["checked", "promoted"].contains(&won.as_str()), "{v}");
    tlcs("raced", code, &v, &won);
    let (code, v) = check(&["--no-cache"], &[("WARPSPEC_TIER0_MAX_STATES", "0")], &dir);
    tlcs("promoted", code, &v, "promoted");
    // the JIT caches the model, so the default backend then runs it warm
    let (code, v) = check(&["--cpu-backend", "jit"], &[], &dir);
    tlcs("jit", code, &v, "none");
    let (code, v) = check(&[], &[], &dir);
    assert_eq!(v["cache"]["hit"], true, "warm: {v}");
    tlcs("warm", code, &v, "none");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn an_interval_subset_test_finishes_within_a_cold_time_limit() {
    // TLC passes (0..2147483647) \subseteq (Nat \cup STRING) after walking each member;
    // tier 0 decides it whole or hands it on within the limit, never walking 2^31 members
    // (interp/tests/review.rs checks the deadline inside a walk it cannot skip)
    let spec = "crates/interp/tests/specs/SubsetDeadline.tla";
    let out = tier0(&["check", spec, "--cpu", "--no-cache", "--json"])
        .env("WARPSPEC_TIER0_MAX_MS", "1")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    // past the limit the generator declines an interval that long
    assert_interpreted(&v, &v.to_string());
    let seconds = v["tier0"]["seconds"].as_f64().expect("tier 0's seconds");
    assert!(seconds < 1.0, "tier 0 took {seconds} s: {v}");
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (1, 2, 1), "{v}");
}

#[test]
fn let_assignment_targets_agree_with_tlc_across_cold_promoted_and_warm_paths() {
    let dir = harness::target().join("cli-test-tier0-let-assign");
    let _ = std::fs::remove_dir_all(&dir);
    let run = |spec: &str, extra: &[&str], env: &[(&str, &str)]| {
        let mut args = vec!["check", spec, "--cpu", "--json"];
        args.extend_from_slice(extra);
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(&args)
            .arg("--cache-dir")
            .arg(&dir)
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_CACHE_DIR")
            .envs(env.iter().copied())
            .current_dir(harness::repo())
            .output()
            .expect("run warpspec");
        (out.status.code(), json(&out))
    };
    let trace_x = |v: &Value| -> Vec<String> {
        v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| s["tla"]["x"].as_str().expect("x").to_string())
            .collect()
    };
    // LetAssign and LetInitAssign violate Inv with x = 0 -> x = 1 on every backend and auto mode
    for name in ["LetAssign", "LetInitAssign"] {
        let spec = format!("crates/interp/tests/specs/{name}.tla");
        for (label, extra, env) in crate::harness::active_rows(
            [
                (
                    "interp",
                    &["--no-cache", "--cpu-backend", "interp"][..],
                    &[][..],
                ),
                (
                    "auto-cold",
                    &["--no-cache", "--cpu-backend", "auto"][..],
                    &[][..],
                ),
                (
                    "auto-promoted",
                    &["--no-cache", "--cpu-backend", "auto"][..],
                    &[("WARPSPEC_TIER0_MAX_STATES", "0")][..],
                ),
                ("jit", &["--cpu-backend", "jit"][..], &[][..]),
                ("rustc", &["--cpu-backend", "rustc"][..], &[][..]),
                ("auto-warm", &["--cpu-backend", "auto"][..], &[][..]),
            ],
            |row| row.0,
        ) {
            let (code, v) = run(&spec, extra, env);
            assert_eq!(code, Some(12), "{name} {label}: {v}");
            assert_eq!(v["result"], "violation", "{name} {label}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{name} {label}: {v}");
            assert_eq!(trace_x(&v), ["0", "1"], "{name} {label}: {v}");
            if label == "auto-warm" {
                assert_eq!(v["cache"]["hit"], true, "{name} {label}: {v}");
            }
        }
    }
    // EnabledLet passes with 2 distinct, 3 generated, depth 2 on every backend and auto mode
    let spec = "crates/interp/tests/specs/EnabledLet.tla";
    for (label, extra, env) in crate::harness::active_rows(
        [
            (
                "interp",
                &["--no-cache", "--cpu-backend", "interp"][..],
                &[][..],
            ),
            (
                "auto-cold",
                &["--no-cache", "--cpu-backend", "auto"][..],
                &[][..],
            ),
            (
                "auto-promoted",
                &["--no-cache", "--cpu-backend", "auto"][..],
                &[("WARPSPEC_TIER0_MAX_STATES", "0")][..],
            ),
            ("jit", &["--cpu-backend", "jit"][..], &[][..]),
            ("rustc", &["--cpu-backend", "rustc"][..], &[][..]),
            ("auto-warm", &["--cpu-backend", "auto"][..], &[][..]),
        ],
        |row| row.0,
    ) {
        let (code, v) = run(spec, extra, env);
        assert_eq!(code, Some(0), "EnabledLet {label}: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "EnabledLet {label}: {v}");
        if label == "auto-warm" {
            assert_eq!(v["cache"]["hit"], true, "EnabledLet {label}: {v}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn engine_disagreement_clears_the_rejected_compiled_trace_in_json_and_text() {
    // tier 0 stops as unsettled (Stop::MaybeEval) on FilterCapUnsettled's intersection over a
    // failed lazy filter; cold auto withholds any verdict and must publish no counterexample
    // or runner payload in JSON or text output
    let spec = "crates/interp/tests/specs/FilterCapUnsettled.tla";
    let interp = tier0(&[
        "check",
        spec,
        "--cpu",
        "--cpu-backend",
        "interp",
        "--no-cache",
        "--json",
    ])
    .output()
    .expect("run warpspec interp");
    let iv = json(&interp);
    assert_eq!(interp.status.code(), Some(1), "{iv}");
    assert_eq!(iv["error"]["kind"], "runner", "{iv}");
    assert_eq!(iv["error"]["reason"], "unsettled", "{iv}");

    let auto_json = tier0(&[
        "check",
        spec,
        "--cpu",
        "--cpu-backend",
        "auto",
        "--no-cache",
        "--json",
    ])
    .output()
    .expect("run warpspec auto json");
    let v = json(&auto_json);
    assert_eq!(auto_json.status.code(), Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "runner", "{v}");
    assert_eq!(v["error"]["reason"], "unsettled", "{v}");
    assert!(v["violation"].is_null(), "{v}");
    assert!(v["trace"].is_null(), "rejected trace leaked: {v}");
    assert!(v["lasso_trace"].is_null(), "{v}");
    assert!(v["stopped_bfs"].is_null(), "{v}");
    assert!(v["compiled_bfs"].is_null(), "{v}");
    assert!(v["runner"].is_null(), "rejected runner leaked: {v}");

    let auto_text = tier0(&[
        "check",
        spec,
        "--cpu",
        "--cpu-backend",
        "auto",
        "--no-cache",
    ])
    .output()
    .expect("run warpspec auto text");
    let stdout = String::from_utf8_lossy(&auto_text.stdout);
    let stderr = String::from_utf8_lossy(&auto_text.stderr);
    assert_eq!(auto_text.status.code(), Some(1), "{stdout}\n{stderr}");
    assert!(stderr.contains("unsettled:"), "{stdout}\n{stderr}");
    assert!(
        !stdout.contains("State 1:") && !stderr.contains("State 1:"),
        "rejected trace in text: {stdout}\n{stderr}"
    );
    assert!(
        !stdout.contains("Invariant Inv is violated")
            && !stderr.contains("Invariant Inv is violated"),
        "rejected violation in text: {stdout}\n{stderr}"
    );
}

#[test]
fn a_warm_check_never_skips_tier0_where_the_tiers_disagreed() {
    let dir = tempfile::tempdir().expect("a cache directory");
    let check_in = |dir: &Path, spec: &str, backend: &str, env: &[(&str, &str)]| {
        let spec = format!("crates/interp/tests/specs/{spec}.tla");
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["check", &spec, "--cpu", "--json", "--cpu-backend", backend])
            .arg("--cache-dir")
            .arg(dir)
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_CACHE_DIR")
            .envs(env.iter().copied())
            .current_dir(harness::repo())
            .output()
            .expect("run warpspec");
        (out.status.code(), json(&out))
    };
    let check = |spec: &str, backend: &str| check_in(dir.path(), spec, backend, &[]);
    // TLC sorts {x, s} and stops (exit 75 on the initial state, 76 on the next), which every
    // check on one cache keeps, cold and warm
    for (spec, exit) in [("SortFalsePass", 75), ("SortFalsePassLate", 76)] {
        for round in 0..3 {
            let (code, v) = check(spec, "auto");
            assert_eq!(code, Some(exit), "{spec} round {round}: {v}");
            assert_eq!(
                v["error"]["kind"], "evaluation",
                "{spec} round {round}: {v}"
            );
        }
    }
    // FiniteDisagrees now keeps \cap lazy for IsFiniteSet, so auto matches TLC (exit 12)
    let (code, v) = check("FiniteDisagrees", "auto");
    assert_eq!(code, Some(12), "FiniteDisagrees auto: {v}");
    assert_eq!(v["violation"]["property"], "Inv", "FiniteDisagrees: {v}");
    // tier 0 and the JIT both stop as unsettled on FilterCapUnsettled, so no check of it gives
    // an answer, whichever engine it takes
    let unsettled = |at: &str, (code, v): (Option<i32>, Value)| {
        assert_eq!(code, Some(1), "{at}: {v}");
        assert_eq!(v["result"], "stopped", "{at}: {v}");
        assert_eq!(v["error"]["kind"], "runner", "{at}: {v}");
        assert_eq!(v["error"]["reason"], "unsettled", "{at}: {v}");
        for part in ["stats", "violation", "trace", "stopped_bfs", "compiled_bfs"] {
            assert!(v[part].is_null(), "{part}: {at}: {v}");
        }
        outcome(&v).to_owned()
    };
    // a cold check that waits for the probe stops on its finding before it builds native code,
    // so it leaves no image and the next check asks tier 0 again
    let settled = tempfile::tempdir().expect("a cache directory");
    let waits = |backend: &str| {
        let wait = [("WARPSPEC_TIER0_MAX_MS", "600000")];
        check_in(settled.path(), "FilterCapUnsettled", backend, &wait)
    };
    for at in ["cold", "again"] {
        assert_eq!(unsettled(at, waits("auto")), "declined", "{at}");
        assert_eq!(code_images(settled.path()), 0, "{at}");
    }
    // an image makes the next check warm: it gives the probe up at once, the image stops as
    // unsettled, and so does the check's own interpreter run, which `tier0` does not name
    assert_eq!(unsettled("jit", waits("jit")), "none");
    assert_eq!(code_images(settled.path()), 1);
    assert_eq!(unsettled("after jit", waits("auto")), "none");
    // with the default head start the build can end before the probe does and leave an image, so
    // timing decides which engine stops each check, but never whether it stops
    for round in 0..3 {
        let raced = tempfile::tempdir().expect("a cache directory");
        for at in ["cold", "again"] {
            let found = check_in(raced.path(), "FilterCapUnsettled", "auto", &[]);
            unsettled(&format!("raced {at} {round}"), found);
        }
    }
}

#[test]
fn an_error_checking_an_initial_state_closes_with_tlcs_totals() {
    let s = |name: &str| format!("crates/interp/tests/specs/{name}.tla");
    let check = |name: &str, backend: &str| {
        let spec = s(name);
        let out = tier0(&[
            "check",
            &spec,
            "--cpu",
            "--no-cache",
            "--json",
            "--cpu-backend",
            backend,
        ])
        .output()
        .expect("run warpspec");
        (out.status.code(), json(&out))
    };
    let totals = |v: &Value| {
        let b = &v["stopped_bfs"];
        let n = |k: &str| b[k].as_u64();
        (n("generated"), n("distinct"), n("queue"), n("depth"))
    };
    // (module, exit, generated, distinct, queued, depth, the trace where TLC names a state),
    // TLC 2026.11.28. TLC computes the initial states again after the error: membership in a
    // set written in place fails there as a fingerprint error, which TLC counts past, every
    // initial state (ListedKind*, InitConstraintListed); another error stops that second pass
    // where it is raised (StateConstraintInt)
    type Case = (&'static str, i32, (u64, u64, u64, u64), Option<Value>);
    let cases: &[Case] = &[
        (
            "ListedKindInt",
            75,
            (3, 1, 1, 1),
            Some(serde_json::json!([{ "x": 1 }])),
        ),
        (
            "ListedKindBool",
            75,
            (2, 1, 1, 1),
            Some(serde_json::json!([{ "x": false }])),
        ),
        ("InitConstraintListed", 75, (3, 1, 1, 1), None),
        ("StateConstraintInt", 75, (1, 0, 0, 1), None),
        // an error evaluating Init itself stops TLC with its totals so far
        ("InitPredicateListed", 75, (1, 1, 1, 1), None),
    ];
    for (name, exit, (generated, distinct, queue, depth), trace) in cases {
        for backend in ["interp", "auto"] {
            let (code, v) = check(name, backend);
            let at = format!("{name} under {backend}: {v}");
            assert_eq!(code, Some(*exit), "{at}");
            assert_eq!(
                totals(&v),
                (
                    Some(*generated),
                    Some(*distinct),
                    Some(*queue),
                    Some(*depth)
                ),
                "{at}"
            );
            assert!(v["compiled_bfs"].is_null(), "{at}");
            if let (Some(want), "interp") = (trace, backend) {
                let got: Vec<&Value> = v["trace"]
                    .as_array()
                    .expect("a trace")
                    .iter()
                    .map(|s| &s["vars"])
                    .collect();
                assert_eq!(serde_json::json!(got), *want, "{at}");
            }
        }
    }
    // TLC sizes a set product in 32 bits and stops the second pass there too, which only
    // `--tlc-ints` reproduces: 64-bit integers refuse a size past their own range
    let wrap = s("CardWrap");
    for backend in ["interp", "auto"] {
        let run = |flags: &[&str]| {
            let args = ["check", &wrap, "--cpu", "--no-cache", "--json"];
            let out = tier0(&[&args[..], &["--cpu-backend", backend], flags].concat())
                .output()
                .expect("run warpspec");
            let v = json(&out);
            (out, v)
        };
        let (out, v) = run(&["--tlc-ints"]);
        assert_eq!(out.status.code(), Some(75), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{backend}: {v}");
        assert_eq!(totals(&v), (Some(1), Some(1), Some(1), Some(1)), "{v}");
        let (out, v) = run(&[]);
        assert_refused(&out, &v, &format!("{backend}: {v}"));
    }
    // an initial state Init leaves a variable unassigned in stops TLC with no totals (exit 255)
    let (code, v) = check("InitUnassigned", "interp");
    assert_eq!(code, Some(255), "{v}");
    assert!(v["stopped_bfs"].is_null(), "{v}");
}

#[cfg(target_os = "linux")]
#[test]
fn a_search_past_the_memory_it_may_hold_stops_with_a_report() {
    // InitFan's Init has a billion states; under a 1.5 GiB address-space limit the
    // interpreter once allocated until the allocator aborted the process (exit 134, no JSON)
    let check = |backend: &str| {
        let mut cmd = tier0(&[
            "check",
            "crates/interp/tests/specs/InitFan.tla",
            "--cpu",
            "--no-cache",
            "--json",
            "--cpu-backend",
            backend,
        ]);
        harness::limit_address_space(&mut cmd, 1536 << 20);
        let out = cmd.output().expect("run warpspec");
        (out.status.code(), json(&out))
    };
    // the interpreter alone stops with what it held
    let (code, v) = check("interp");
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "capacity", "{v}");
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(message.contains("near its limit of 1536 MiB"), "{v}");
    // the default backend promotes the search, the generator refuses it, and the interpreter
    // that checks it in the generator's place stops too. It supports the spec, so the stop is
    // for memory and not a refusal
    let (code, v) = check("auto");
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "capacity", "{v}");
    assert!(v["error"]["reason"].is_null(), "{v}");
    assert_ne!(outcome(&v), "refused", "{v}");
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(message.contains("near its limit of 1536 MiB"), "{v}");
}

/// The compiler declines OneBig, and the interpreter that walks it instead has no room for a
/// larger value than OneBig's. It supports the spec, so the stop is for memory and not a refusal
#[cfg(target_os = "linux")]
#[test]
fn a_declined_walk_past_the_memory_it_may_hold_is_no_refusal() {
    let dir = tempfile::tempdir().expect("temp dir");
    let s = dir.path().join("OneBig.tla");
    let read = |ext| std::fs::read_to_string(format!("{DIR}/OneBig.{ext}")).expect("read OneBig");
    std::fs::write(s.with_extension("cfg"), read("cfg")).expect("write the cfg");
    let walk = |backend: &str, entries: &str| {
        std::fs::write(&s, read("tla").replace("2500000", entries)).expect("write the spec");
        let path = s.to_str().expect("utf-8 temp dir");
        let mut cmd = tier0(&["check", path, "--simulate", "--cpu", "--no-cache", "--json"]);
        cmd.args([
            "--num-traces",
            "1",
            "--depth",
            "1",
            "--cpu-backend",
            backend,
        ]);
        // a walk maps the interpreter's whole 256 MiB stack, which must fit for it to start
        harness::limit_address_space(&mut cmd, 1024 << 20);
        let out = cmd.output().expect("run warpspec");
        (out.status.code(), json(&out))
    };
    // with room for the value, the walk the compiler declined is the interpreter's
    let (code, v) = walk("auto", "2500000");
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(outcome(&v), "fallback", "{v}");
    for backend in ["interp", "auto"] {
        let (code, v) = walk(backend, "20000000");
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "capacity", "{backend}: {v}");
        assert!(v["error"]["reason"].is_null(), "{backend}: {v}");
        assert_ne!(outcome(&v), "refused", "{backend}: {v}");
        let message = v["error"]["message"].as_str().expect("a message");
        // the value either nears the limit or fails to grow
        assert!(message.contains(" MiB "), "{backend}: {v}");
    }
}

/// Checks `name`, whose one state passes as TLC's does with 1 distinct state, 2 generated and
/// depth 1, under address-space limits on tier 0 alone and the default backend: with room for
/// the value it passes, with too little it stops with a report and no totals, and it never
/// aborts. The limits start from what this binary needs for the same model with one entry,
/// which `one_entry` rewrites it to, as an unoptimized binary maps far more than an optimized
/// one
#[cfg(target_os = "linux")]
fn passes_or_stops_under_a_memory_limit(name: &str, one_entry: &[(&str, &str)]) {
    use std::os::unix::process::ExitStatusExt;
    let out = cold(name, &[]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{name}: {v}");
    assert_eq!(v["result"], "ok", "{name}: {v}");
    assert_eq!(counts(&v), (1, 2, 1), "{name}: {v}");

    let large = spec(name);
    let dir = tempfile::tempdir().expect("temp dir");
    let small = dir.path().join(format!("{name}.tla"));
    let mut text = std::fs::read_to_string(&large).expect("read the spec");
    for (entries, one) in one_entry {
        assert!(text.contains(entries), "{name} has no {entries}");
        text = text.replace(entries, one);
    }
    std::fs::write(&small, text).expect("write the spec");
    std::fs::copy(
        Path::new(&large).with_extension("cfg"),
        small.with_extension("cfg"),
    )
    .expect("copy the cfg");
    let small = small.to_str().expect("utf-8 temp dir");

    let run = |spec: &str, backend: &str, mib: u64| {
        let mut cmd = tier0(&[
            "check",
            spec,
            "--cpu",
            "--no-cache",
            "--json",
            "--cpu-backend",
            backend,
        ]);
        harness::limit_address_space(&mut cmd, mib << 20);
        cmd.output().expect("run warpspec")
    };
    let check = |backend: &str, mib: u64| {
        let out = run(&large, backend, mib);
        let at = format!("{name} on {backend} under {mib} MiB");
        // building the value once aborted the process (exit 134, no JSON) before the search
        // measured what it held, with the interpreter's 256 MiB stack taking most of the limit
        assert_eq!(out.status.signal(), None, "{at}: {out:?}");
        (at, out.status.code(), json(&out))
    };
    for backend in ["interp", "auto", "jit"] {
        // a tighter limit stops the loader, or leaves no room for the threads
        let least = (32..1024)
            .step_by(16)
            .find(|&mib| run(small, backend, mib).status.code() == Some(0))
            .unwrap_or_else(|| panic!("{name} of one entry does not pass on {backend}"));

        // the value takes over 96 MiB, so it does not fit and the check stops short of the limit
        let mib = least + 48;
        let (at, code, v) = check(backend, mib);
        assert_eq!(code, Some(1), "{at}: {v}");
        assert_eq!(v["result"], "stopped", "{at}: {v}");
        assert!(v["stopped_bfs"].is_null(), "{at}: {v}");
        let tier0 = match backend {
            "interp" => {
                assert_eq!(v["error"]["kind"], "capacity", "{at}: {v}");
                v["error"]["message"].as_str()
            }
            _ => v["tier0"]["reason"].as_str(),
        };
        // the compiler lists fewer members under a limit, whatever the process holds
        if backend != "jit" {
            let limit = format!("near its limit of {mib} MiB");
            assert!(tier0.is_some_and(|m| m.contains(&limit)), "{at}: {v}");
        }

        // near what the value needs, either end is right
        for more in [96, 144, 192] {
            match check(backend, least + more) {
                (at, Some(0), v) => assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}"),
                (at, Some(1), v) => {
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert!(v["stopped_bfs"].is_null(), "{at}: {v}");
                }
                (at, code, v) => panic!("{at}: exit {code:?}: {v}"),
            }
        }
        if backend == "jit" {
            continue;
        }

        let (at, code, v) = check(backend, least + 512);
        assert_eq!(code, Some(0), "{at}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}");
    }
}

// TLC 2026.11.28: OneBig's one state of 2.5 million entries passes with 1 distinct state,
// 2 generated, depth 1 and none queued
#[cfg(target_os = "linux")]
#[test]
fn a_value_past_the_memory_it_may_hold_stops_with_a_report() {
    passes_or_stops_under_a_memory_limit("OneBig", &[("2500000", "1")]);
}

// TLC 2026.11.28: ConcatBig, whose `\o` doubles a sequence to 4194304 entries, passes with
// 1 distinct state, 2 generated, depth 1 and none queued; its last concatenation once
// aborted on a 96 MiB allocation under every limit up to 350 MiB
#[cfg(target_os = "linux")]
#[test]
fn a_sequence_doubled_past_the_memory_it_may_hold_stops_with_a_report() {
    passes_or_stops_under_a_memory_limit(
        "ConcatBig",
        &[("<<1>>, 22", "<<1>>, 0"), ("4194304", "1")],
    );
}

/// Tier 0 raises an interval TLC cannot size, an unset or negative `TLCGet` register, a
/// `TLCGet` argument that is no integer or string, and an `Assert` of a non-Boolean value as
/// TLC does: its exit code (75 for all but the assertion, as TLC raises them as runtime
/// exceptions, 14 for the assertion), its message, and its totals where it stopped, with or
/// without a trace
#[test]
fn tier0_raises_tlcs_value_errors_with_tlcs_exit_and_message() {
    const SIZE: &str =
        "Size of interval value exceeds the maximum representable size (32bits): 0..2147483647.";
    let cases: &[(&str, i32, &str)] = &[
        ("OversizeEq", 75, SIZE),
        ("OversizeNeq", 75, SIZE),
        ("GetUnset", 75, "TLCGet(0) was undefined."),
        (
            "GetNegative",
            75,
            "The argument of TLCGet should be a nonnegative integer, but instead it is:\n-1",
        ),
        (
            "GetBool",
            75,
            "The argument of TLCGet should be a nonnegative integer, but instead it is:\nTRUE",
        ),
        (
            "GetSet",
            75,
            "The argument of TLCGet should be a nonnegative integer, but instead it is:\n{0}",
        ),
        (
            "BadAssert",
            14,
            "The first argument of Assert evaluated to FALSE; the second argument was:\n\"bad\"",
        ),
    ];
    for &(module, code, message) in cases {
        for traced in [true, false] {
            let s = format!("crates/interp/tests/specs/{module}.tla");
            let mut args = vec![
                "check",
                &s,
                "--cpu",
                "--tlc-ints",
                "--no-cache",
                "--json",
                "--cpu-backend",
                "interp",
            ];
            if !traced {
                args.push("--no-trace");
            }
            let out = tier0(&args).output().expect("run warpspec");
            let v = json(&out);
            let at = format!("{module} traced {traced}: {v}");
            assert_eq!(out.status.code(), Some(code), "{at}");
            assert_eq!(v["error"]["message"], message, "{at}");
            let b = &v["stopped_bfs"];
            let n = |k: &str| b[k].as_u64();
            assert_eq!(
                (n("generated"), n("distinct"), n("queue"), n("depth")),
                (Some(1), Some(1), Some(0), Some(1)),
                "{at}"
            );
            match traced {
                true => assert_eq!(v["trace"][0]["vars"], serde_json::json!({"x": 0}), "{at}"),
                false => assert!(v["trace"].is_null(), "{at}"),
            }
        }
    }
}

#[test]
fn an_incomplete_initial_state_exits_255_with_partial_state_and_no_totals() {
    let s = "crates/interp/tests/specs/InitUnassigned.tla";
    let c = "crates/interp/tests/specs/InitUnassigned.cfg";
    for (label, args, env) in [
        (
            "interp",
            &[
                "check",
                s,
                c,
                "--cpu",
                "--no-cache",
                "--json",
                "--cpu-backend",
                "interp",
            ][..],
            &[][..],
        ),
        (
            "auto-cold",
            &[
                "check",
                s,
                c,
                "--cpu",
                "--no-cache",
                "--json",
                "--cpu-backend",
                "auto",
            ][..],
            &[][..],
        ),
        (
            "auto-promoted",
            &[
                "check",
                s,
                c,
                "--cpu",
                "--no-cache",
                "--json",
                "--cpu-backend",
                "auto",
            ][..],
            &[("WARPSPEC_TIER0_MAX_STATES", "0")][..],
        ),
    ] {
        let out = tier0(args)
            .envs(env.iter().copied())
            .output()
            .expect("run warpspec");
        let v = json(&out);
        let at = format!("{label}: {v}");
        assert_eq!(out.status.code(), Some(255), "{at}");
        assert_eq!(v["result"], "error", "{at}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{at}");
        assert!(
            v["error"]["message"]
                .as_str()
                .unwrap_or_default()
                .contains("current state is not a legal state"),
            "{at}"
        );
        assert!(v["stopped_bfs"].is_null(), "{at}");
        assert!(v["stats"].is_null(), "{at}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{at}");
        assert_eq!(
            v["trace"][0]["tla"],
            serde_json::json!({"x": "0", "y": "null"}),
            "{at}"
        );
    }
}

/// TLC integer overflow in Next and constraints keeps the module exit
#[test]
fn tlc_cold_cpu_32bit_overflow_in_next_and_constraints_exits_255() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "NextAddOvf",
            "---- MODULE NextAddOvf ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 2147483647\nNext == x' = x + 1\n====\n",
            "INIT Init\nNEXT Next\n",
            1usize,
            false,
        ),
        (
            "NextMulOvf",
            "---- MODULE NextMulOvf ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 1073741824\nNext == x' = x * 2\n====\n",
            "INIT Init\nNEXT Next\n",
            1usize,
            false,
        ),
        (
            "NextNegOvf",
            "---- MODULE NextNegOvf ----\nEXTENDS Integers\nVARIABLE x\nInit == x = -2147483647 - 1\nNext == x' = -x\n====\n",
            "INIT Init\nNEXT Next\n",
            1usize,
            false,
        ),
        (
            "ConstraintOvf",
            "---- MODULE ConstraintOvf ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 2147483647\nC == (x + 1) > 0\n====\n",
            "INIT Init\nNEXT Next\nCONSTRAINT C\n",
            2usize,
            true,
        ),
        (
            "ActionConstraintOvf",
            "---- MODULE ActionConstraintOvf ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 2147483647\nNext == x' = x\nAC == (x' + 1) > 0\n====\n",
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\n",
            2usize,
            true,
        ),
    ];

    for (name, tla, cfg, want_trace_len, want_pruned) in cases {
        let spec_path = dir.path().join(format!("{name}.tla"));
        let cfg_path = dir.path().join(format!("{name}.cfg"));
        std::fs::write(&spec_path, tla).expect("write spec");
        std::fs::write(&cfg_path, cfg).expect("write cfg");
        let spec = spec_path.to_str().unwrap();
        let cfg = cfg_path.to_str().unwrap();

        for backend in ["auto", "interp", "jit"] {
            let out = tier0(&[
                "check",
                spec,
                cfg,
                "--cpu",
                "--tlc-ints",
                "--no-cache",
                "--json",
                "--cpu-backend",
                backend,
            ])
            .output()
            .expect("run warpspec");
            let v = json(&out);
            let at = format!("{name} {backend}: {v}");
            assert_eq!(out.status.code(), Some(255), "{at}");
            assert_eq!(v["exit_code"], 255, "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["kind"], "int_overflow", "{at}");
            assert_eq!(v["error"]["action"], "Next", "{at}");
            let trace = v["trace"].as_array().expect("trace");
            assert_eq!(trace.len(), want_trace_len, "{at}");
            if want_pruned {
                assert_eq!(trace[1]["pruned"], true, "{at}");
            }
        }
    }
}

/// Tool.getActions evaluates arguments and domains before ASSUME. An exception leaves
/// the call unsplit, without undoing the effects that preceded it
#[test]
fn action_split_uses_the_empty_state_before_the_checker_exists() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Split.tla");
    std::fs::write(
        dir.path().join("Split.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    let assume = r#"ASSUME PrintT("assume")"#;
    let inv = "x = 0";
    for (next, setup, invariant, code, prints, call) in [
        (
            r#"A(PrintT(<<"level", TLCGet("level")>>))"#,
            assume,
            inv,
            12,
            vec![r#"<<"level", 1>>"#, r#""assume""#],
            Some("A(TRUE)"),
        ),
        (
            r#"\E i \in Print("domain", {1,2}) : x' = i"#,
            assume,
            inv,
            12,
            vec![r#""domain"  {1, 2}"#, r#""assume""#],
            None,
        ),
        (
            r#"A(PrintT("arg") /\ Assert(FALSE, "boom"))"#,
            assume,
            inv,
            12,
            vec![r#""arg""#, r#""assume""#],
            None,
        ),
        (
            "A(C)",
            "C == PrintT(\"def\")\nASSUME PrintT(\"assume\")",
            inv,
            12,
            vec![r#""def""#, r#""assume""#],
            Some("A(TRUE)"),
        ),
        (
            "A(TLCSet(0,1))",
            "",
            r"x = 0 \/ TLCGet(0) = 1",
            76,
            vec![],
            None,
        ),
    ] {
        std::fs::write(&spec, format!("---- MODULE Split ----\nEXTENDS Integers, TLC\nVARIABLE x\n{setup}\nA(v) == x' = 1\nInit == x = 0\nNext == {next}\nInv == {invariant}\n====\n")).unwrap();
        for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
            let out = tier0(&[
                "check",
                spec.to_str().unwrap(),
                "--cpu",
                "--no-cache",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .output()
            .unwrap();
            let v = json(&out);
            let at = format!("{next} {backend}: {v}");
            // TLC evaluates an argument with effects at each use, which the generator refuses
            if matches!(backend, "jit" | "rustc") && out.status.code() == Some(1) {
                assert_refused(&out, &v, &at);
                assert_eq!(v["error"]["kind"], "generation", "{at}");
                assert_eq!(v["prints"], serde_json::json!(prints), "{at}");
                continue;
            }
            assert_eq!(out.status.code(), Some(code), "{at}");
            assert_eq!(v["prints"], serde_json::json!(prints), "{at}");
            assert_eq!(v["trace"][1]["call"], serde_json::json!(call), "{at}");
            assert_eq!(v["trace"][0]["vars"]["x"], 0, "{at}");
            assert_eq!(v["trace"][1]["vars"]["x"], 1, "{at}");
            let totals = if v["compiled_bfs"].is_object() {
                &v["compiled_bfs"]
            } else {
                &v["stopped_bfs"]
            };
            for key in ["depth", "distinct", "generated"] {
                assert_eq!(totals[key], 2, "{at}");
            }
        }
    }
}

#[test]
fn postcondition_replays_split_draws_before_assumes() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("DrawPost.tla"),
        r#"---- MODULE DrawPost ----
EXTENDS Naturals, TLC
VARIABLE x
A(v) == x' = v
Init == x = 0
Next == A(Print("split", RandomElement(1..10)))
ASSUME TLCSet("s:k", RandomElement(1..10))
Post == PrintT(TLCGet("all:named")["s:k"][1])
Inv == x = 0
===="#,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("DrawPost.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n",
    )
    .unwrap();
    for backend in ["interp", "jit"] {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-workers", "1", "-seed", "42", "DrawPost"])
            .env("WARPSPEC_CACHE_DIR", harness::cache_dir())
            .current_dir(dir.path())
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CPU_BACKEND", backend)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            out.status.code(),
            Some(12),
            "{backend}: {text} {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            text.matches("\"split\"  8\n").count(),
            1,
            "{backend}: {text}"
        );
        assert!(text.contains("x = 8\n"), "{backend}: {text}");
        assert_eq!(
            text.lines().filter(|line| *line == "7").count(),
            1,
            "{backend}: {text}"
        );
    }
}
