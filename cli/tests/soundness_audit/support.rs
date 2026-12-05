//! What the soundness audit's modules share: a spec written to a temporary directory and the
//! CPU backends each check runs on, and the tier-0 fixtures checked as TLC reports them
#![allow(dead_code)]

use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::harness::{counts, json, tier0};

/// The CPU backends every audit case runs on
pub const BACKENDS: [&str; 2] = ["jit", "rustc"];

/// A spec's `.tla` and `.cfg` written under `dir` as `name`
pub fn write_spec(dir: &Path, name: &str, tla: &str, cfg: &str) -> (PathBuf, PathBuf) {
    let p = dir.join(format!("{name}.tla"));
    let c = dir.join(format!("{name}.cfg"));
    std::fs::write(&p, tla).expect("write the spec");
    std::fs::write(&c, cfg).expect("write the config");
    (p, c)
}

/// A path as the `&str` the harness's `run` takes
pub fn arg(p: &Path) -> &str {
    p.to_str().expect("a UTF-8 path")
}

/// The fixtures of the tier-0 interpreter's review tests, which the audit checks end to end
pub const TIER0_SPECS: &str = "interp/tests/specs";

/// What TLC reports for a fixture, or that warpspec refuses it where TLC overflows its stack or
/// warpspec cannot follow TLC
#[derive(Clone, Copy)]
pub enum Tlc<'a> {
    /// Exit 0 with distinct, generated states and depth
    Passed((u64, u64, u64)),
    /// Exit 12 for the named invariant, with each state's variables
    Violated(&'a str, &'a [Value]),
    /// Exit 13 for the named action property, with each state's variables
    ActionViolated(&'a str, &'a [Value]),
    /// Exit 11, with each state's variables
    Deadlock(&'a [Value]),
    /// Exit 75, an evaluation error TLC raises too
    Evaluation,
    /// Exit 76, an evaluation error TLC raises checking an invariant on a successor, with trace
    InvEvaluation(&'a [Value]),
    /// Exit 75, an evaluation error TLC raises evaluating Init itself
    InitEvaluation,
    /// An error computing a successor: TLC's exit code, the report's error kind
    /// (`next_evaluation`, `assert`) and each state's variables up to the failing one
    Successor(i32, &'a str, &'a [Value]),
    /// Exit 151 with TLC's message
    Config(&'a str),
    /// Exit 1, refused before the search
    Refused,
    /// Exit 1, stopped with an error of this kind, such as `capacity` for a full table
    Stopped(&'a str),
}

/// One way the audit checks a fixture: a CPU backend and its storage
#[derive(Clone, Copy, Debug)]
pub enum Run {
    /// `--cpu-backend interp`
    Interp,
    /// The default backend on a cold check, which runs tier 0 first
    AutoCold,
    /// The Cranelift JIT with exact storage
    Jit,
    /// The JIT with `--compact`
    JitCompact,
    /// The JIT with `--compact` and `--spill`
    JitSpill,
    /// The rustc runner
    Rustc,
    /// The default backend once [`Run::Jit`] cached the model, so tier 0 does not run
    AutoWarm,
}

impl Run {
    /// Every run, [`Run::Jit`] before [`Run::AutoWarm`], which reads what it cached
    pub const ALL: [Run; 7] = [
        Run::Interp,
        Run::AutoCold,
        Run::Jit,
        Run::JitCompact,
        Run::JitSpill,
        Run::Rustc,
        Run::AutoWarm,
    ];

    /// The backend and flags of this run, spilling under `spill`
    fn args(self, spill: &Path) -> Vec<String> {
        let (backend, flags): (&str, &[&str]) = match self {
            Run::Interp => ("interp", &["--no-cache"]),
            Run::AutoCold => ("auto", &["--no-cache"]),
            Run::Jit => ("jit", &[]),
            Run::JitCompact | Run::JitSpill => ("jit", &["--compact", "1024"]),
            Run::Rustc => ("rustc", &[]),
            Run::AutoWarm => ("auto", &[]),
        };
        let mut out: Vec<String> = ["--cpu-backend", backend]
            .iter()
            .chain(flags)
            .map(|s| s.to_string())
            .collect();
        if matches!(self, Run::JitSpill) {
            out.extend(["--spill".to_string(), arg(spill).to_string()]);
        }
        out
    }
}

/// What a fixture gives on tier 0 and on the compiled tiers, exact and under `--compact` (and
/// `--spill`); the default backend gives tier 0's answer cold unless tier 0 refuses, and the
/// compiled one warm unless the generator refuses
#[derive(Clone, Copy)]
pub struct Expect<'a> {
    pub tier0: Tlc<'a>,
    pub compiled: Tlc<'a>,
    pub compact: Tlc<'a>,
}

impl<'a> Expect<'a> {
    /// The same answer on every run
    pub fn everywhere(want: Tlc<'a>) -> Self {
        Expect {
            tier0: want,
            compiled: want,
            compact: want,
        }
    }

    fn of(&self, run: Run) -> Tlc<'a> {
        match run {
            Run::Interp => self.tier0,
            Run::AutoCold if matches!(self.tier0, Tlc::Refused) => self.compiled,
            Run::AutoCold => self.tier0,
            Run::Jit | Run::Rustc => self.compiled,
            Run::JitCompact | Run::JitSpill => self.compact,
            Run::AutoWarm if matches!(self.compiled, Tlc::Refused) => self.tier0,
            Run::AutoWarm => self.compiled,
        }
    }
}

/// `warpspec check --cpu --json` of the fixture `module` with `args`
pub fn check_fixture_with(module: &str, args: &[String]) -> (Option<i32>, Value) {
    check_fixture_env(module, args, &[])
}

/// [`check_fixture_with`] with the environment variables `env` set, such as
/// `WARPSPEC_TIER0_MAX_STATES=0`, which promotes a cold check before tier 0 searches
pub fn check_fixture_env(
    module: &str,
    args: &[String],
    env: &[(&str, &str)],
) -> (Option<i32>, Value) {
    let (s, c) = (
        format!("{TIER0_SPECS}/{module}.tla"),
        format!("{TIER0_SPECS}/{module}.cfg"),
    );
    let mut all = vec!["check", &s, &c, "--cpu", "--json"];
    all.extend(args.iter().map(String::as_str));
    let out = tier0(&all)
        .envs(env.iter().copied())
        .output()
        .expect("run warpspec");
    (out.status.code(), json(&out))
}

/// Asserts a cold check of the fixture `module` on the default backend, promoted before tier
/// 0 searches, reports `want`, returning the report: the compiled tier runs first, and tier
/// 0 takes over where the generator refuses the spec
pub fn assert_promoted(module: &str, want: &Tlc) -> Value {
    let args = ["--no-cache", "--cpu-backend", "auto"].map(String::from);
    let (code, v) = check_fixture_env(module, &args, &[("WARPSPEC_TIER0_MAX_STATES", "0")]);
    assert_report(&format!("{module} promoted"), code, v, want)
}

/// `warpspec check` of the fixture `module` on `backend`, cold, so the default backend runs
/// tier 0 first
pub fn check_fixture(module: &str, backend: &str) -> (Option<i32>, Value) {
    let args = ["--no-cache", "--cpu-backend", backend].map(String::from);
    check_fixture_with(module, &args)
}

/// Asserts the check of the fixture `module` on `backend` reports `want`, returning the report
pub fn assert_tlc(module: &str, backend: &str, want: &Tlc) -> Value {
    let (code, v) = check_fixture(module, backend);
    assert_report(&format!("{module} under {backend}"), code, v, want)
}

/// Asserts the fixture `module`, checked with the extra flags `extra`, reports what `want`
/// says on every [`Run`]
pub fn assert_every_run(module: &str, extra: &[&str], want: &Expect) {
    let spill = tempfile::tempdir().expect("a spill directory");
    for run in Run::ALL {
        let mut args = run.args(&spill.path().join("spill"));
        args.extend(extra.iter().map(|s| s.to_string()));
        let (code, v) = check_fixture_with(module, &args);
        assert_report(
            &format!("{module} {extra:?} on {run:?}"),
            code,
            v,
            &want.of(run),
        );
    }
}

pub fn assert_report(at: &str, code: Option<i32>, v: Value, want: &Tlc) -> Value {
    let at = format!("{at}: {v}");
    let states = || -> Vec<Value> {
        v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("a trace: {at}"))
            .iter()
            .map(|s| s["vars"].clone())
            .collect()
    };
    match want {
        Tlc::Passed(n) => {
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(counts(&v), *n, "{at}");
        }
        Tlc::Violated(inv, trace) => {
            assert_eq!(code, Some(12), "{at}");
            assert_eq!(v["violation"]["property"], *inv, "{at}");
            assert_eq!(states(), *trace, "{at}");
        }
        Tlc::ActionViolated(prop, trace) => {
            assert_eq!(code, Some(13), "{at}");
            assert_eq!(v["violation"]["property"], *prop, "{at}");
            assert_eq!(states(), *trace, "{at}");
        }
        Tlc::Deadlock(trace) => {
            assert_eq!(code, Some(11), "{at}");
            assert_eq!(states(), *trace, "{at}");
        }
        Tlc::Evaluation => {
            assert_eq!(code, Some(75), "{at}");
            assert_eq!(v["error"]["kind"], "evaluation", "{at}");
        }
        Tlc::InvEvaluation(trace) => {
            assert_eq!(code, Some(76), "{at}");
            assert_eq!(v["error"]["kind"], "evaluation", "{at}");
            assert_eq!(states(), *trace, "{at}");
        }
        Tlc::InitEvaluation => {
            assert_eq!(code, Some(75), "{at}");
            assert_eq!(v["error"]["kind"], "init_evaluation", "{at}");
        }
        Tlc::Successor(exit, kind, trace) => {
            assert_eq!(code, Some(*exit), "{at}");
            assert_eq!(v["error"]["kind"], *kind, "{at}");
            assert_eq!(states(), *trace, "{at}");
        }
        Tlc::Config(m) => {
            assert_eq!(code, Some(151), "{at}");
            assert_eq!(v["error"]["message"], *m, "{at}");
        }
        Tlc::Refused => {
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["error"]["kind"], "generation", "{at}");
        }
        Tlc::Stopped(kind) => {
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["error"]["kind"], *kind, "{at}");
        }
    }
    v
}
