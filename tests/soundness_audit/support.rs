//! What the soundness audit's modules share: a spec written to a temporary directory and the
//! CPU backends each check runs on, and the tier-0 fixtures checked as TLC reports them
#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

use crate::harness::{AUTO_COLD, BackendList, SelectCpu, counts, json, run, tier0};

/// The CPU backends every audit case runs on: the JIT, the default backend on a cold check
/// (which gives tier 0's verdict wherever tier 0 checks the spec), and the `rustc` runner
/// when `WARPSPEC_TEST_RUSTC=1` is set
pub const BACKENDS: BackendList = BackendList {
    all: &["jit", "rustc", AUTO_COLD],
    fast: &["jit", AUTO_COLD],
};

// keep a case and its test together so the CI shards can schedule each row independently
macro_rules! case_tests {
    ($(#[$attr:meta])* $group:ident, $check:ident; $($name:ident => $case:expr),+ $(,)?) => {
        $(#[$attr])*
        mod $group {
            use super::*;

            $(
                #[test]
                fn $name() {
                    $check($case);
                }
            )+
        }
    };
}

pub(crate) use case_tests;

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
pub const TIER0_SPECS: &str = "crates/interp/tests/specs";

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
    /// Exit 13 for the named PROPERTY conjunct an initial state violates, with that state's
    /// variables
    InitViolated(&'a str, &'a [Value]),
    /// Exit 11, with each state's variables
    Deadlock(&'a [Value]),
    /// Exit 75, an evaluation error TLC raises too
    Evaluation,
    /// Exit 76, an evaluation error TLC raises checking an invariant on a successor, with trace
    InvEvaluation(&'a [Value]),
    /// An invariant's evaluation error on a successor, with TLC's exit once it replays the
    /// step (75 where the replay raises another error, else 76), the trace, and the distinct
    /// states and queue TLC closes with
    InvReplay(i32, &'a [Value], (u64, u64)),
    /// Exit 75, an evaluation error TLC raises evaluating Init itself
    InitEvaluation,
    /// Exit 75, an evaluation error TLC raises evaluating VIEW on an initial state
    ViewEvaluation,
    /// An error computing a successor: TLC's exit code, the report's error kind
    /// (`next_evaluation`, `assert`) and each state's variables up to the failing one
    Successor(i32, &'a str, &'a [Value]),
    /// Exit 255 with this message, before any state: a cfg value TLC cannot build
    ConfigValue(&'a str),
    /// Exit 151 with TLC's message
    Config(&'a str),
    /// Exit 1, refused before the search
    Refused,
    /// Exit 1, a compiled tier that declines as unsupported (`runner` error, `unsupported`
    /// reason) and reports no part of an answer, which the default backend answers through
    /// tier 0 instead
    Unsupported,
    /// Exit 1, stopped with an error of this kind, such as `capacity` for a full table
    Stopped(&'a str),
    /// A compiled search's stop before it starts, on a value too large for it to hold, with no
    /// part of an answer
    TooLarge,
}

/// One way the audit checks a fixture: a CPU backend and its storage
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Run {
    /// `--cpu-backend interp`
    Interp,
    /// The default backend on a cold check (currently compiled-first until tier 0 returns)
    AutoCold,
    /// The Cranelift JIT with exact storage
    Jit,
    /// The JIT with `--compact`
    JitCompact,
    /// The JIT with `--compact` and `--spill`
    JitSpill,
    /// The rustc runner
    Rustc,
    /// The default backend after [`Run::Jit`], as a check whose cache holds the model's image
    /// runs: where that run left an image, [`RunCache::settle`] requires this one to use it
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

    /// The runs enabled for this process, omitting [`Run::Rustc`] unless `WARPSPEC_TEST_RUSTC=1`
    pub fn active() -> Vec<Run> {
        let include_rustc = crate::harness::test_rustc_enabled();
        Self::ALL
            .into_iter()
            .filter(|r| !matches!(r, Run::Rustc) || include_rustc)
            .collect()
    }

    /// The backend and flags of this run, spilling under `spill`
    fn args(self, spill: &Path) -> Vec<String> {
        let (backend, flags): (&str, &[&str]) = match self {
            Run::Interp => ("interp", &[]),
            Run::AutoCold => (AUTO_COLD, &[]),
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

    pub fn of(&self, run: Run) -> Tlc<'a> {
        match run {
            Run::Interp => self.tier0,
            Run::AutoCold if matches!(self.tier0, Tlc::Refused | Tlc::Unsupported) => self.compiled,
            Run::AutoCold => self.tier0,
            Run::Jit | Run::Rustc => self.compiled,
            Run::JitCompact | Run::JitSpill => self.compact,
            Run::AutoWarm
                if matches!(
                    self.compiled,
                    Tlc::Refused | Tlc::Unsupported | Tlc::TooLarge
                ) =>
            {
                self.tier0
            }
            Run::AutoWarm => self.compiled,
        }
    }
}

/// What a [`Run::Jit`] check left in its cache, read from its report
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JitImage {
    /// The code its answer came from, under this cache key
    Held(String),
    /// None: startup settled the check, or the JIT gave no answer
    Absent,
}

impl JitImage {
    /// Reads the report of a check forced onto the JIT
    pub fn of(jit: &Value) -> Self {
        match &jit["cache"] {
            Value::Null => Self::Absent,
            cache => {
                assert_eq!(jit["cpu_backend"], "jit", "{jit}");
                Self::Held(cache["key"].as_str().expect("a cache key").to_string())
            }
        }
    }

    /// Whether `warm`, a default check run after the JIT's on the same cache, used what that
    /// run left: the very image where there is one, and no compiled code where there is none.
    /// A check that compiled again, or fell back to the interpreter, did not
    pub fn proves_warm(&self, warm: &Value) -> Result<(), String> {
        let (cache, ran) = (&warm["cache"], &warm["cpu_backend"]);
        let proven = match self {
            Self::Held(key) => cache["hit"] == true && cache["key"] == **key && ran == "jit",
            Self::Absent => cache.is_null(),
        };
        proven
            .then_some(())
            .ok_or_else(|| format!("{self:?}, but the warm check on {ran} reports cache {cache}"))
    }

    /// Whether `next`, a default check run after the JIT's on the same cache, compiled an image
    /// of its own beside the one that run left, as a model that holds new draws must
    pub fn proves_redrawn(&self, next: &Value) -> Result<(), String> {
        let (cache, ran) = (&next["cache"], &next["cpu_backend"]);
        let proven = match self {
            Self::Held(key) => {
                cache["hit"] == false
                    && cache["key"].as_str().is_some_and(|k| k != key)
                    && ran == "jit"
            }
            Self::Absent => false,
        };
        proven
            .then_some(())
            .ok_or_else(|| format!("{self:?}, but the next check on {ran} reports cache {cache}"))
    }
}

/// What [`Run::AutoWarm`] must do with the image [`Run::Jit`] left
#[derive(Clone, Copy, Debug)]
enum Warm {
    /// Answer from it
    Reuses,
    /// Compile its own: the model holds what its startup drew, which `check` cannot seed
    Redraws,
}

/// The cache of one spec's runs in [`Run::ALL`]'s order, removed once they are done, so none
/// reads an image from another test or the user, or leaves one behind
pub struct RunCache {
    home: tempfile::TempDir,
    image: Option<JitImage>,
    warm: Warm,
}

impl RunCache {
    pub fn new() -> Self {
        Self::expecting(Warm::Reuses)
    }

    fn expecting(warm: Warm) -> Self {
        Self {
            home: tempfile::tempdir().expect("a cache directory"),
            image: None,
            warm,
        }
    }

    /// Points `cmd`, which checks the spec as `run`, at this cache. [`Run::Rustc`] keeps the
    /// shared one, which holds the runner's compiled dependencies
    pub fn select<'c>(&self, cmd: &'c mut Command, run: Run) -> &'c mut Command {
        match run {
            Run::Rustc => cmd,
            Run::Interp
            | Run::AutoCold
            | Run::Jit
            | Run::JitCompact
            | Run::JitSpill
            | Run::AutoWarm => cmd.env("XDG_CACHE_HOME", self.home.path()),
        }
    }

    /// Notes what [`Run::Jit`]'s report says it left here, and requires [`Run::AutoWarm`]'s to
    /// have used it, or to have compiled its own where the model holds new draws
    pub fn settle(&mut self, run: Run, v: &Value) {
        match run {
            Run::Jit => self.image = Some(JitImage::of(v)),
            Run::AutoWarm => {
                let image = self
                    .image
                    .as_ref()
                    .expect("the JIT ran before the warm check");
                match self.warm {
                    Warm::Reuses => image.proves_warm(v),
                    Warm::Redraws => image.proves_redrawn(v),
                }
                .unwrap_or_else(|e| panic!("{e}: {v}"));
            }
            Run::Interp | Run::AutoCold | Run::JitCompact | Run::JitSpill | Run::Rustc => {}
        }
    }

    /// Where the image `key` names is kept
    pub fn image_path(&self, key: &str) -> PathBuf {
        (self.home.path()).join(format!("warpspec/v1/code/{key}.wscode"))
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
    report_of(fixture_command(module, args).envs(env.iter().copied()))
}

/// `warpspec check --cpu --json` of the fixture `module` with `args`, tier 0 on
fn fixture_command(module: &str, args: &[String]) -> Command {
    let (s, c) = (
        format!("{TIER0_SPECS}/{module}.tla"),
        format!("{TIER0_SPECS}/{module}.cfg"),
    );
    let mut all = vec!["check", &s, &c, "--cpu", "--json"];
    all.extend(args.iter().map(String::as_str));
    tier0(&all)
}

/// The exit code and JSON report of `cmd`
fn report_of(cmd: &mut Command) -> (Option<i32>, Value) {
    let out = cmd.output().expect("run warpspec");
    (out.status.code(), json(&out))
}

/// Asserts a cold check of the fixture `module` on the default backend, promoted before tier
/// 0 searches, reports `want`, returning the report: the compiled tier runs first, and tier
/// 0 takes over where the generator refuses the spec
pub fn assert_promoted(module: &str, want: &Tlc) -> Value {
    let args = ["--cpu-backend", AUTO_COLD].map(String::from);
    let (code, v) = check_fixture_env(module, &args, &[("WARPSPEC_TIER0_MAX_STATES", "0")]);
    assert_report(&format!("{module} promoted"), code, v, want)
}

/// `warpspec check` of the fixture `module` on `backend`, cold, so the default backend runs
/// tier 0 first
pub fn check_fixture(module: &str, backend: &str) -> (Option<i32>, Value) {
    let args = ["--cpu-backend", backend].map(String::from);
    check_fixture_with(module, &args)
}

/// `warpspec tlc -workers 1` on the fixture `module` and its cfg with `backend` as the CPU
/// backend, with tier 0 enabled for the default backend. Its exit
/// code and what it printed
pub fn tlc_fixture(module: &str, backend: &str) -> (Option<i32>, String) {
    let (s, c) = (
        format!("{TIER0_SPECS}/{module}.tla"),
        format!("{TIER0_SPECS}/{module}.cfg"),
    );
    let out = crate::harness::tier0(&["tlc", "-workers", "1", "-config", &c])
        .cpu_backend_arg(backend)
        .arg(&s)
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec tlc");
    (out.status.code(), crate::harness::stdout(&out))
}

/// Asserts `warpspec tlc` on the fixture `module` exits `exit` and prints each of `has` on
/// both the interpreter and the default backend
pub fn assert_tlc_adapter(module: &str, exit: i32, has: &[&str]) {
    for backend in ["interp", "auto"] {
        let (code, text) = tlc_fixture(module, backend);
        assert_eq!(
            code,
            Some(exit),
            "{module} under warpspec tlc on {backend}:\n{text}"
        );
        for line in has {
            assert!(
                text.contains(line),
                "{module} under warpspec tlc on {backend} lacks {line:?}:\n{text}"
            );
        }
    }
}

/// Asserts the check of the fixture `module` on `backend` reports `want`, returning the report
pub fn assert_tlc(module: &str, backend: &str, want: &Tlc) -> Value {
    let (code, v) = check_fixture(module, backend);
    assert_report(&format!("{module} under {backend}"), code, v, want)
}

/// Asserts the fixture `module`, checked with the extra flags `extra`, reports what `want`
/// says on every [`Run`]
pub fn assert_every_run(module: &str, extra: &[&str], want: &Expect) {
    assert_runs(module, extra, Warm::Reuses, want);
}

/// [`assert_every_run`] for a fixture whose compiled model holds values its startup drew, so
/// each check draws and compiles its own and none can run warm
pub fn assert_every_redrawn_run(module: &str, want: &Expect) {
    assert_runs(module, &[], Warm::Redraws, want);
}

fn assert_runs(module: &str, extra: &[&str], warm: Warm, want: &Expect) {
    visit_fixture_runs(module, extra, warm, |run, code, v| {
        assert_report(
            &format!("{module} {extra:?} on {run:?}"),
            code,
            v,
            &want.of(run),
        );
    });
}

/// Checks a fixture in each storage mode, distinguishing warm automatic selection from forced compilation
pub(crate) fn for_each_fixture_run(
    module: &str,
    extra: &[&str],
    inspect: impl FnMut(Run, Option<i32>, Value),
) {
    visit_fixture_runs(module, extra, Warm::Reuses, inspect);
}

fn visit_fixture_runs(
    module: &str,
    extra: &[&str],
    warm: Warm,
    mut inspect: impl FnMut(Run, Option<i32>, Value),
) {
    let spill = tempfile::tempdir().expect("a spill directory");
    let mut cache = RunCache::expecting(warm);
    for run in Run::active() {
        let mut args = run.args(&spill.path().join("spill"));
        args.extend(extra.iter().map(|s| s.to_string()));
        let (code, v) = report_of(cache.select(&mut fixture_command(module, &args), run));
        cache.settle(run, &v);
        inspect(run, code, v);
    }
}

/// Totals from a completed search or from where a search stopped
pub fn totals(v: &Value) -> &Value {
    [&v["stopped_bfs"], &v["compiled_bfs"]]
        .into_iter()
        .find(|t| !t.is_null())
        .unwrap_or(&v["stats"])
}

/// The exit code and report of checking module `M`, written with `tla` and `cfg` beside the
/// modules `others`, with the extra flags `extra` on every [`Run`], in [`Run::ALL`]'s order,
/// with tier 0 on as a user's check runs
pub fn check_every_run(
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    extra: &[&str],
) -> Vec<(Run, Option<i32>, Value)> {
    check_runs(&Run::ALL, tla, cfg, others, extra)
}

/// [`check_every_run`] on `runs` alone, [`Run::Jit`] before [`Run::AutoWarm`]
pub fn check_runs(
    runs: &[Run],
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    extra: &[&str],
) -> Vec<(Run, Option<i32>, Value)> {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, text) in others {
        write_module(dir.path(), name, text);
    }
    let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
    let spill = dir.path().join("spill");
    let mut cache = RunCache::new();
    Run::active()
        .into_iter()
        .filter(|r| runs.contains(r))
        .map(|r| {
            let mut args: Vec<String> = ["check", arg(&spec), arg(&conf), "--cpu", "--json"]
                .map(String::from)
                .to_vec();
            args.extend(r.args(&spill));
            args.extend(extra.iter().map(|s| s.to_string()));
            let mut cmd = tier0(&args.iter().map(String::as_str).collect::<Vec<_>>());
            let (code, v) = report_of(cache.select(&mut cmd, r));
            cache.settle(r, &v);
            (r, code, v)
        })
        .collect()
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
        Tlc::InitViolated(prop, trace) => {
            assert_eq!(code, Some(13), "{at}");
            assert_eq!(v["violation"]["kind"], "initial", "{at}");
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
        Tlc::InvReplay(exit, trace, (distinct, queue)) => {
            assert_eq!(code, Some(*exit), "{at}");
            assert_eq!(v["error"]["kind"], "evaluation", "{at}");
            assert_eq!(states(), *trace, "{at}");
            let totals = stop_totals(&v);
            assert_eq!(totals["distinct"], *distinct, "{at}");
            assert_eq!(totals["queue"], *queue, "{at}");
        }
        Tlc::InitEvaluation => {
            assert_eq!(code, Some(75), "{at}");
            assert_eq!(v["error"]["kind"], "init_evaluation", "{at}");
        }
        Tlc::ViewEvaluation => {
            assert_eq!(code, Some(75), "{at}");
            assert_eq!(v["error"]["kind"], "view_evaluation", "{at}");
        }
        Tlc::Successor(exit, kind, trace) => {
            assert_eq!(code, Some(*exit), "{at}");
            assert_eq!(v["error"]["kind"], *kind, "{at}");
            assert_eq!(states(), *trace, "{at}");
        }
        Tlc::ConfigValue(m) => {
            assert_eq!(code, Some(255), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["message"], *m, "{at}");
            for answer in ["stats", "stopped_bfs", "compiled_bfs", "violation", "trace"] {
                assert!(v[answer].is_null(), "{answer}: {at}");
            }
        }
        Tlc::Config(m) => {
            assert_eq!(code, Some(151), "{at}");
            assert_eq!(v["error"]["message"], *m, "{at}");
        }
        Tlc::Refused => {
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}");
        }
        Tlc::Stopped(kind) => {
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["error"]["kind"], *kind, "{at}");
        }
        Tlc::TooLarge => {
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert_eq!(v["error"]["kind"], "capacity", "{at}");
            assert_eq!(v["prints"], serde_json::json!([]), "{at}");
            for part in ["stats", "stopped_bfs", "compiled_bfs", "violation", "trace"] {
                assert!(v[part].is_null(), "{part} is part of an answer: {at}");
            }
        }
        Tlc::Unsupported => {
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert_eq!(v["error"]["kind"], crate::harness::refusal_kind(&v), "{at}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}");
            for answer in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
                assert!(v[answer].is_null(), "{answer} is part of an answer: {at}");
            }
        }
    }
    v
}

/// A module `name` whose body is `text`, written under `dir`
pub fn write_module(dir: &Path, name: &str, text: &str) {
    std::fs::write(
        dir.join(format!("{name}.tla")),
        format!("---- MODULE {name} ----\n{text}\n====\n"),
    )
    .expect("write the module");
}

/// The exit code and output of `warpspec tlc -workers 1 -fp 0 args` run in `dir` on
/// `backend`, with no GPU; [`AUTO_COLD`] runs the default backend, so
/// tier 0 checks first
pub fn tlc(dir: &Path, backend: &str, args: &[&str]) -> (Option<i32>, String) {
    let mut full = vec!["tlc", "-workers", "1", "-fp", "0"];
    full.extend_from_slice(args);
    let out = crate::harness::tier0(&full)
        .cpu_backend_arg(backend)
        .current_dir(dir)
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("warpspec tlc runs");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.code(), text)
}

/// The lines of `text` from the one starting `from` up to, not including, the first holding
/// `to` after it
pub fn between(text: &str, from: &str, to: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let Some(start) = lines.iter().position(|l| l.starts_with(from)) else {
        return String::new();
    };
    let end = lines[start..]
        .iter()
        .position(|l| l.contains(to))
        .map_or(lines.len(), |i| start + i);
    lines[start..end].join("\n")
}

/// Each active backend with its exit, from the exits of interp, a cold check, jit and rustc
pub fn exits_by_backend([interp, auto, jit, rustc]: [i32; 4]) -> Vec<(&'static str, i32)> {
    crate::harness::active_rows(
        [
            ("interp", interp),
            (AUTO_COLD, auto),
            ("jit", jit),
            ("rustc", rustc),
        ],
        |row| row.0,
    )
}

/// The storage modes a check runs under: exact, `--compact` and `--spill`, the spill
/// directory under `dir`
pub fn modes(dir: &Path, name: &str) -> [Vec<String>; 3] {
    let spill = dir.join(format!("spill-{name}"));
    let compact = ["--compact", "16", "--skip-liveness"].map(String::from);
    let mut spilled: Vec<String> = ["--compact", "16", "--slots", "64", "--spill"]
        .map(String::from)
        .to_vec();
    spilled.push(arg(&spill).to_string());
    spilled.extend(["--spill-ram", "0", "--skip-liveness"].map(String::from));
    [Vec::new(), compact.to_vec(), spilled]
}

/// `tla`/`cfg` checked on `backend` with extra arguments `extra`, as JSON
pub fn check(
    tla: &Path,
    cfg: &Path,
    backend: &str,
    extra: &[String],
) -> (Option<i32>, serde_json::Value) {
    let mut args = vec![
        "check",
        arg(tla),
        arg(cfg),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend(extra.iter().map(String::as_str));
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// The exit code and report of checking module `M` with `tla` and `cfg` beside the modules
/// `others`, on `backend` under each storage mode: exact, `--compact` and `--spill`, each
/// with the label it is reported by
pub fn check_modes(
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    backend: &str,
) -> Vec<(String, (Option<i32>, Value))> {
    check_modes_with_args(tla, cfg, others, backend, &[])
}

/// Check each storage mode with additional checker options
pub fn check_modes_with_args(
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    backend: &str,
    flags: &[&str],
) -> Vec<(String, (Option<i32>, Value))> {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, text) in others {
        std::fs::write(dir.path().join(format!("{name}.tla")), text).expect("write a module");
    }
    let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
    let spill = dir.path().join("spill");
    let compact: &[&str] = &["--compact", "32", "--skip-liveness"];
    let spilled = [compact, &["--spill", arg(&spill), "--spill-ram", "0"]].concat();
    [
        ("exact", &[][..]),
        ("compact", compact),
        ("spill", &spilled),
    ]
    .into_iter()
    // interp rejects compact and spilled storage. A cold default check uses the JIT for
    // both modes, which the JIT's own runs cover
    .filter(|(mode, _)| !matches!(backend, AUTO_COLD | "interp") || *mode == "exact")
    .map(|(mode, extra)| {
        let mut args = vec![
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ];
        args.extend_from_slice(flags);
        args.extend_from_slice(extra);
        let out = run(&args);
        (format!("{backend} {mode}"), (out.status.code(), json(&out)))
    })
    .collect()
}

/// What TLC gives for a check, which every backend and storage mode must give too
#[derive(Clone, Copy, Debug)]
pub enum Verdict {
    /// No error, with these distinct and generated counts
    Ok(u64, u64),
    /// The invariant or property of this name violated, exit 12 or 13
    Violated(i32, &'static str),
    /// An error with this exit code: 75 evaluating, 77 a tautology, 151 the cfg
    Error(i32),
    /// An error with this exit code and the trace to the state it stops on, each state by
    /// the value TLC prints for the variable named first
    ErrorTrace(i32, &'static str, &'static [&'static str]),
    /// TLC stops with an error warpspec does not reproduce, so it refuses (exit 1) rather
    /// than answer
    Refused,
    /// [`Tlc::Unsupported`], a typed refusal with no part of an answer
    Unsupported,
}

/// Check a startup-dependent verdict across every backend and storage mode
pub fn assert_startup_verdict(
    what: &str,
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    want: Verdict,
) {
    assert_verdict(what, tla, cfg, others, want);
}

/// Asserts checking module `M` with `tla` and `cfg` beside `others` gives `want` on every
/// backend and storage mode, `what` naming the case
pub fn assert_verdict(what: &str, tla: &str, cfg: &str, others: &[(&str, &str)], want: Verdict) {
    assert_verdicts(what, tla, cfg, others, want, want);
}

/// Asserts as [`assert_verdict`] does, wanting `exact` from the exact search, which checks
/// liveness, and `compact` from `--compact` and `--spill`, which skip it
pub fn assert_verdicts(
    what: &str,
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    exact: Verdict,
    compact: Verdict,
) {
    assert_each(what, tla, cfg, others, |_, at| {
        if at.ends_with("exact") {
            exact
        } else {
            compact
        }
    });
}

/// Asserts as [`assert_verdict`] does, wanting `compiled` from the compiled checks, which stop
/// on the spec (an overflow or a refusal), and `tier0` from the default check with tier 0 on,
/// which checks it past the compiled check's stop and reaches TLC's verdict
pub fn assert_verdict_past(
    what: &str,
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    compiled: Verdict,
    tier0: Verdict,
) {
    assert_each(what, tla, cfg, others, |b, _| {
        if b == AUTO_COLD { tier0 } else { compiled }
    });
}

/// Asserts the default check gives TLC's answer `want` through the interpreter, and that each
/// forced backend and each storage only a compiled search has refuses with no part of one
pub fn assert_interpreted_verdict(what: &str, tla: &str, cfg: &str, want: Verdict) {
    assert_each(what, tla, cfg, &[], |b, at| {
        if b == AUTO_COLD && at.ends_with("exact") {
            want
        } else {
            Verdict::Unsupported
        }
    });
}

/// Asserts one run's exit `code` and report `v` give `want`
pub fn assert_run(at: &str, code: Option<i32>, v: &Value, want: Verdict) {
    match want {
        Verdict::Ok(distinct, generated) => {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            let (d, g, _) = counts(v);
            assert_eq!((d, g), (distinct, generated), "{at}: {v}");
        }
        Verdict::Violated(exit, name) => {
            assert_eq!(code, Some(exit), "{at}: {v}");
            assert_eq!(v["violation"]["property"], name, "{at}: {v}");
        }
        Verdict::Error(exit) => {
            assert_eq!(code, Some(exit), "{at}: {v}");
            assert_eq!(v["violation"], Value::Null, "{at}: {v}");
        }
        Verdict::ErrorTrace(exit, var, states) => {
            assert_eq!(code, Some(exit), "{at}: {v}");
            assert_eq!(v["violation"], Value::Null, "{at}: {v}");
            let trace: Vec<&str> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("{at}: no trace: {v}"))
                .iter()
                .map(|s| s["tla"][var].as_str().unwrap_or_default())
                .collect();
            assert_eq!(trace, states, "{at}: {v}");
        }
        Verdict::Refused => assert_eq!(code, Some(1), "{at}: {v}"),
        Verdict::Unsupported => {
            assert_report(at, code, v.clone(), &Tlc::Unsupported);
        }
    }
}

/// Asserts each backend and storage mode's run gives `want(backend, mode)`
fn assert_each(
    what: &str,
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    want: impl Fn(&str, &str) -> Verdict,
) {
    for b in BACKENDS {
        for (at, (code, v)) in check_modes(tla, cfg, others, b) {
            let want = want(b, &at);
            let at = format!("{what} on {at}");
            assert_run(&at, code, &v, want);
        }
    }
}

/// Checks a full spec across both CPU backends and exact, compact, and spilled storage modes
pub fn check_all_modes(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    mut assert_case: impl FnMut(&str, Option<i32>, &Value),
) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let spill = dir.join(format!("spill-{name}"));
    let spill_s = arg(&spill).to_string();
    let modes: [(&str, &[&str]); 3] = [
        ("exact", &[]),
        ("compact", &["--compact", "16"]),
        (
            "spill",
            &["--compact", "16", "--spill", &spill_s, "--spill-ram", "0"],
        ),
    ];
    for backend in BACKENDS {
        for (label, extra) in modes {
            if backend == AUTO_COLD && label != "exact" {
                // tier 0 runs no compact or spilled search
                continue;
            }
            if label == "spill" {
                // each spilling run starts from an empty directory
                let _ = std::fs::remove_dir_all(&spill);
            }
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend_from_slice(extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("{name} {backend} {label}");
            assert_case(&at, out.status.code(), &v);
        }
    }
}

/// Whether `at`, a run as [`check_all_modes`] names it, is the default check with tier 0 on,
/// to which the compiled check hands an encoding overflow, so that it reaches TLC's verdict
pub fn tier0_on(at: &str) -> bool {
    at.split(' ').any(|w| w == AUTO_COLD)
}

/// What TLC 2.19 answers on a [`Step`], and so what warpspec must
#[derive(Clone, Copy, Debug)]
pub enum StepTlc {
    /// No error, with these distinct, generated and depth counts
    Holds((u64, u64, u64)),
    /// An error evaluating `Inv` in the second state (exit 76), which warpspec raises too
    Errs,
    /// An error evaluating `Inv` in the second state (exit 76), where the compiled backend
    /// cannot determine TLC's representation-dependent behavior and stops (`runner` /
    /// `unsettled`, exit 1) with no answer, while `auto` falls back to the interpreter and
    /// matches TLC
    StopsUnsure,
}

/// A spec whose `VARIABLE v` steps from 0 to 1, with `CONSTANTS m, n, t` (`m = m`, `n = n`,
/// `t = A_t`), whose invariant is TRUE at `v = 0` and `inv` at `v = 1`
pub struct Step<'a> {
    pub name: &'a str,
    pub defs: &'a str,
    pub inv: &'a str,
    /// A second variable `f`: its initial value and its value after the step
    pub f: Option<(&'a str, &'a str)>,
    pub want: StepTlc,
}

impl<'a> Step<'a> {
    /// The step case `name` checking `inv`
    pub fn new(name: &'a str, inv: &'a str, want: StepTlc) -> Self {
        Self {
            name,
            defs: "",
            inv,
            f: None,
            want,
        }
    }

    /// The spec's `.tla` and `.cfg`
    pub(crate) fn spec(&self) -> (String, String) {
        let (vars, init, next) = match self.f {
            None => ("v".to_string(), "v = 0".to_string(), "v' = 1".to_string()),
            Some((f0, f1)) => (
                "v, f".to_string(),
                format!("v = 0 /\\ f = {f0}"),
                format!("v' = 1 /\\ f' = {f1}"),
            ),
        };
        let name = self.name;
        let defs = self.defs;
        let inv = self.inv;
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nCONSTANTS m, n, t\nVARIABLES {vars}\n{defs}\nInit == {init}\nNext == {next}\nInv == IF v = 0 THEN TRUE ELSE {inv}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS\n m = m\n n = n\n t = A_t\n";
        (tla, cfg.to_string())
    }
}

/// Each step case gives TLC's answer, on both CPU backends in exact, compact and spilled
/// storage
pub fn steps_follow_tlc(dir: &Path, cases: &[Step<'_>]) {
    for case in cases {
        let (tla, cfg) = case.spec();
        check_all_modes(dir, case.name, &tla, &cfg, |at, code, v| {
            let (exit, result, kind) = match case.want {
                StepTlc::Holds(want) => {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    assert_eq!(counts(v), want, "{at}: {v}");
                    return;
                }
                StepTlc::Errs => (76, "error", "evaluation"),
                // auto falls back to the interpreter and raises TLC's error, while forced
                // compiled backends stop unsettled with no partial answer
                StepTlc::StopsUnsure if tier0_on(at) => {
                    assert_eq!(v["cpu_backend"], "interp", "{at}: {v}");
                    (76, "error", "evaluation")
                }
                StepTlc::StopsUnsure => {
                    assert_eq!(code, Some(1), "{at}: {v}");
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert_eq!(v["error"]["kind"], "runner", "{at}: {v}");
                    assert_eq!(v["error"]["reason"], "unsettled", "{at}: {v}");
                    assert!(
                        v["stats"].is_null() && v["trace"].is_null(),
                        "{at}: stopped report must carry no answer: {v}"
                    );
                    return;
                }
            };
            assert_eq!(code, Some(exit), "{at}: {v}");
            assert_eq!(v["result"], result, "{at}: {v}");
            assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 2, "{at}: {v}");
            assert_eq!(trace[1]["tla"]["v"], "1", "{at}: {v}");
        });
    }
}

/// The totals where a check stopped: a fallback's supersede the refused runner's partial
/// checkpoint, and a search that gave an answer has them in its stats
pub fn stop_totals(v: &Value) -> &Value {
    [
        &v["stopped_bfs"],
        &v["runner"]["stopped_bfs"],
        &v["compiled_bfs"],
    ]
    .into_iter()
    .find(|t| t.is_object())
    .unwrap_or(&v["stats"])
}

/// Whether run `v` on backend `b` with `extra` flags needs a compiled search of a spec only
/// the interpreter answers, where `unsupported` says no compiler takes the spec's construct
/// yet. The decline must name itself unsupported and carry no part of an answer. The default
/// check answers all the same. Under `--spill` a temporal check notes that the interpreter
/// keeps its graph in memory. `--compact` asks for storage only a compiled search has
pub fn left_to_interpreter(
    at: &str,
    (b, extra): (&str, &[&str]),
    unsupported: bool,
    code: Option<i32>,
    v: &Value,
) -> bool {
    let compiled = ["jit", "rustc"].contains(&b) || extra.contains(&"--compact");
    let left = unsupported && compiled;
    if left {
        assert_report(at, code, v.clone(), &Tlc::Unsupported);
    }
    left
}

/// Whether `v`, a run on `backend`, is the default check stopping with no verdict where tier
/// 0 declined the spec: tier 0 lists a lazy `\cap` or `\` as it builds it, before a
/// CONSTRAINT prunes the state or a later conjunct drops the successor, where TLC lists it
/// only when it fingerprints a state it keeps. It cannot rule out TLC's error and the check
/// stops, as a check may rather than answer unlike TLC
pub fn tier0_stops(backend: &str, code: Option<i32>, v: &Value) -> bool {
    backend == AUTO_COLD
        && code == Some(1)
        && v["result"] == "stopped"
        && v["tier0"]["outcome"] == "declined"
}

/// TLC's (distinct, generated, depth) where a check stopped: the final stats where the report
/// has them, else the totals where the search stopped ([`stop_totals`])
pub fn stopped_counts(v: &Value) -> (u64, u64, u64) {
    let s = if v["stats"].is_null() {
        stop_totals(v)
    } else {
        &v["stats"]
    };
    let n = |k: &str| s[k].as_u64().unwrap_or_else(|| panic!("{k}: {v}"));
    (n("distinct"), n("generated"), n("depth"))
}

/// What the runner `--build-only` builds for the rustc backend gives for `gen-cpu-bfs` with
/// `extra`: the search alone, whose summary says why it stopped where a `check` report drops
/// it. The JIT runs in the checker's own process and has no runner
pub fn run_bfs_files(spec: &Path, conf: &Path, extra: &[&str]) -> std::process::Output {
    let (code, v) = check(spec, conf, "rustc", &["--build-only".to_owned()]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["result"], "built", "{v}");
    let runner = Path::new(v["cache"]["dir"].as_str().expect("a cache dir")).join("runner");
    let bfs = |model: &str, extra: &[&str]| {
        std::process::Command::new(&runner)
            .args(["gen-cpu-bfs", "--model", model])
            .args(extra)
            .output()
            .expect("run the runner")
    };
    // the runner lists its one model's name when asked for one it does not have
    let unknown = bfs("?", &[]);
    let said = String::from_utf8_lossy(&unknown.stderr).into_owned();
    let (_, names) = said.split_once("; have ").expect(&said);
    let model = names.split(['\u{1b}', '\n']).next().expect("a model");
    bfs(model.trim(), extra)
}

/// How one check ends
#[derive(Clone, Copy, Debug)]
pub enum Ends {
    /// TLC's exit 0 with (distinct, generated, depth)
    Passes(u64, u64, u64),
    /// TLC's exit 75 on the initial state, with (distinct, generated, depth) where it stopped
    Raises(u64, u64, u64),
    /// TLC's exit `code`, reported as the error `kind`, with (distinct, generated, depth)
    /// where it stopped
    Fails {
        code: i32,
        kind: &'static str,
        counts: (u64, u64, u64),
    },
    /// TLC's exit 12 on the initial state
    Violates,
    /// A refusal: exit 1 with no totals
    Stops,
}

/// Asserts the check labeled `at` exited with `code` and reported `v` as `want` says
pub fn ends_as(at: &str, code: Option<i32>, v: &Value, want: Ends) {
    match want {
        Ends::Passes(d, g, depth) => {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(stopped_counts(v), (d, g, depth), "{at}: {v}");
        }
        Ends::Raises(d, g, depth) => ends_as(
            at,
            code,
            v,
            Ends::Fails {
                code: 75,
                kind: "evaluation",
                counts: (d, g, depth),
            },
        ),
        Ends::Fails {
            code: c,
            kind,
            counts,
        } => {
            assert_eq!(code, Some(c), "{at}: {v}");
            assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
            assert_eq!(stopped_counts(v), counts, "{at}: {v}");
        }
        Ends::Violates => {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["result"], "violation", "{at}: {v}");
        }
        Ends::Stops => {
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert!(v["stats"].is_null(), "{at}: {v}");
        }
    }
}

/// Asserts every [`Run`] of module `M` ends as TLC's `want`. Where `refused` names an error
/// kind, a forced compiled run stops by that kind with no part of an answer instead, unless an
/// initial state fails and the interpreter must find that failure
pub fn every_run_ends(
    what: &str,
    (tla, cfg, extra): (&str, &str, &[&str]),
    want: Ends,
    refused: Option<&str>,
) {
    let fails_initially = match want {
        Ends::Violates => true,
        Ends::Raises(_, _, depth) => depth <= 1,
        Ends::Fails { kind, counts, .. } => {
            matches!(kind, "evaluation" | "init_evaluation") && counts.2 <= 1
        }
        Ends::Passes(..) | Ends::Stops => false,
    };
    for (run, code, v) in check_every_run(tla, cfg, &[], extra) {
        let at = format!("{what} {run:?}");
        if fails_initially && crate::evaluation_order::leaves_initial_open(&v) {
            ends_as(&at, code, &v, want);
            continue;
        }
        match (run, refused) {
            (Run::Interp | Run::AutoCold | Run::AutoWarm, _) | (_, None) => {
                ends_as(&at, code, &v, want)
            }
            (Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc, Some(kind)) => {
                assert_refused(&at, code, &v, kind)
            }
        }
    }
}

/// Asserts the check labeled `at` stopped by the error `kind` with no part of an answer
pub fn assert_refused(at: &str, code: Option<i32>, v: &Value, kind: &str) {
    ends_as(at, code, v, Ends::Stops);
    assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
    assert_eq!(v["prints"], serde_json::json!([]), "{at}: {v}");
    for part in [
        "stopped_bfs",
        "violation",
        "trace",
        "lasso_trace",
        "simulation",
    ] {
        assert!(v[part].is_null(), "{part} is part of an answer: {at}: {v}");
    }
}
