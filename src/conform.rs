//! `warpspec conform`: whether a log of a real system's states, full or partial, is a behavior
//! of a spec. The model is generated and compiled as a CPU check's is (`check::prepare`), and
//! the runner's `gen-cpu-conform` driver walks the log (`warpspec_host::conform`)
//!
//! Exit codes: 0 the log conforms, 20 its first observation matches no initial state, 21 a
//! later one matches no state the spec reaches, 22 an invariant or an initial-state or
//! `[][A]_v` PROPERTY fails along it, and 1 for a usage, log, spec or build error

use std::path::{Path, PathBuf};
use std::time::Instant;

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};
use warpspec_host::conform::observe::RawLog;

use crate::check::{self, CheckOptions, Prep, Ready, Threads};
use crate::cpu_backend::CpuBackendChoice;
use crate::generator::GenFlags;
use crate::outcome::{EyreReport, Stop, StopKind};
use crate::report::Draft;
use crate::runner::{self, RunPlan, Search};

pub const EXIT_CONFORMS: u8 = 0;
pub const EXIT_INIT_MISMATCH: u8 = 20;
pub const EXIT_TRANSITION_MISMATCH: u8 = 21;
pub const EXIT_VIOLATION: u8 = 22;
pub const EXIT_ERROR: u8 = 1;

/// What `warpspec conform` was asked to do
pub struct ConformOptions {
    pub spec: PathBuf,
    pub cfg: PathBuf,
    pub log: PathBuf,
    pub hidden: u32,
    pub stutter: bool,
    pub invariants: bool,
    pub max_frontier: u64,
    pub nearest: usize,
    pub behavior: bool,
    pub cpu_backend: CpuBackendChoice,
    pub generator: GenFlags,
    pub cache_dir: Option<PathBuf>,
    pub cache_max: Option<crate::cache::CacheLimit>,
    pub no_cache: bool,
    /// Progress lines and notes on stderr
    pub progress: bool,
}

/// One state of a trace the runner reports, `line` naming the log line it matched or `None`
/// for a hidden step
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Step {
    pub state: u64,
    pub line: Option<u64>,
    pub action: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub call: Option<String>,
    pub vars: Map<String, Value>,
    pub tla: Map<String, Value>,
}

/// A spec state's variables as JSON values and as TLA+ text
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct StateVals {
    pub vars: Map<String, Value>,
    pub tla: Map<String, Value>,
}

/// A variable an observation and a spec state disagree on
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Diff {
    pub var: String,
    pub expected: Value,
    pub actual: Value,
    pub actual_tla: String,
}

/// A spec state near an observation no state matched
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Candidate {
    /// How many observed variables it gets wrong, plus one when its action is not the one
    /// observed
    pub distance: u64,
    pub action: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub call: Option<String>,
    pub action_matches: bool,
    /// The actions from the matched state, hidden steps first
    pub steps: Vec<String>,
    pub state: StateVals,
    pub diff: Vec<Diff>,
    /// The line of the matched state it steps from; absent for an initial state
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub from_line: Option<u64>,
}

/// What the observation gave
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Expected {
    pub vars: Map<String, Value>,
    pub action: Option<String>,
}

/// The states the observation before a mismatch matched
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct LastMatched {
    pub line: Option<u64>,
    pub total: u64,
    pub states: Vec<StateVals>,
}

/// An observation no spec state matched
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Mismatch {
    pub line: u64,
    pub expected: Expected,
    pub nearest: Vec<Candidate>,
    /// Init's states, for the first observation
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub init_states: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub last_matched: Option<LastMatched>,
    /// The behavior up to the matched state the nearest candidate steps from
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trace: Option<Vec<Step>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
}

/// A check that failed along the log
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Violation {
    /// The log line whose match the failing state is, or leads to
    pub line: Option<u64>,
    /// The failing state was reached in a hidden step before `line`
    pub hidden: bool,
    /// `invariant`, `invariant evaluation error`, `invariant encoding overflow`,
    /// `initial-state property`, `action property` or `property evaluation error`
    pub kind: String,
    pub name: String,
    pub trace: Vec<Step>,
}

/// How the log ended
#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Verdict {
    Conforms,
    InitMismatch { mismatch: Mismatch },
    TransitionMismatch { mismatch: Mismatch },
    Violation { violation: Violation },
}

impl Verdict {
    pub fn exit_code(&self) -> u8 {
        match self {
            Self::Conforms => EXIT_CONFORMS,
            Self::InitMismatch { .. } => EXIT_INIT_MISMATCH,
            Self::TransitionMismatch { .. } => EXIT_TRANSITION_MISMATCH,
            Self::Violation { .. } => EXIT_VIOLATION,
        }
    }
}

/// What the invariants and PROPERTIES checked along the log were
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Checked {
    pub invariants: Vec<String>,
    pub properties: Vec<String>,
}

/// The runner's report of a log it walked
#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Run {
    pub observations: u64,
    /// Observations matched, the last one included when an invariant failed there
    pub matched: u64,
    pub hidden: u32,
    pub stutter: bool,
    /// Successors computed
    pub explored: u64,
    /// The most spec states one observation matched
    pub frontier_max: u64,
    /// The spec states the last observation matched, when the log conforms
    pub frontier: u64,
    pub seconds: f64,
    pub checked: Checked,
    /// Temporal PROPERTIES, which no finite log violates
    pub unchecked_properties: Vec<String>,
    pub notes: Vec<String>,
    /// A full-state spec behavior matching the log, when `--behavior` was requested and it conforms
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub behavior: Option<Vec<Step>>,
    #[serde(flatten)]
    pub verdict: Verdict,
}

/// A log line the spec's names do not resolve
#[derive(Debug, Clone, Deserialize)]
struct LogError {
    line: Option<u64>,
    message: String,
}

/// The runner's stdout, by its `status`
#[derive(Debug, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
enum RunnerOut {
    Ok { conform: Box<Run> },
    Nonconforming { conform: Box<Run> },
    LogError { log_error: LogError },
}

/// How `warpspec conform` ended
pub enum Outcome {
    Run(Box<Run>),
    Stopped(Stop),
}

/// A finished `warpspec conform`
pub struct Report {
    pub draft: Draft,
    pub log: PathBuf,
    pub outcome: Outcome,
}

impl Report {
    pub fn exit_code(&self) -> u8 {
        match &self.outcome {
            Outcome::Run(r) => r.verdict.exit_code(),
            Outcome::Stopped(_) => EXIT_ERROR,
        }
    }
}

fn log_stop(line: Option<u64>, message: &str) -> Stop {
    let at = line.map_or_else(|| "log".to_string(), |n| format!("log line {n}"));
    Stop::new(StopKind::Usage, format!("{at}: {message}"))
}

/// Runs `warpspec conform`; every failure ends up as the report's outcome
pub fn run(opts: ConformOptions) -> Report {
    let start = Instant::now();
    let mut draft = Draft::new(Some(&opts.spec));
    let result =
        crate::generator::CheckGenerator::new(warpspec_abi::effect_gate::AfterSearch::Nothing)
            .and_then(|mut generator| {
                let result = run_into(&opts, &mut draft, &mut generator);
                generator
                    .effects
                    .lock()
                    .finish_conformance(result.is_ok())?;
                result
            });
    let outcome = match result {
        Ok(run) => Outcome::Run(run),
        Err(stop) => {
            draft.prints.clear();
            Outcome::Stopped(stop)
        }
    };
    draft.timings.total_s = start.elapsed().as_secs_f64();
    Report {
        draft,
        log: std::path::absolute(&opts.log).unwrap_or(opts.log),
        outcome,
    }
}

fn run_into(
    opts: &ConformOptions,
    draft: &mut Draft,
    generator: &mut crate::generator::CheckGenerator,
) -> Result<Box<Run>, Stop> {
    let usage = |m: String| Stop::new(StopKind::Usage, m);
    // a malformed log stops before any model is generated or built
    let text = std::fs::read_to_string(&opts.log)
        .map_err(|e| usage(format!("read the log {}: {e}", opts.log.display())))?;
    RawLog::parse(&text).map_err(|e| log_stop(e.line.map(|n| n as u64), &e.message))?;
    let log = std::path::absolute(&opts.log)
        .map_err(|e| usage(format!("{}: {e}", opts.log.display())))?;

    if opts.cpu_backend == CpuBackendChoice::Interp {
        return run_interp(opts, draft, generator, text, None);
    }

    let check = check_options(opts);
    // conformance prints no counterexample, so what evaluates its traces goes unused
    let mut after = None;
    // the prepared check owns the scratch space a `--no-cache` model lives in, so it stays
    // until the runner is done
    let prepared = check::prepare(&check, generator, draft, &mut after, None);
    let ready: Box<Ready> = match prepared {
        Ok(Prep::Ready(r)) => r,
        Ok(
            Prep::Done(crate::outcome::Verdict::Stopped(stop))
            | Prep::Settled(crate::outcome::Verdict::Stopped(stop)),
        ) if stop.kind == StopKind::Generation
            && opts.cpu_backend == CpuBackendChoice::Auto
            && !crate::interp::disabled() =>
        {
            let reason = stop
                .message
                .lines()
                .next()
                .unwrap_or(&stop.message)
                .to_string();
            return match run_interp(opts, draft, generator, text, Some(reason)) {
                Ok(run) => Ok(run),
                Err(istop) if istop.kind == StopKind::Usage => Err(istop),
                Err(_) => Err(stop),
            };
        }
        // a false ASSUME, or anything else the spec stops on before a runner runs
        Ok(Prep::Done(v) | Prep::Settled(v)) => {
            return Err(Stop::new(StopKind::Generation, crate::report::describe(&v)));
        }
        Err(stop)
            if stop.kind == StopKind::Generation
                && opts.cpu_backend == CpuBackendChoice::Auto
                && !crate::interp::disabled() =>
        {
            let reason = stop
                .message
                .lines()
                .next()
                .unwrap_or(&stop.message)
                .to_string();
            return match run_interp(opts, draft, generator, text, Some(reason)) {
                Ok(run) => Ok(run),
                Err(istop) if istop.kind == StopKind::Usage => Err(istop),
                Err(_) => Err(stop),
            };
        }
        Err(stop) => return Err(stop),
    };
    let plan = RunPlan {
        threads: 1,
        skip_liveness: opts.generator.skip_liveness,
        no_deadlock: true,
        // `gen-cpu-conform` omits the conforming behavior trace when `--no-trace` is set;
        // mismatch and violation traces are always reported
        no_trace: !opts.behavior,
        fp128: false,
        search: Search::Conform(runner::Conform {
            log,
            hidden: opts.hidden,
            stutter: opts.stutter,
            invariants: opts.invariants,
            max_frontier: opts.max_frontier,
            nearest: opts.nearest,
        }),
    };
    let output = runner::run(&ready.exe, &plan)?;
    draft.timings.run_s = output.seconds;
    parse_output(&output.stdout, &output.stderr)
}

/// Runs `warpspec conform` directly on the tier-0 interpreter (`warpspec-interp`), used for
/// `--cpu-backend interp` and as fallback when compiled codegen refuses a spec.
fn run_interp(
    opts: &ConformOptions,
    draft: &mut Draft,
    generator: &crate::generator::CheckGenerator,
    log_text: String,
    fallback_reason: Option<String>,
) -> Result<Box<Run>, Stop> {
    let start = Instant::now();
    let inputs = crate::check::Inputs::resolve(&opts.spec, Some(&opts.cfg))?;
    if fallback_reason.is_some() {
        generator.effects.lock().fallback(false)?;
    } else {
        generator
            .effects
            .lock()
            .first(warpspec_abi::effect_gate::FirstOwner::Tier0)?;
    }
    let grant = warpspec_interp::LiveEffects::new(generator.effects.clone());
    let iopts = warpspec_interp::Options {
        counterexample: false,
        finalizers: warpspec_interp::FinalizerOwner::Caller,
        lib_first: opts.generator.lib_first.clone(),
        libs: opts.generator.libs.clone(),
        skip_liveness: opts.generator.skip_liveness,
        no_deadlock: true,
        slots: None,
        after_assigned: opts.generator.after_assigned,
        max_set_size: opts
            .generator
            .max_set_size
            .unwrap_or(warpspec_interp::DEFAULT_MAX_SET_SIZE),
        symmetry_liveness: warpspec_interp::SymmetryLiveness::Unreduced,
        fp: opts.generator.fp.map(crate::generator::FpIndex::get),
        seed: None,
        workers: opts.generator.workers.get(),
        coverage: false,
        dump: None,
        continue_search: false,
        simulate_mode: false,
        jvm: opts.generator.jvm_properties.to_sema(),
        generate_spec_te: opts.generator.generate_spec_te
            && !warpspec_interp::is_te_spec_file(&opts.spec),
    };
    let copts = warpspec_interp::ConformOptions {
        log_text,
        hidden: opts.hidden,
        stutter: opts.stutter,
        invariants: opts.invariants,
        max_frontier: opts.max_frontier,
        nearest: opts.nearest,
        behavior: opts.behavior,
    };
    let limits = warpspec_interp::Limits {
        memory: crate::interp::memory_limit(),
        ..Default::default()
    };
    let config = warpspec_interp::RunConfig {
        grant,
        limits,
        options: iopts,
    };
    let val = match warpspec_interp::conform(&inputs.spec, &inputs.cfg, &copts, config) {
        Ok(v) => v,
        Err(warpspec_interp::ConformStop::Log { line, message }) => {
            return Err(log_stop(line, &message));
        }
        Err(warpspec_interp::ConformStop::Stop(warpspec_interp::Stop::Spec(m))) => {
            return Err(Stop::new(StopKind::Spec, m));
        }
        Err(warpspec_interp::ConformStop::Stop(warpspec_interp::Stop::Config(m))) => {
            return Err(Stop::new(StopKind::Config, m));
        }
        Err(warpspec_interp::ConformStop::Stop(warpspec_interp::Stop::Memory(m))) => {
            return Err(Stop::new(StopKind::Capacity, m));
        }
        Err(warpspec_interp::ConformStop::Stop(warpspec_interp::Stop::Limit(m))) => {
            return Err(Stop::new(StopKind::Usage, m));
        }
        Err(warpspec_interp::ConformStop::Stop(e)) => {
            return Err(Stop::new(StopKind::Generation, e.message().to_string()));
        }
    };
    generator
        .effects
        .lock()
        .accept_interpreter(warpspec_abi::effect_gate::StartupOutcome::Evaluated)?;
    let run: Run = serde_json::from_value(val).map_err(|e| {
        Stop::new(
            StopKind::Runner,
            format!("the interpreter's conformance report did not parse: {e}"),
        )
    })?;
    draft.spec = Some(inputs.spec);
    draft.cfg = Some(inputs.cfg);
    draft.backend = Some("cpu");
    draft.cpu_backend = Some(crate::cpu_backend::CpuBackend::Interp);
    draft.threads = Some(1);
    draft.timings.run_s = start.elapsed().as_secs_f64();
    if let Some(why) = fallback_reason {
        draft.notes.push(format!(
            "the compiled pipeline refused the spec ({why}); the interpreter checked conformance instead"
        ));
    }
    Ok(Box::new(run))
}

/// The runner's report, from its stdout, or the error it stopped on, from its stderr
fn parse_output(stdout: &str, stderr: &str) -> Result<Box<Run>, Stop> {
    let last = stdout
        .lines()
        .rev()
        .find(|l| l.trim_start().starts_with('{'));
    match last.map(serde_json::from_str::<RunnerOut>) {
        Some(Ok(RunnerOut::Ok { conform } | RunnerOut::Nonconforming { conform })) => Ok(conform),
        Some(Ok(RunnerOut::LogError { log_error })) => {
            Err(log_stop(log_error.line, &log_error.message))
        }
        Some(Err(e)) => Err(Stop::new(
            StopKind::Runner,
            format!("the runner's report did not parse: {e}"),
        )),
        None => Err(Stop::new(
            StopKind::Runner,
            EyreReport::parse(stderr).message(),
        )),
    }
}

/// The CPU check `opts` prepares its model as
fn check_options(opts: &ConformOptions) -> CheckOptions {
    CheckOptions {
        spec: opts.spec.clone(),
        cfg: Some(opts.cfg.clone()),
        backend: crate::backend::BackendChoice::Cpu,
        cpu_backend: opts.cpu_backend,
        simulate: None,
        replay: None,
        seed: None,
        threads: Threads::Fixed(std::num::NonZeroUsize::MIN),
        // a log is matched against the spec's states, never searched for
        view_order: crate::check::ViewOrder::Free,
        slots: None,
        compact: None,
        fp128: false,
        no_dense_bitmap: false,
        frontier: None,
        gpu_device: None,
        spill: None,
        auto_ram: None,
        checkpoint: None,
        generator: opts.generator.clone(),
        dfid: None,
        no_deadlock: true,
        no_trace: false,
        trace_limit: None,
        max_set_size: None,
        continue_search: false,
        cache_dir: opts.cache_dir.clone(),
        cache_max: opts.cache_max,
        no_cache: opts.no_cache,
        build_only: false,
        install_nvrtc: false,
        progress: opts.progress,
        diagnostics: runner::Diagnostics::default(),
        trace_output: Default::default(),
        // a log is checked against the spec's own states, never the reduced graph
        symmetry_liveness: None,
        lncheck_off: false,
        // a log is matched against the layout its flags give, which a wider one would change
        auto_widen: false,
    }
}

impl Report {
    pub fn to_json(&self) -> Value {
        let path = |p: &Option<PathBuf>| p.as_ref().map(|p| p.display().to_string());
        let (verdict, error) = match &self.outcome {
            Outcome::Run(r) => (serde_json::to_value(r).unwrap_or(Value::Null), Value::Null),
            Outcome::Stopped(s) => (
                Value::Null,
                json!({"kind": s.kind, "message": s.message, "hint": s.hint}),
            ),
        };
        let mut out = json!({
            "tool": "warpspec",
            "version": env!("CARGO_PKG_VERSION"),
            "command": "conform",
            "verdict": match &self.outcome {
                Outcome::Run(r) => verdict_name(&r.verdict),
                Outcome::Stopped(_) => "error",
            },
            "exit_code": self.exit_code(),
            "spec": path(&self.draft.spec).or_else(|| path(&self.draft.spec_arg)),
            "cfg": path(&self.draft.cfg),
            "log": self.log.display().to_string(),
            "cpu_backend": self.draft.cpu_backend.map(crate::cpu_backend::CpuBackend::name),
            "error": error,
            "notes": self.draft.notes,
            "cache": self.draft.cache.as_ref().map(|c| json!({ "key": c.key, "inputs_hit": c.inputs_hit, "hit": c.hit })),
            "timings": {
                "generate_s": self.draft.timings.generate_s,
                "build_s": self.draft.timings.build_s,
                "run_s": self.draft.timings.run_s,
                "total_s": self.draft.timings.total_s,
            },
        });
        // the runner's report, verdict and details at the top level
        if let (Some(o), Value::Object(run)) = (out.as_object_mut(), verdict) {
            for (k, v) in run {
                if k == "notes" {
                    if let (Some(Value::Array(all)), Value::Array(more)) = (o.get_mut("notes"), v) {
                        all.extend(more);
                    }
                } else if k != "verdict" {
                    o.insert(k, v);
                }
            }
        }
        out
    }

    pub fn print_human(&self) {
        let file = |p: &Path| {
            p.file_name().map_or_else(
                || p.display().to_string(),
                |f| f.to_string_lossy().into_owned(),
            )
        };
        if let (Some(spec), Some(cfg)) = (&self.draft.spec, &self.draft.cfg) {
            let backend = self
                .draft
                .cpu_backend
                .map_or(String::new(), |b| format!(" (CPU, {})", b.name()));
            println!(
                "Checking log {} against {} with {}{backend}",
                file(&self.log),
                file(spec),
                file(cfg)
            );
        }
        let run = match &self.outcome {
            Outcome::Stopped(s) => {
                println!("Error: {}", s.message);
                if let Some(h) = &s.hint {
                    println!("Hint: {h}");
                }
                return;
            }
            Outcome::Run(r) => r,
        };
        for n in &run.notes {
            println!("Note: {n}");
        }
        let mode = format!(
            "--hidden {}, stuttering {}",
            run.hidden,
            if run.stutter { "allowed" } else { "refused" }
        );
        match &run.verdict {
            Verdict::Conforms => {
                println!(
                    "The log conforms to the spec: {} observation{} matched ({mode}).",
                    run.observations,
                    plural(run.observations)
                );
                println!(
                    "Spec states matching the last observation: {}; most matching one observation: {}; successors computed: {}.",
                    run.frontier, run.frontier_max, run.explored
                );
                if let Some(behavior) = &run.behavior {
                    println!("Matching behavior:");
                    print_trace(behavior);
                }
            }
            Verdict::InitMismatch { mismatch: m } => {
                println!(
                    "Error: log line {} matches none of the spec's {} initial state{}.",
                    m.line,
                    m.init_states.unwrap_or(0),
                    plural(m.init_states.unwrap_or(0))
                );
                print_expected(m);
                print_nearest(m, "Nearest initial states");
            }
            Verdict::TransitionMismatch { mismatch: m } => {
                let from = m
                    .last_matched
                    .as_ref()
                    .and_then(|l| l.line)
                    .map_or_else(String::new, |l| format!(" from line {l}"));
                println!(
                    "Error: log line {} matches no state the spec reaches{from} ({mode}).",
                    m.line
                );
                print_expected(m);
                if let Some(l) = &m.last_matched {
                    println!(
                        "States matched at line {} ({} in all{}):",
                        l.line.unwrap_or(0),
                        l.total,
                        if (l.states.len() as u64) < l.total {
                            format!(", {} shown", l.states.len())
                        } else {
                            String::new()
                        }
                    );
                    for s in &l.states {
                        println!("{}", indent(&tla_state(&s.tla), "  "));
                    }
                }
                print_nearest(m, "Nearest successors");
                for n in &m.notes {
                    println!("Note: {n}");
                }
                if let Some(t) = &m.trace {
                    println!("The behavior matched up to the nearest successor's state:");
                    print_trace(t);
                }
            }
            Verdict::Violation { violation: v } => {
                let what = match v.kind.as_str() {
                    "invariant" => format!("Invariant {} is violated", v.name),
                    "action property" | "initial-state property" => {
                        format!("Property {} is violated", v.name)
                    }
                    other => format!("{} in {}", capitalize(other), v.name),
                };
                let at = match (v.line, v.hidden) {
                    (Some(l), true) => format!(" in a hidden step before log line {l}"),
                    (Some(l), false) => format!(" at log line {l}"),
                    (None, _) => String::new(),
                };
                println!("Error: {what}{at}.");
                println!("Error: The behavior up to this point is:");
                print_trace(&v.trace);
            }
        }
        if !run.unchecked_properties.is_empty() {
            println!(
                "Temporal properties not checked against a finite log: {}",
                run.unchecked_properties.join(", ")
            );
        }
    }
}

fn verdict_name(v: &Verdict) -> &'static str {
    match v {
        Verdict::Conforms => "conforms",
        Verdict::InitMismatch { .. } => "init_mismatch",
        Verdict::TransitionMismatch { .. } => "transition_mismatch",
        Verdict::Violation { .. } => "violation",
    }
}

fn plural(n: u64) -> &'static str {
    if n == 1 { "" } else { "s" }
}

fn capitalize(s: &str) -> String {
    let mut c = s.chars();
    c.next()
        .map_or_else(String::new, |f| f.to_uppercase().chain(c).collect())
}

fn indent(s: &str, by: &str) -> String {
    s.lines()
        .map(|l| format!("{by}{l}"))
        .collect::<Vec<_>>()
        .join("\n")
}

/// A state's TLA+ text as TLC prints a state: one conjunct a variable
fn tla_state(tla: &Map<String, Value>) -> String {
    let text = |v: &Value| v.as_str().map_or_else(|| v.to_string(), str::to_string);
    if tla.len() == 1 {
        let (k, v) = tla.iter().next().expect("one variable");
        return format!("{k} = {}", text(v));
    }
    tla.iter()
        .map(|(k, v)| format!("/\\ {k} = {}", text(v)))
        .collect::<Vec<_>>()
        .join("\n")
}

fn print_expected(m: &Mismatch) {
    println!("Log line {} observed:", m.line);
    if let Some(a) = &m.expected.action {
        println!("  action {a}");
    }
    if m.expected.vars.is_empty() {
        println!("  (no variables)");
    }
    for (k, v) in &m.expected.vars {
        println!("  {k} = {v}");
    }
}

fn print_nearest(m: &Mismatch, title: &str) {
    if m.nearest.is_empty() {
        println!("{title}: none; the spec has no candidate state here.");
        return;
    }
    println!("{title}:");
    for (i, c) in m.nearest.iter().enumerate() {
        let via = if c.steps.len() > 1 {
            format!(" via {}", c.steps.join(" -> "))
        } else {
            String::new()
        };
        let action = c.call.as_deref().unwrap_or(&c.action);
        let mut wrong = Vec::new();
        if !c.diff.is_empty() {
            wrong.push(format!(
                "{} variable{} differ{}",
                c.diff.len(),
                plural(c.diff.len() as u64),
                if c.diff.len() == 1 { "s" } else { "" }
            ));
        }
        if !c.action_matches {
            wrong.push("its action is not the one observed".to_string());
        }
        println!("  {}. <{action}>{via}: {}", i + 1, wrong.join("; "));
        for d in &c.diff {
            println!(
                "       {}: log has {}, spec has {}",
                d.var, d.expected, d.actual_tla
            );
        }
        println!("{}", indent(&tla_state(&c.state.tla), "     "));
    }
}

fn print_trace(steps: &[Step]) {
    for s in steps {
        let line = s
            .line
            .map_or_else(|| " (hidden)".to_string(), |l| format!(" (log line {l})"));
        let action = s.call.as_deref().unwrap_or(&s.action);
        println!("State {}{line}: <{action}>", s.state);
        println!("{}\n", tla_state(&s.tla));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runner_reports_parse_by_status() {
        let conform = r#"{"status":"nonconforming","conform":{"observations":3,"matched":1,"hidden":0,"stutter":true,"explored":4,"frontier_max":1,"frontier":0,"seconds":0.1,"checked":{"invariants":["TypeOK"],"properties":[]},"unchecked_properties":[],"notes":[],"verdict":"transition_mismatch","mismatch":{"line":2,"expected":{"vars":{"x":9},"action":null},"nearest":[],"last_matched":{"line":1,"total":1,"states":[]}}}}"#;
        let run = parse_output(conform, "").expect("a report");
        assert_eq!(run.verdict.exit_code(), EXIT_TRANSITION_MISMATCH);
        let Verdict::TransitionMismatch { mismatch } = &run.verdict else {
            panic!("a transition mismatch")
        };
        assert_eq!(mismatch.line, 2);

        let bad = r#"{"status":"log_error","log_error":{"line":4,"message":"unknown variable y"}}"#;
        let stop = parse_output(bad, "").expect_err("a log error");
        assert_eq!(stop.kind, StopKind::Usage);
        assert_eq!(stop.message, "log line 4: unknown variable y");

        let crashed = parse_output("", "Error: \n   0: model library failed\n").err();
        assert_eq!(
            crashed.map(|s| (s.kind, s.message)),
            Some((StopKind::Runner, "model library failed".to_string()))
        );

        let with_behavior = r#"{"status":"ok","conform":{"observations":1,"matched":1,"hidden":0,"stutter":true,"explored":0,"frontier_max":1,"frontier":1,"seconds":0.01,"checked":{"invariants":[],"properties":[]},"unchecked_properties":[],"notes":[],"behavior":[{"state":1,"line":1,"action":"Initial predicate","vars":{"x":0},"tla":{"x":"0"}}],"verdict":"conforms"}}"#;
        let run = parse_output(with_behavior, "").expect("conforms with behavior");
        assert_eq!(run.verdict.exit_code(), EXIT_CONFORMS);
        assert_eq!(run.behavior.as_ref().map(Vec::len), Some(1));
    }

    #[test]
    fn observe_accepts_json_arrays_and_envelope_metadata() {
        let vars = &["x", "msgs"];
        let slots = &["Send(p1,0)", "Recv"];
        let raw = RawLog::parse(
            r#"[
                {"state": {"x": 1}, "timestamp": 100, "trace_id": "t1", "action": null},
                {"state": {"x": 2, "msgs": []}, "action": "Send", "extra": true}
            ]"#,
        )
        .expect("array parses");
        let log = raw.resolve(vars, slots).expect("resolves");
        assert_eq!(log.steps.len(), 2);
        assert_eq!(log.steps[0].line, 1);
        assert!(log.steps[0].action.is_none());
        assert_eq!(log.steps[1].line, 2);
        assert_eq!(
            log.steps[1].action.as_ref().map(|a| a.name.as_str()),
            Some("Send")
        );

        let flat_err = RawLog::parse(r#"{"x": 1, "timestamp": 100}"#)
            .expect("parses")
            .resolve(vars, slots)
            .expect_err("flat rejects unknown keys");
        assert!(flat_err.message.contains("unknown variable timestamp"));

        let misplaced = RawLog::parse(r#"{"state": {"x": 1}, "x": 2}"#)
            .expect("parses")
            .resolve(vars, slots)
            .expect_err("misplaced spec var in envelope");
        assert!(misplaced.message.contains("outside \"state\""));

        let bad_action = RawLog::parse(r#"{"state": {"x": 1}, "Action": "Send"}"#)
            .expect("parses")
            .resolve(vars, slots)
            .expect_err("mistyped Action in envelope");
        assert!(bad_action.message.contains("use \"action\""));
    }
}
