//! Match one captured log against the model from one recorded startup

use crate::{
    cache::{RunnerDir, Store},
    request::{self, Cpu},
    runner::{Conformance, conform_child, jit::JitRun, rustc},
};
use clap::Args;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};
use std::{path::PathBuf, process::ExitCode, time::Instant};
use warpspec_abi::stop::StopKind;
use warpspec_gen::pipeline::{
    CompileOptions, CompilePlan, CompileRequest, CompileTarget, DeclineReason, EffectGrant,
    types::GenerationLimit,
};
use warpspec_host::conform::{
    Match, MatchOptions,
    observe::{FailedCheck, RawLog},
};
use warpspec_interp::{
    self as interp, ConformStop, ReadyRun, Recorded, RunConfig, StartupOutcome, Stop,
};
use warpspec_lir::ir::InitStop;

#[derive(Args)]
pub(crate) struct Conform {
    #[command(flatten)]
    generator: request::GeneratorFlags,
    #[command(flatten)]
    input: Input,
}

#[derive(Args)]
struct Input {
    /// Root TLA+ module
    spec: PathBuf,
    /// TLC configuration
    cfg: PathBuf,
    /// Observed states in JSON Lines or a JSON array
    log: PathBuf,
    #[command(flatten)]
    options: MatchOptions,
    /// CPU execution backend
    #[arg(long, value_enum)]
    cpu_backend: Option<Cpu>,
    /// Directory for compiled models
    #[arg(long)]
    cache_dir: Option<PathBuf>,
    /// Maximum space for the model cache
    #[arg(long, value_parser = request::parse_limit)]
    cache_max: Option<request::CacheLimit>,
    /// Keep this run out of the cache
    #[arg(long)]
    no_cache: bool,
    /// Print a single JSON report
    #[arg(long)]
    json: bool,
}

const EXIT_CONFORMS: u8 = 0;
const EXIT_INIT_MISMATCH: u8 = 20;
const EXIT_TRANSITION_MISMATCH: u8 = 21;
const EXIT_VIOLATION: u8 = 22;
const EXIT_ERROR: u8 = 1;
/// One state of a trace the runner reports, `line` naming the log line it matched or `None`
/// for a hidden step
#[derive(Debug, Deserialize, Serialize)]
struct Step {
    state: u64,
    line: Option<u64>,
    action: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    call: Option<String>,
    vars: Map<String, Value>,
    tla: Map<String, Value>,
}

/// A spec state's variables as JSON values and as TLA+ text
#[derive(Debug, Deserialize, Serialize)]
struct StateVals {
    vars: Map<String, Value>,
    tla: Map<String, Value>,
}

/// A variable an observation and a spec state disagree on
#[derive(Debug, Deserialize, Serialize)]
struct Diff {
    var: String,
    expected: Value,
    actual: Value,
    actual_tla: String,
}

/// A spec state near an observation no state matched
#[derive(Debug, Deserialize, Serialize)]
struct Candidate {
    /// How many observed variables it gets wrong, plus one when its action is not the one
    /// observed
    distance: u64,
    action: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    call: Option<String>,
    action_matches: bool,
    /// The actions from the matched state, hidden steps first
    steps: Vec<String>,
    state: StateVals,
    diff: Vec<Diff>,
    /// The line of the matched state it steps from; absent for an initial state
    #[serde(default, skip_serializing_if = "Option::is_none")]
    from_line: Option<u64>,
}

/// What the observation gave
#[derive(Debug, Deserialize, Serialize)]
struct Expected {
    vars: Map<String, Value>,
    action: Option<String>,
}

/// The states the observation before a mismatch matched
#[derive(Debug, Deserialize, Serialize)]
struct LastMatched {
    line: Option<u64>,
    total: u64,
    states: Vec<StateVals>,
}

/// An observation no spec state matched
#[derive(Debug, Deserialize, Serialize)]
struct Mismatch {
    line: u64,
    expected: Expected,
    nearest: Vec<Candidate>,
    /// Init's states, for the first observation
    #[serde(default, skip_serializing_if = "Option::is_none")]
    init_states: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    last_matched: Option<LastMatched>,
    /// The behavior up to the matched state the nearest candidate steps from
    #[serde(default, skip_serializing_if = "Option::is_none")]
    trace: Option<Vec<Step>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    notes: Vec<String>,
}

/// A check that failed along the log
#[derive(Debug, Deserialize, Serialize)]
struct Violation {
    /// The log line whose match the failing state is, or leads to
    line: Option<u64>,
    /// The failing state was reached in a hidden step before `line`
    hidden: bool,
    kind: FailedCheck,
    name: String,
    trace: Vec<Step>,
}

/// How the log ended
#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
enum Verdict {
    Conforms,
    InitMismatch { mismatch: Mismatch },
    TransitionMismatch { mismatch: Mismatch },
    Violation { violation: Violation },
}

impl Verdict {
    fn exit_code(&self) -> u8 {
        match self {
            Self::Conforms => EXIT_CONFORMS,
            Self::InitMismatch { .. } => EXIT_INIT_MISMATCH,
            Self::TransitionMismatch { .. } => EXIT_TRANSITION_MISMATCH,
            Self::Violation { .. } => EXIT_VIOLATION,
        }
    }
}

/// What the invariants and PROPERTIES checked along the log were
#[derive(Debug, Deserialize, Serialize)]
struct Checked {
    invariants: Vec<String>,
    properties: Vec<String>,
}

/// The runner's report of a log it walked
#[derive(Debug, Deserialize, Serialize)]
struct Run {
    observations: u64,
    /// Observations matched, the last one included when an invariant failed there
    matched: u64,
    hidden: u32,
    stutter: bool,
    /// Successors computed
    explored: u64,
    /// The most spec states one observation matched
    frontier_max: u64,
    /// The spec states the last observation matched, when the log conforms
    frontier: u64,
    seconds: f64,
    checked: Checked,
    /// Temporal PROPERTIES, which no finite log violates
    unchecked_properties: Vec<String>,
    notes: Vec<String>,
    /// A full-state spec behavior matching the log, when `--behavior` was requested and it conforms
    #[serde(default, skip_serializing_if = "Option::is_none")]
    behavior: Option<Vec<Step>>,
    #[serde(flatten)]
    verdict: Verdict,
}

#[derive(Debug)]
struct Failure {
    kind: StopKind,
    message: String,
}

impl Failure {
    fn usage(e: impl std::fmt::Display) -> Self {
        Self {
            kind: StopKind::Usage,
            message: e.to_string(),
        }
    }
    fn runner(e: impl std::fmt::Display) -> Self {
        Self {
            kind: StopKind::Runner,
            message: format!("{e:#}"),
        }
    }
    fn declined(e: impl std::fmt::Display) -> Self {
        Self {
            kind: StopKind::Generation,
            message: e.to_string(),
        }
    }
}

impl From<crate::dispatch::Run> for Failure {
    fn from(error: crate::dispatch::Run) -> Self {
        match error {
            crate::dispatch::Run::Declined(why) => Self::declined(why),
            crate::dispatch::Run::Failed(why) => Self::from(Stop::Fault(why)),
            crate::dispatch::Run::NoCargo => Self {
                kind: StopKind::Build,
                message: format!("{}; {}", rustc::NoCargo, rustc::NoCargo::HINT),
            },
        }
    }
}

impl From<ConformStop> for Failure {
    fn from(stop: ConformStop) -> Self {
        match stop {
            ConformStop::Log { line, message } => {
                let at = line.map_or_else(|| "log".to_owned(), |n| format!("log line {n}"));
                Self::usage(format!("{at}: {message}"))
            }
            ConformStop::Stop(e) => e.into(),
        }
    }
}

impl From<Stop> for Failure {
    fn from(s: Stop) -> Self {
        let kind = match s {
            // what startup printed is no part of a conformance failure
            Stop::Startup { stop, .. } => return Self::from(*stop),
            Stop::Fault(_) => StopKind::Runner,
            Stop::Output(_) => StopKind::Usage,
            Stop::Spec(_) => StopKind::Spec,
            Stop::NumberTooBig { site, .. } => match site {
                warpspec_interp::NumeralSite::Cfg => StopKind::Config,
                warpspec_interp::NumeralSite::Spec => StopKind::Spec,
            },
            Stop::Config(_)
            | Stop::ConfigFile(..)
            | Stop::OversizedCfgSet(_)
            | Stop::MissingNext
            | Stop::ConstantCheck { .. } => StopKind::Config,
            Stop::InvariantLevel { .. } => StopKind::InvariantLevel,
            Stop::Tautology => StopKind::Tautology,
            Stop::Limit(_) | Stop::Memory(_) | Stop::TableFull(_) => StopKind::Capacity,
            Stop::Unsupported(_)
            | Stop::NoBehavior
            | Stop::UncountedPossible(_)
            | Stop::MaybeEval(_) => StopKind::Generation,
        };
        Self {
            kind,
            message: s.message().into_owned(),
        }
    }
}

type Result<T> = std::result::Result<T, Failure>;

impl Conformance<Run> {
    fn finish(self) -> Result<Run> {
        match self {
            Self::Ok { conform } if matches!(conform.verdict, Verdict::Conforms) => Ok(*conform),
            Self::Nonconforming { conform } if !matches!(conform.verdict, Verdict::Conforms) => {
                Ok(*conform)
            }
            Self::LogError { log_error } => Err(Failure::usage(log_error)),
            Self::Incomplete { message } => Err(Failure::declined(message)),
            Self::Limit { message } => Err(Failure {
                kind: StopKind::Capacity,
                message,
            }),
            _ => Err(Failure::runner(
                "the runner status disagrees with its conformance verdict",
            )),
        }
    }
}

#[derive(Default)]
struct Execution {
    backend: Option<&'static str>,
    generate_s: f64,
    build_s: f64,
    notes: Vec<String>,
}

pub(crate) fn run(
    Conform {
        input: args,
        generator,
    }: Conform,
) -> ExitCode {
    let start = Instant::now();
    let mut execution = Execution::default();
    let result = execution.check(&args, generator);
    let code = result
        .as_ref()
        .map_or(EXIT_ERROR, |run| run.verdict.exit_code());
    if args.json {
        let mut out = json!({
            "tool": "warpspec", "version": env!("CARGO_PKG_VERSION"),
            "command": "conform", "exit_code": code,
            "spec": args.spec, "cfg": args.cfg, "log": args.log,
            "cpu_backend": execution.backend, "error": null, "cache": null,
            "timings": {
                "generate_s": execution.generate_s, "build_s": execution.build_s,
                "run_s": result.as_ref().ok().map(|r| r.seconds),
                "total_s": start.elapsed().as_secs_f64(),
            },
        });
        match result {
            Ok(mut run) => {
                run.notes.splice(..0, execution.notes);
                if let Value::Object(fields) =
                    serde_json::to_value(run).expect("conformance report")
                {
                    out.as_object_mut().unwrap().extend(fields);
                }
            }
            Err(e) => {
                out["verdict"] = json!("error");
                out["notes"] = json!(execution.notes);
                out["error"] =
                    json!({"kind": e.kind.as_wire(), "message": e.message, "hint": null});
                if e.kind == StopKind::Runner {
                    out["error"]["reason"] = json!(warpspec_abi::wire::StopDisposition::Fault);
                }
            }
        }
        println!("{out}");
    } else {
        for note in execution.notes {
            println!("Note: {note}");
        }
        match result {
            Ok(run) => print_human(&run),
            Err(e) => println!("Error: {}", e.message),
        }
    }
    ExitCode::from(code)
}

fn print_human(run: &Run) {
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
            let what = match v.kind {
                FailedCheck::Invariant => format!("Invariant {} is violated", v.name),
                FailedCheck::Action | FailedCheck::Initial => {
                    format!("Property {} is violated", v.name)
                }
                FailedCheck::InvariantError => {
                    format!("Invariant evaluation error in {}", v.name)
                }
                FailedCheck::PropertyError => {
                    format!("Property evaluation error in {}", v.name)
                }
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
fn plural(n: u64) -> &'static str {
    if n == 1 { "" } else { "s" }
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

pub(crate) fn usage(message: &str) {
    println!(
        "{}",
        json!({
            "tool": "warpspec", "command": "conform", "verdict": "error", "exit_code": EXIT_ERROR,
            "error": {"kind": "usage", "message": message, "hint": null}
        })
    );
}

impl Execution {
    fn check(&mut self, args: &Input, generator: request::GeneratorFlags) -> Result<Run> {
        let text = std::fs::read_to_string(&args.log)
            .map_err(|e| Failure::usage(format!("read log {}: {e}", args.log.display())))?;
        let log = RawLog::parse(&text).map_err(Failure::usage)?;
        let env = |key: &str| std::env::var_os(key);
        let cpu = request::cpu_backend(args.cpu_backend, &env).map_err(Failure::usage)?;
        let mut ignored = Vec::new();
        let cache = request::Cache::parse(
            args.cache_dir.clone(),
            args.cache_max,
            args.no_cache,
            &env,
            &mut ignored,
        )
        .map_err(Failure::usage)?;
        self.notes.extend(ignored.iter().map(ToString::to_string));
        let (options, compile) = generator.conform();
        // held for the whole run, so an upgrade waits for it and one that finished first stops
        // it before it reads or writes the cache or runs compiled code
        let pinned = crate::install::Pinned::acquire().map_err(Failure::runner)?;
        let store = Store::for_model(&args.spec, &args.cfg, &options, &cache, &pinned)
            .map_err(|e| Failure::usage(e.to_string()))?;
        let skip_liveness = options.skip_liveness;
        let config = RunConfig::recorded(options, Default::default());
        interp::startup(&args.spec, &args.cfg, config, |outcome| {
            let ready = match outcome {
                StartupOutcome::Ready(r) => r,
                StartupOutcome::Settled(done) => {
                    return Ok(Err(ConformStop::settled(done.verdict).into()));
                }
            };
            self.notes.extend_from_slice(&ready.startup_output().notes);
            // refused before dispatch, so a compiled runner that never reaches the construct
            // cannot answer what the interpreter refuses
            if let Err(stop) = ready.conform_refusal() {
                return Ok(Err(stop.into()));
            }
            if cpu != Cpu::Interp {
                let job = Match {
                    log: &log,
                    options: &args.options,
                    skip_liveness,
                };
                match self.compiled(&ready, cpu, compile, store.as_ref(), job, &text) {
                    Err(Failure {
                        kind: StopKind::Generation,
                        message,
                    }) if cpu == Cpu::Auto => {
                        self.notes.push(format!("Using the interpreter: {message}"));
                    }
                    other => return Ok(other),
                }
            }
            self.backend = Some("interp");
            let c = &args.options;
            let options = interp::ConformOptions {
                log_text: log,
                hidden: c.hidden,
                stutter: !c.no_stutter,
                invariants: !c.no_invariants,
                max_frontier: c.max_frontier,
                nearest: c.nearest,
                behavior: c.behavior,
            };
            Ok(ready
                .conform(&options)
                .map_err(Failure::from)
                .and_then(|report| serde_json::from_value(report).map_err(Failure::runner)))
        })?
    }

    fn compiled(
        &mut self,
        ready: &ReadyRun<'_, Recorded>,
        cpu: Cpu,
        flags: CompileOptions,
        store: Option<&Store>,
        job: Match<'_>,
        text: &str,
    ) -> Result<Run> {
        let start = Instant::now();
        let snap = ready.snapshot().map_err(Failure::declined)?;
        let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let input = snap.compiler_input(request).map_err(Failure::declined)?;
        // both engines buffer the ordered successors before matching the next observation
        let plan = CompilePlan::from(flags);
        let package =
            plan.compile(&input)
                .map_err(|e| match crate::dispatch::lower_decline(e) {
                    Err(stop) => Failure::from(stop),
                    Ok(
                        d @ DeclineReason::Budget {
                            limit: GenerationLimit::Requested(_),
                            ..
                        },
                    ) => Stop::Limit(d.to_string()).into(),
                    Ok(DeclineReason::ResourceLimit { stop, .. }) if cpu != Cpu::Auto => {
                        Stop::Limit(stop.to_string()).into()
                    }
                    Ok(d) => Failure::declined(d),
                })?;
        let model = package
            .lir()
            .ok_or_else(|| Failure::runner("missing CPU verdict model"))?;
        // an error in Init itself leaves the initial states before it, which can be enough
        match model.meta.init_stop {
            None | Some(InitStop::Eval(_) | InitStop::Generation { .. }) => {}
            Some(InitStop::View | InitStop::Constraint(_)) => {
                return Err(Failure::declined("incomplete initial states"));
            }
        }
        let bound = ready
            .bind_input(&input)
            .ok_or_else(|| Failure::runner("compiler input belongs to another run"))?;
        let request = ready
            .packed_request(&bound, &package)
            .map_err(|e| Failure::runner(e.message()))?;
        self.generate_s = start.elapsed().as_secs_f64();
        let build = Instant::now();
        let keyed = store.and_then(|s| s.keyed(ready.source_deps(), &input, plan, &package));
        if cpu == Cpu::Rustc {
            let source = rustc::prepare(&package, &request)
                .map_err(|e| Failure::from(crate::dispatch::Run::from(e)))?;
            self.backend = Some("rustc");
            let built = |e: color_eyre::Report| match e.is::<rustc::NoCargo>() {
                true => Failure::from(crate::dispatch::Run::NoCargo),
                false => Failure::runner(format!("{e:#}")),
            };
            let finish = |runner: &rustc::Runner| {
                conform_child(runner, job, text)
                    .map_err(Failure::runner)
                    .and_then(Conformance::finish)
            };
            if let Some(keyed) = keyed.as_ref().filter(|k| k.keeps_runners()) {
                let held = keyed.runner(&source).map_err(built)?;
                self.build_s = build.elapsed().as_secs_f64();
                return finish(&held.runner);
            }
            let scratch = RunnerDir::build_scratch(store, &source).map_err(built)?;
            self.build_s = build.elapsed().as_secs_f64();
            finish(&scratch.runner)
        } else {
            let jit = JitRun::with_image(&package, &request, || {
                keyed.as_ref()?.image().map(|(artifact, _)| artifact)
            })
            .map_err(|e| Failure::from(crate::dispatch::Run::from(e)))?;
            self.backend = Some("jit");
            self.build_s = build.elapsed().as_secs_f64();
            let value = jit.conform(job).map_err(Failure::runner)?;
            serde_json::from_value::<Conformance<Run>>(value)
                .map_err(Failure::runner)?
                .finish()
        }
    }
}
