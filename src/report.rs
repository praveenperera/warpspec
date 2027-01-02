//! Publish a check only after all finalizers have run
mod answer;
mod continued;
mod dfid;
mod diagnostics;
mod draft;
mod dump;
mod fallback;
mod hint;
mod model;
pub(crate) use dfid::Dfid;
pub(crate) use dump::Staged;
pub(crate) use fallback::{
    CompareCounts, CompareMismatch, CompareReport, CompareStatus, CompiledCompareOutcome,
    CompiledCompareSide, Decline, Fallback, FallbackKind, Route, Tier0CompareOutcome,
    Tier0CompareSide,
};
pub(crate) use hint::Hint;
mod ran;
mod render;
mod simulate;
mod stop;
mod totals;
pub(crate) mod transcript;
use crate::dispatch::{CheckEffects, Path};

use crate::progress::{self, Deepening, Human, Reporter};
use crate::request::settings::{GraphBudget, Note};
use crate::request::{Backend, Cpu, Mode, Request};
use crate::runner::storage::Storage;
pub(crate) use answer::Answer;
use answer::ResolveStop;
use diagnostics::Diagnostics;
pub(crate) use render::tlc;
use render::{Finished, Render, json::Json, text::Text, tlc::Tlc};
use serde_json::{Value, json};
use std::{
    process::ExitCode,
    sync::Arc,
    time::{Duration, Instant},
};
pub(crate) use stop::{
    OverflowEnd, OverflowPath, fork_overflow, invariant_overflow, overflow, usage,
};
use transcript::OrderedTranscript;
use warpspec_abi::{
    CapacityKind,
    finalization::CheckKind,
    wire::{CheckpointReport, LivenessStats, VisitedIndex},
};
<<<<<<< HEAD
use warpspec_gen::pipeline::{CompiledPackage, DeclineReason};
use warpspec_interp::{
    IntegerPolicy, LiveEffects, PostconditionHeld, ReadyRun, Stats, Stop, Verdict,
};
||||||| 3e86a7b80
use warpspec_gen::pipeline::CompiledPackage;
use warpspec_interp::{LiveEffects, PostconditionHeld, ReadyRun, Stop};
=======
use warpspec_gen::pipeline::CompiledPackage;
use warpspec_interp::{LiveEffects, PostconditionHeld, PrintLog, ReadyRun, Stop};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

/// What the compiled search that gave an answer used, which only a report of that answer shows
#[derive(Default)]
pub(crate) struct SearchEvidence {
    /// Whether the model held values as handles into its interned arena
    pub(crate) handles: bool,
    pub(crate) index: Option<VisitedIndex>,
    pub(crate) liveness: Option<LivenessStats>,
    pub(crate) checkpoint: Option<CheckpointReport>,
}

/// A search that saved a checkpoint and ended there, to be resumed
pub(crate) struct Paused {
    pub(crate) saved: CheckpointReport,
    /// What it had counted when it saved the checkpoint, the runs it resumed included
    pub(crate) totals: Stats,
}

/// What a check came to. Only an answer carries what its search found, and only
/// [`Output::settle`] publishes one
pub(crate) enum Completion {
<<<<<<< HEAD
    /// The search was saved here before it ended
    Paused(Box<Paused>),
||||||| 3e86a7b80
    /// The search was saved here before it ended
    Paused(CheckpointReport),
=======
    /// The search was saved here before it ended, and the check had printed these lines
    Paused {
        saved: CheckpointReport,
        prints: PrintLog,
    },
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    RunnerFault(String),
    Answer(Answer, Box<SearchEvidence>),
    Overflow(stop::Overflow),
    /// A compiled runner stopped on an encoding limit or encoding-class trap
    RunnerEncoding {
        message: String,
        cause: EncodingCause,
    },
    /// The compiler declined the spec and nothing else could answer
    Declined(Declined),
}

/// What a compiled runner says of the value that left its encoding
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum EncodingCause {
    /// Nothing that names one value
    Unnamed,
    Trap(warpspec_abi::TrapReason),
    Misfit(warpspec_lir::ir::Misfit),
}

/// Why no engine answered a spec the compiler declined
pub(crate) struct Declined {
    /// The compiler's reason
    pub(crate) why: String,
    /// Why the interpreter gave no answer either, none where the command line rules it out
    pub(crate) interpreter: Option<Unanswered>,
}

/// Why the interpreter gave no answer to a spec the compiler declined
pub(crate) enum Unanswered {
    /// The options need a compiled search, so it never ran
    Barred(String),
    /// It does not support what the check needs
    Refused(String),
}

/// Why a check that gives no answer stopped, for what tier 0 did in it
#[derive(Clone, Copy)]
enum Halt<'a> {
    /// Neither the compiler nor the interpreter supports the spec, for this reason
    Unsupported(&'a str),
    /// Anything else, such as a fault or a stop once compiled code ran
    Other(&'a str),
}

/// How tier 0's probe left the check to another engine, with why
pub(crate) enum Outrun {
    /// It passed a limit, or was still searching when the compiled model was ready
    Promoted(String),
    /// It cannot evaluate the spec, or met an error only the check's own run may report
    Declined(String),
}

/// How a check proceeded after automatic compilation hit an explicit `WARPSPEC_COMPILE_MAX_MS`
/// ceiling while tier 0 was running
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum CompileDeadline {
    /// Tier 0 settled or the live interpreter took over after hitting the ceiling
    Fallback,
    /// Tier 0 stopped out of reach, so CPU compilation retried without a deadline
    Retry,
}

/// How a check goes through the states
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SearchMode {
    Exhaustive,
    Dfid,
    Simulate,
}

impl SearchMode {
    /// A JSON report's `mode`
    fn name(self) -> &'static str {
        match self {
            Self::Exhaustive => "exhaustive",
            Self::Dfid => "dfid",
            Self::Simulate => "simulate",
        }
    }

    /// What a text report says the check was doing
    fn verb(self) -> &'static str {
        match self {
            Self::Exhaustive | Self::Dfid => "checking",
            Self::Simulate => "simulating",
        }
    }
}

struct Invocation {
    spec: String,
    cfg: String,
    mode: SearchMode,
    workers: u32,
    /// Whether `--frontier` sized the buffers of a GPU search
    frontier: bool,
    requested: String,
    started: Instant,
}

/// Which run took the check's search path, and when it started
struct Started {
    path: Path,
    at: Instant,
    by: Answerer,
}

/// What `tier0` says beside its outcome
enum Cause<'a> {
    /// The interpreter answered in place of the compiled pipeline, with a typed class
    TookOver(&'a Fallback),
    /// Why its probe or its own run gave no answer
    Unanswered(&'a str),
}

/// Who answered the check
enum Answerer {
    /// The check's own run
    Check,
    /// Tier 0's effect-free probe, which the check adopted
    Tier0Probe,
}

enum CompileStop {
    Cause(FallbackKind),
    Capacity(CapacityKind),
}

#[derive(Default)]
pub(crate) struct Output {
    pub(crate) tlc: Option<Arc<crate::tlc::tool::Printer>>,
    /// Shows the search's counts until the answer is ready
    progress: Option<Reporter>,
    pub(crate) decline: Option<crate::dispatch::eligibility::Decline>,
    /// The model the check compiled last
    model: Option<model::Model>,
    compile_stop: Option<CompileStop>,
    no_deadlock: bool,
    stage: Stage,
    path: Option<Started>,
    /// What came of a probe the check did not adopt, and the seconds it ran
    outrun: Option<(Outrun, f64)>,
    /// The active tier-0 race policy for this check
    race_policy: Option<crate::dispatch::tier0::RacePolicy>,
    /// Cross-engine comparison metadata recorded under `RacePolicy::CompareBoth`
    comparison: Option<CompareReport>,
    /// How the check handled hitting an explicit `WARPSPEC_COMPILE_MAX_MS` ceiling
    compile_deadline: Option<CompileDeadline>,
    /// The cache entry the compiled code came from, none when the check compiled nothing or
    /// cached nothing
    cache: Option<crate::cache::CodeUse>,
    /// Where the check may keep what it compiles
    keeping: crate::cache::health::Keeping,
    request: Option<Invocation>,
    usage_mode: Option<&'static str>,
    json: bool,
    pub(crate) dfid: Option<Dfid>,
    /// The levels a depth-first search started, once its live reports ended
    deepened: Vec<Deepening>,
    /// What the user can change where the check stops
    pub(crate) hint: Option<Hint>,
    /// The state dump the search writes beside its destination
    state_dump: Option<Staged>,
    /// Held from the first file the check writes for its own output until its report is done,
    /// so it covers the commit and the stop that may follow
    limit: Option<dump::LimitErrors>,
    /// Print each trace state after the first with only the variables that changed
    pub(crate) diff_trace: bool,
    quiet: bool,
    no_trace: bool,
    continued: Option<warpspec_abi::check_order::ContinueExitPolicy>,
    trace_limit: Option<u64>,
    progress_interval: Option<Duration>,
    /// What the check says about the settings it read
    settings: Vec<Note>,
    /// The budget the options give a temporal check's state graph, which only a compiled
    /// search keeps
    pub(crate) graph_budget: Option<GraphBudget>,
    integers: IntegerPolicy,
}

/// How far a check got, which says who a refusal comes from
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Stage {
    /// The command line, before the spec is read
    #[default]
    Options,
    /// Reading the spec and evaluating its constants, before any engine is chosen
    Startup,
    /// Checking it on an engine
    Search,
}

/// Whether a report shows a counterexample it holds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TraceDisplay {
    Shown,
    /// `--no-trace` hides every one
    Hidden,
    /// It has more states than `--trace-limit` allows
    Limited(u64),
}

impl TraceDisplay {
    /// Why the report leaves out a trace the command line asked to see when short enough
    fn omitted(self) -> Option<&'static str> {
        match self {
            Self::Shown | Self::Hidden => None,
            Self::Limited(_) => Some("trace exceeds --trace-limit"),
        }
    }
}

impl Output {
    /// How a counterexample of `states` states is shown
    fn trace_display(&self, states: u64) -> TraceDisplay {
        match self.trace_limit {
            _ if self.no_trace => TraceDisplay::Hidden,
            Some(limit) if states > limit => TraceDisplay::Limited(limit),
            Some(_) | None => TraceDisplay::Shown,
        }
    }

    /// Keeps the file size limit an error from here until the report is done
    pub(crate) fn report_size_limit(&mut self) {
        self.limit.get_or_insert_with(dump::LimitErrors::new);
    }

    /// Takes the dump the search is about to write
    pub(crate) fn stage(&mut self, dump: Staged) {
        self.report_size_limit();
        self.state_dump = Some(dump);
    }

    /// Starts the run that answers the check; a new path drops any cache entry an earlier
    /// path recorded, since that path's code answers nothing
    pub(crate) fn start(&mut self, path: Path) {
        path.search_starts();
        self.ran(path, Instant::now());
    }

    /// Records that `path`, which announced its own search, answered the check from `started`
    pub(crate) fn ran(&mut self, path: Path, started: Instant) {
        self.answered_by(path, started, Answerer::Check);
    }

    /// The check adopted tier 0's probe, which took `path` from `started`
    pub(crate) fn adopt_at(&mut self, path: Path, started: Instant) {
        path.search_starts();
        self.answered_by(path, started, Answerer::Tier0Probe);
    }

    /// The path of the run that last set out to answer the check
    pub(crate) fn answered_path(&self) -> Option<&Path> {
        self.path.as_ref().map(|started| &started.path)
    }

    /// Records that the check goes on to `stage`
    pub(crate) fn reached(&mut self, stage: Stage) {
        self.stage = stage;
    }

    /// Records a probe started at `started` that left the check to another engine
    pub(crate) fn outrun(&mut self, how: Outrun, started: Instant) {
        self.outrun = Some((how, started.elapsed().as_secs_f64()));
    }

    /// Records that automatic compilation hit its explicit time ceiling and took `outcome`
    pub(crate) fn compile_deadline(&mut self, outcome: CompileDeadline) {
        self.compile_deadline = Some(outcome);
    }

    /// Records the typed outcome of comparing tier 0 and the compiled engine
    pub(crate) fn record_comparison(&mut self, report: CompareReport) {
        self.comparison = Some(report);
    }

    /// What the tier-0 interpreter did in this check, none where it did not run. `stopped` says
    /// why a check that gives no answer stopped. Where the interpreter's own run stopped it, only
    /// a refusal or the probe before that run is named
    fn tier0(&self, stopped: Option<Halt<'_>>) -> Option<Value> {
        if let Some(compare) = &self.comparison {
            let outcome = if stopped.is_some() {
                "declined"
            } else {
                "promoted"
            };
            let mut tier0 = json!({
                "outcome": outcome,
                "policy": crate::dispatch::tier0::RacePolicy::CompareBoth.as_wire(),
                "seconds": compare.tier0.elapsed.as_secs_f64(),
                "compare": compare.describe(stopped.is_some()),
            });
            if let Some(Halt::Unsupported(why) | Halt::Other(why)) = stopped {
                tier0["reason"] = json!(why);
            }
            return Some(tier0);
        }
        let (outcome, cause, seconds) = match (&self.path, stopped) {
            (
                Some(Started {
                    path: Path::Interpreter,
                    at,
                    ..
                }),
                None,
            ) => ("checked", None, at.elapsed().as_secs_f64()),
            (
                Some(Started {
                    path: Path::Fallback(fallback),
                    at,
                    ..
                }),
                None,
            ) => (
                "fallback",
                Some(Cause::TookOver(fallback)),
                at.elapsed().as_secs_f64(),
            ),
            (
                Some(Started {
                    path: Path::Fallback(_),
                    at,
                    ..
                }),
                Some(Halt::Unsupported(stop)),
            ) => ("refused", Some(Cause::Unanswered(stop)), at.elapsed().as_secs_f64()),
            (
                Some(Started {
                    path: Path::Interpreter,
                    at,
                    by: Answerer::Tier0Probe,
                }),
                Some(Halt::Unsupported(stop) | Halt::Other(stop)),
            )
            // the check took the probe's answer, which then could not be published
            | (
                Some(Started {
                    path: Path::Fallback(_),
                    at,
                    by: Answerer::Tier0Probe,
                }),
                Some(Halt::Other(stop)),
            ) => ("declined", Some(Cause::Unanswered(stop)), at.elapsed().as_secs_f64()),
            // the interpreter's own run stopped the check, so the stop's reason is its own
            (
                Some(Started {
                    path: Path::Interpreter,
                    by: Answerer::Check,
                    ..
                }),
                Some(_),
            ) => return None,
            // a probe that ran before the engine that stopped the check
            (
                Some(Started {
                    path: Path::Fallback(_),
                    by: Answerer::Check,
                    ..
                }),
                Some(Halt::Other(_)),
            )
            | (
                Some(Started {
                    path: Path::Compiled | Path::Device(..) | Path::InitialStates(_),
                    ..
                })
                | None,
                _,
            ) => match self.outrun.as_ref()? {
                (Outrun::Promoted(why), s) => ("promoted", Some(Cause::Unanswered(why)), *s),
                (Outrun::Declined(why), s) => ("declined", Some(Cause::Unanswered(why)), *s),
            },
        };
        let mut tier0 = json!({"outcome":outcome,"seconds":seconds});
        match cause {
            Some(Cause::TookOver(fallback)) => fallback.describe(&mut tier0),
            Some(Cause::Unanswered(why)) => tier0["reason"] = json!(why),
            None => {}
        }
        if let Some(policy) = self.race_policy {
            tier0["policy"] = json!(policy.as_wire());
        }
        if let Some(deadline) = self.compile_deadline {
            tier0["compile_deadline"] = json!(deadline);
        }
        Some(tier0)
    }

    fn answered_by(&mut self, path: Path, at: Instant, by: Answerer) {
        if let Path::Fallback(fallback) = &path {
            self.record_fallback(fallback.kind);
        }
        self.path = Some(Started { path, at, by });
        self.cache = None;
    }

    /// Shows the counts of the searches that follow startup, on stderr for `check` unless
    /// `--json` or `--quiet`, and among TLC's messages for `tlc`
    pub(crate) fn report_progress(&mut self, ready: &ReadyRun<'_, LiveEffects>) {
        let (render, cadence) = match &self.tlc {
            Some(tlc) => {
                crate::tlc::tool::live(tlc, ready.startup_prints(), ready.startup_messages())
            }
            None if self.json || self.quiet => return,
            None => Human::for_stderr(),
        };
        let cadence = cadence.or_every(self.progress_interval);
        self.progress = Some(Reporter::start(render, cadence));
    }

    /// Starts live stderr progress reporting for a pre-startup warm check (no-op for `--json`,
    /// `--quiet`, or `warpspec tlc`)
    pub(crate) fn report_human_progress(&mut self) {
        if self.tlc.is_some() || self.json || self.quiet {
            return;
        }
        let (render, cadence) = Human::for_stderr();
        let cadence = cadence.or_every(self.progress_interval);
        self.progress = Some(Reporter::start(render, cadence));
    }

    /// Stops any live progress reporter before a warm check falls through to full startup
    pub(crate) fn cancel_progress(&mut self) {
        self.progress.take();
    }

    fn hint(&self) -> Option<String> {
        self.hint.as_ref().map(|hint| hint.to_string())
    }

    pub(crate) fn record_fallback(&mut self, kind: FallbackKind) {
        self.compile_stop = Some(CompileStop::Cause(kind));
    }

<<<<<<< HEAD
    /// Records why the compiler declined the spec, and what would let its model compile
    pub(crate) fn record_decline(&mut self, reason: &DeclineReason) {
        self.record_fallback(reason.into());
        self.hint = Hint::of_decline(reason);
    }

    /// The stop of a CPU search that filled `limit` of `storage`
    pub(crate) fn capacity_stop(
        &mut self,
        limit: warpspec_abi::CapacityKind,
        storage: &Storage,
||||||| 3e86a7b80
    pub(crate) fn capacity_stop(&mut self, limit: warpspec_abi::CapacityKind) -> Stop {
=======
    /// The stop of a search that ran out of `limit`, where `full` is the one of a full table
    pub(crate) fn capacity_stop(
        &mut self,
        limit: CapacityKind,
        full: impl FnOnce() -> Stop,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    ) -> Stop {
        self.compile_stop = Some(CompileStop::Capacity(limit));
<<<<<<< HEAD
        self.hint = Hint::of_capacity(limit, storage);
||||||| 3e86a7b80
=======
        match limit {
            // a full table's hint depends on whether it could grow, which the caller knows
            CapacityKind::TableFull => return full(),
            CapacityKind::CompactSetFull => self.hint = Some("Increase --compact"),
            CapacityKind::FrontierFull
            | CapacityKind::FrontierOverflow
            | CapacityKind::CandidateOverflow => {
                self.hint = Some("Increase --frontier or leave it out");
            }
        }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        Stop::Limit(format!("search capacity exhausted: {}", limit.as_wire()))
    }

    pub(crate) fn compile_summary(&self) -> Value {
        let mut compile = match self.compile_stop {
            Some(CompileStop::Cause(cause)) => cause.describe(),
            Some(CompileStop::Capacity(limit)) => {
                json!({"outcome":"limit","reason":limit.as_wire(),"stage":null})
            }
            None if self.model.is_some() => {
                json!({"outcome":"compiled","reason":null,"stage":null})
            }
            None => json!({"outcome":"not_attempted","reason":null,"stage":null}),
        };
        compile["state"] = json!(self.model.as_ref().map(|model| &model.state));
        compile
    }

    /// Records the model the compiler took `generate` to make for the search that follows
    pub(crate) fn generated(&mut self, package: &CompiledPackage, generate: Duration) {
        self.model = model::Model::of(package, self.no_deadlock, generate);
    }

    /// Records the model loaded from the warm JIT cache without invoking `pipeline::compile`
    pub(crate) fn generated_cached(&mut self, model: &crate::cache::CachedModel) {
        self.model = Some(model::Model::cached(model, self.no_deadlock));
    }

    /// Records that `build` went into the model's native code, which is no part of a search
    /// already started
    pub(crate) fn spent_building(&mut self, build: Duration) {
        if let Some(model) = &mut self.model {
            model.build += build;
        }
        if let Some(started) = &mut self.path {
            started.at += build;
        }
    }

    /// How long a search may run before the check shows its first counts, where it shows any
    pub(crate) fn first_report(&self) -> Option<Duration> {
        self.progress.as_ref().map(Reporter::first)
    }

    /// Names on stderr each setting the check ignores, which `--json` reports among its notes
    /// and `--quiet` leaves out
    pub(crate) fn show_settings(&self) {
        if self.notes_on_stderr() {
            for note in &self.settings {
                eprintln!("note: {note}");
            }
        }
    }

    fn notes_on_stderr(&self) -> bool {
        // `warpspec tlc` keeps stdout for TLC's messages and is quiet about its own
        !self.json && (!self.quiet || self.tlc.is_some())
    }

    /// The budget of a temporal check's state graph, where the interpreter searched without it
    fn unspilled(&self) -> Option<Note> {
        let started = self.path.as_ref()?;
        let interpreted = match started.path {
            Path::Interpreter | Path::Fallback(_) => true,
            Path::Compiled(_) | Path::Device(..) | Path::InitialStates(_) => false,
        };
        self.graph_budget
            .filter(|_| interpreted)
            .map(Note::GraphInMemory)
    }

    /// Ends the live reports, so nothing they show comes after the answer begins
    fn end_progress(&mut self) {
        let declined = (!self.json && !self.quiet && self.tlc.is_none())
            .then(|| self.decline.as_ref().filter(|d| d.went_to_cpu()))
            .flatten()
            .map(|d| d.note());
        let unspilled = self.unspilled().filter(|_| self.notes_on_stderr());
        let reporter = self.progress.take();
        for note in declined
            .into_iter()
            .chain(unspilled.map(|note| format!("note: {note}")))
        {
            match &reporter {
                Some(reporter) if self.tlc.is_none() => reporter.note(note),
                Some(_) | None => eprintln!("{note}"),
            }
        }
        drop(reporter);
        self.warn_of_cache();
        self.deepened = progress::take_deepened();
    }

    /// Records where the check may keep what it compiles
    pub(crate) fn keep_in(&mut self, keeping: crate::cache::health::Keeping) {
        self.keeping = keeping;
    }

    /// Warns on stderr, once, that the check could not use the cache it was given. Only code
    /// that came from the cache shows that it could. The answer does not depend on the cache,
    /// so nothing else changes, not even where stderr takes no more text. `tlc` has no option
    /// for fewer notes, and its messages go to stdout
    fn warn_of_cache(&mut self) {
        let keeping = std::mem::take(&mut self.keeping);
        let silent = self.json || (self.quiet && self.tlc.is_none());
        if silent || self.cache.as_ref().is_some_and(|code| code.hit) {
            return;
        }
        if let Some(why) = keeping.problem() {
            let _ = std::io::Write::write_fmt(
                &mut std::io::stderr(),
                format_args!("warning: the cache cannot be used: {why}\n"),
            );
        }
    }

    /// Records the cache entry the compiled code came from, once its runner has exited
    pub(crate) fn cached(&mut self, code: Option<crate::cache::CodeUse>) {
        self.cache = code;
    }
    /// Stops a check whose warpspec could not be pinned against an upgrade
    pub(crate) fn replaced(self, e: &crate::install::PinError) -> ExitCode {
        self.misused(&e.message(), e.hint())
    }
    /// Stops a check that cannot begin as it was asked for, with a way around it
    pub(crate) fn misused(self, message: &str, hint: Option<&str>) -> ExitCode {
        stop::unstarted(&self, message, hint)
    }
    /// What startup found, for a run whose backend never got to answer the check it settled
    pub(crate) fn settled_message(&self, startup: &warpspec_interp::StartupReport) -> String {
        answer::settled_message(&startup.verdict, self.check_mode())
    }
    pub(crate) fn new(r: &Request) -> Self {
        let (json, quiet) = match r.effects.output {
            crate::request::Output::Json => (true, false),
            crate::request::Output::Text { quiet } => (false, quiet),
        };
        let mode = match r.mode {
            Mode::Bfs | Mode::Continue => SearchMode::Exhaustive,
            Mode::Dfid(_) => SearchMode::Dfid,
            Mode::Walk(_) => SearchMode::Simulate,
        };
        let cpu_name = |cpu| match cpu {
            Cpu::Auto => "auto",
            Cpu::Interp => "interp",
            Cpu::Jit => crate::engine::NAME,
        };
        let requested = match r.backend {
            Backend::Automatic { cpu, .. } => format!("auto (CPU: {})", cpu_name(cpu)),
            Backend::Cpu(cpu) => format!("CPU ({})", cpu_name(cpu)),
            Backend::Gpu { .. } => "GPU".into(),
        };
        Self {
            decline: None,
            tlc: None,
            progress: None,
            model: None,
            compile_stop: None,
            no_deadlock: r.options.no_deadlock,
            stage: Stage::Options,
            path: None,
            outrun: None,
            race_policy: Some(r.race_policy),
            comparison: None,
            compile_deadline: None,
            cache: None,
            keeping: crate::cache::health::Keeping::Nothing,
            request: Some(Invocation {
                spec: r.spec.display().to_string(),
                cfg: r.cfg.display().to_string(),
                mode,
                workers: r.options.workers.max(1),
                frontier: r.features.frontier.is_some(),
                requested,
                started: Instant::now(),
            }),
            usage_mode: None,
            json,
            dfid: None,
            deepened: Vec::new(),
            hint: None,
            state_dump: None,
            limit: None,
            diff_trace: false,
            quiet,
            no_trace: r.effects.no_trace,
            continued: matches!(r.mode, Mode::Continue).then_some(r.options.continue_policy),
            trace_limit: r.features.trace_limit,
            progress_interval: r.settings.progress_interval,
            settings: r.settings.notes.clone(),
            graph_budget: None,
            integers: r.options.integers,
        }
    }

    /// Stops before startup has an effect owner
    pub(crate) fn stop(self, why: Stop) -> ExitCode {
        stop::show(&self, &why, &[])
    }

    /// Only a resolved answer with a complete transcript can commit the check's writes
    pub(crate) fn show(
        mut self,
        run: Result<Completion, Stop>,
        startup: Vec<Vec<String>>,
        effects: &CheckEffects,
    ) -> ExitCode {
        self.end_progress();
        self.report_size_limit();
        let state_dump = self.state_dump.take();
        match run {
<<<<<<< HEAD
            Ok(Completion::Paused(paused)) => self.renderer().paused(&paused, &startup),
||||||| 3e86a7b80
            Ok(Completion::Paused(saved)) => {
                if self.json {
                    println!("{}", draft::paused(&self, &saved, 3, &startup));
                } else {
                    println!("Search paused. Checkpoint saved in {}", saved.dir.as_str());
                }
                ExitCode::from(3)
            }
=======
            Ok(Completion::Paused { saved, prints }) => {
                let code = self.renderer().paused(&saved, &prints.into_values());
                self.saved(&saved);
                code
            }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            Ok(Completion::RunnerFault(message)) => stop::fault(&self, message, &startup),
            Ok(Completion::Answer(answer, evidence)) => {
                self.settle(answer, &evidence, &startup, effects, state_dump)
            }
            Ok(Completion::Overflow(overflow)) => overflow.publish(&self, &startup),
            Ok(Completion::RunnerEncoding { message, cause }) => {
                stop::runner_encoding(&self, &startup, &message, &cause)
            }
            Ok(Completion::Declined(declined)) => stop::declined(&self, declined, &startup),
            Err(stop) => stop::show(&self, &stop, &startup),
        }
    }

    /// Publishes `answer` once nothing after the search can still stop the check: its transcript
    /// is whole and its files are written
    fn settle(
        &self,
        mut answer: Answer,
        evidence: &SearchEvidence,
        startup: &[Vec<String>],
        effects: &CheckEffects,
        state_dump: Option<Staged>,
    ) -> ExitCode {
        let held = match answer.prepare(self.json && !self.no_trace) {
            Ok(held) => held,
            Err(stop) => return stop::show(self, &stop, startup),
        };
        // TLC reports a counterexample file it cannot write as a failed POSTCONDITION, which
        // only its own message stream shows
        if self.tlc.is_none()
            && let Some(file) = answer
                .checks()
                .iter()
                .find(|p| p.kind == CheckKind::TraceDump)
        {
            let why = match &file.held {
                PostconditionHeld::Failed { message } => message.to_string(),
                PostconditionHeld::True
                | PostconditionHeld::False
                | PostconditionHeld::Refused(_) => "its TLA+ module could not be written".into(),
            };
            let why = why.lines().last().unwrap_or_default();
            let why = format!("cannot write the counterexample: {why}");
            return stop::fault(self, why, startup);
        }
        let resolved = match answer.resolve(self) {
            Ok(resolved) => resolved,
            Err(ResolveStop::Verdict(why)) => {
                return stop::show(self, &Stop::Unsupported(why), startup);
            }
            Err(ResolveStop::Checks { why, hint }) => {
                return stop::checks(self, why, hint, answer.final_checks(), startup);
            }
        };
        let transcript = match OrderedTranscript::of(&resolved) {
            Ok(transcript) => transcript,
            Err(error) => return stop::fault(self, error, startup),
        };
        let commit = || match held {
            Some((writes, files)) => effects.commit(writes, files).map_err(|e| {
                std::io::Error::other(format!("cannot commit the check's writes: {e}"))
            }),
            None => Ok(()),
        };
        let finish = || match &self.tlc {
            Some(tlc) => tlc.commit_user(&transcript, commit),
            None => commit(),
        };
        let dump = match answer.commit_dump(state_dump, finish) {
            Ok(dump) => dump,
            Err(error) => return stop::fault(self, error, startup),
        };
        let code = self.renderer().answer(&Finished {
            transcript: &transcript,
            display: self.trace_display(answer.trace_states()),
            diagnostics: Diagnostics {
                coverage: answer.coverage(),
                dump,
                traces: answer.trace_dumps(),
            },
            resolved: &resolved,
            evidence,
        });
        if let Some(saved) = &evidence.checkpoint {
            self.saved(saved);
        }
        code
    }

    /// Tells the checkpoint `saved` of a search whose lines are on standard output that they are,
    /// so the run that recovers it prints only what follows, and the reader where none can
    fn saved(&self, saved: &CheckpointReport) {
        if let Err(e) = warpspec_host::lines_shown(saved) {
            eprintln!(
                "warpspec: recovering {} will print its lines again: {e}",
                saved.dir.as_str()
            );
        }
        if !self.json
            && let Some(why) = cannot_resume(saved)
        {
            eprintln!("{why}");
        }
    }

    /// The one renderer of this check's report
    fn renderer(&self) -> Box<dyn Render + '_> {
        match &self.tlc {
            Some(tlc) => Box::new(Tlc(tlc)),
            None if self.json => Box::new(Json(self)),
            None => Box::new(Text(self)),
        }
    }
}

/// Why no later check can resume from `saved`, where it cannot
fn cannot_resume(saved: &CheckpointReport) -> Option<String> {
    (!saved.resumable).then(|| {
        format!(
            "No check can resume from the checkpoint in {}: it does not hold the registers the model sets with TLCSet",
            saved.dir.as_str()
        )
    })
}

impl Completion {
    /// The answer of a search that left no evidence but `result`, as the interpreter's does
    pub(crate) fn finished(result: warpspec_interp::FinalReport) -> Self {
        Self::searched(result, SearchEvidence::default())
    }
    /// The answer of a compiled search, with what it used
    pub(crate) fn searched(result: warpspec_interp::FinalReport, evidence: SearchEvidence) -> Self {
        Self::Answer(Answer::Finished(Box::new(result)), Box::new(evidence))
    }
    pub(crate) fn settled(report: warpspec_interp::StartupReport) -> Self {
        Self::Answer(Answer::Settled(Box::new(report)), Box::default())
    }
    /// Whether this is the answer that the model passes
    pub(crate) fn passed(&self) -> bool {
        match self {
            Self::Answer(answer, _) => *answer.verdict() == Verdict::Passed,
            Self::Paused(_)
            | Self::RunnerFault(_)
            | Self::NoCargo
            | Self::Overflow(_)
            | Self::RunnerEncoding { .. }
            | Self::Declined(_) => false,
        }
    }
    /// The stop of a check whose only engine is the compiler, which declined it for `why`
    pub(crate) fn declined(why: String) -> Self {
        Self::Declined(Declined {
            why,
            interpreter: None,
        })
    }
}

#[cfg(test)]
pub(crate) mod test_support {
    use super::{Halt, Output};
    use serde_json::Value;

    pub(crate) fn tier0_json(output: &Output, stopped: bool) -> Option<Value> {
        output.tier0(stopped.then_some(Halt::Other("stopped")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The report `test` publishes on stdout in a process of its own, where `var` is `value`
    fn child_report(test: &str, var: &str, value: &str) -> Value {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &format!("report::tests::{test}"), "--nocapture"])
            .env(var, value)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        let text = String::from_utf8(out.stdout).unwrap();
        let start = text.find('{').expect("a stopped report");
        serde_json::Deserializer::from_str(&text[start..])
            .into_iter::<Value>()
            .next()
            .unwrap()
            .unwrap()
    }

    #[test]
    fn a_fault_keeps_only_its_startup_output() {
        // use the real stdout publisher with a copy of the caller's startup buffer
        const CHILD: &str = "WARPSPEC_TEST_FAULT_REPORT";
        if std::env::var_os(CHILD).is_some() {
            let startup = vec![vec!["17".into()]];
            let fault = Stop::Startup {
                stop: Box::new(Stop::Fault("damaged evidence".into())),
                prints: startup.clone(),
                warned: Vec::new(),
            };
            let output = Output {
                json: true,
                ..Default::default()
            };
            let effects = CheckEffects::new().unwrap();
            assert_eq!(
                output.show(Err(fault), startup, &effects),
                ExitCode::FAILURE
            );
            return;
        }
        let report = child_report("a_fault_keeps_only_its_startup_output", CHILD, "1");
        assert_eq!(report["result"], "stopped");
        assert_eq!(report["exit_code"], 1);
        assert_eq!(report["error"]["kind"], "runner");
        assert_eq!(report["error"]["reason"], "fault");
        assert_eq!(report["error"]["message"], "damaged evidence");
        assert_eq!(report["prints"], json!(["17"]));
        for key in [
            "stats",
            "violation",
            "trace",
            "lasso_trace",
            "simulation",
            "postcondition",
        ] {
            assert!(report[key].is_null(), "{report}");
        }
    }

    /// `tier0` says `refused` only where the compiler and then the interpreter lack what the spec
    /// needs. A stop after compiled code ran, a limit and a fault are the engine's own
    #[test]
    fn only_a_spec_neither_engine_supports_is_refused_by_tier_0() {
        const CHILD: &str = "WARPSPEC_TEST_FALLBACK_STOP";
        type Run = fn() -> Result<Completion, Stop>;
        fn unsupported() -> Stop {
            Stop::Unsupported("no interpreter".into())
        }
        fn declined(stop: Stop) -> Result<Completion, Stop> {
            crate::dispatch::policy::neither("no compiler".into(), stop)
        }
        let both = "no interpreter. Compilation stopped because no compiler";
        let cases: [(&str, Run, Value, &str, Value); 7] = [
            (
                "declined",
                || declined(unsupported()),
                json!(["generation", "unsupported"]),
                both,
                json!(["refused", both]),
            ),
            (
                "ran",
                || Err(unsupported()),
                json!(["runner", "unsupported"]),
                "no interpreter",
                json!([null, null]),
            ),
            (
                "fault",
                || declined(Stop::Fault("damaged".into())),
                json!(["runner", "fault"]),
                "damaged",
                json!([null, null]),
            ),
            (
                "limit",
                || declined(Stop::Limit("out of time".into())),
                json!(["capacity", null]),
                "out of time",
                json!([null, null]),
            ),
            (
                "memory",
                || declined(Stop::Memory("out of memory".into())),
                json!(["capacity", null]),
                "out of memory",
                json!([null, null]),
            ),
            (
                "probed",
                || declined(Stop::Memory("out of memory".into())),
                json!(["capacity", null]),
                "out of memory",
                json!(["promoted", "the probe passed its limit"]),
            ),
            (
                "adopted",
                || Err(Stop::Fault("damaged".into())),
                json!(["runner", "fault"]),
                "damaged",
                json!(["declined", "damaged"]),
            ),
        ];
        if let Some(name) = std::env::var_os(CHILD) {
            let (_, run, ..) = cases.iter().find(|c| *c.0 == *name).unwrap();
            let mut output = Output {
                json: true,
                ..Default::default()
            };
            output.reached(Stage::Search);
            if name == "probed" {
                let why = "the probe passed its limit".into();
                output.outrun(Outrun::Promoted(why), Instant::now());
            }
            let path = Path::Fallback(Fallback::new(
                FallbackKind::Declined(Decline::Runner),
                "no compiler".into(),
            ));
            if name == "adopted" {
                // stands until the check adopts the probe's answer, and must not outlive that
                let why = "the check could not adopt the probe's answer".into();
                output.outrun(Outrun::Declined(why), Instant::now());
                output.adopt_at(path, Instant::now());
            } else {
                output.start(path);
            }
            let effects = CheckEffects::new().unwrap();
            assert_eq!(output.show(run(), Vec::new(), &effects), ExitCode::FAILURE);
            return;
        }
        for (name, _, kind, message, tier0) in cases {
            let report = child_report(
                "only_a_spec_neither_engine_supports_is_refused_by_tier_0",
                CHILD,
                name,
            );
            let error = &report["error"];
            assert_eq!(report["result"], "stopped", "{name}: {report}");
            assert_eq!(json!([error["kind"], error["reason"]]), kind, "{name}");
            assert_eq!(error["message"], message, "{name}");
            let found = &report["tier0"];
            assert_eq!(json!([found["outcome"], found["reason"]]), tier0, "{name}");
        }
    }

    #[test]
    fn verdict_stop_omits_postcondition_and_check_prints() {
        use std::collections::BTreeMap;
        use warpspec_abi::check_order::ReplayCheck;
        use warpspec_interp::{
            CheckError, CheckMessages, Draws, FinalReport, Finalized, InvariantErrorAt,
            PendingWrites, PostconditionOutcome, Postconditions, PrintEntry, PrintLog, PrintPhase,
            Replay, Report, Stats, Transcript, Verdict, WitnessOutcome,
        };
        use warpspec_value::TlcError;

        const CHILD: &str = "WARPSPEC_TEST_RESOLVE_STOP";
        if let Ok(mode) = std::env::var(CHILD) {
            let startup = vec![vec!["\"startup\"".into()]];
            let prints: PrintLog = [
                PrintEntry {
                    phase: PrintPhase::Constants,
                    values: vec!["\"startup\"".into()],
                },
                PrintEntry {
                    phase: PrintPhase::Search,
                    values: vec!["\"search\"".into()],
                },
                PrintEntry {
                    phase: PrintPhase::Checks,
                    values: vec!["\"post ran\"".into()],
                },
            ]
            .into_iter()
            .collect();
            let (verdict, held) = if mode == "verdict" {
                (
                    Verdict::InvariantError {
                        at: InvariantErrorAt::Successor(Replay::Raised {
                            check: ReplayCheck::Invariant,
                            kind: None,
                        }),
                        invariant: "Inv".into(),
                        message: CheckError::Raised(TlcError::Eval("unknown exit".into())),
                    },
                    PostconditionHeld::True,
                )
            } else {
                (
                    Verdict::Passed,
                    PostconditionHeld::Refused("cannot evaluate postcondition".into()),
                )
            };
            let report = FinalReport {
                report: Report {
                    messages: CheckMessages::default(),
                    pending_writes: PendingWrites::default(),
                    verdict,
                    stats: Stats::default(),
                    trace: None,
                    prints,
                    notes: Vec::new(),
                    changed_world: false,
                    under_symmetry: None,
                    draws: Draws::default(),
                    init_diagnostic: None,
                    replay_inputs: Err("not needed".into()),
                    coverage: None,
                    dump: None,
                    possible: None,
                    regs: BTreeMap::new(),
                    finalized: None,
                },
                finalized: Finalized {
                    alias: None,
                    witness: WitnessOutcome::NotScheduled,
                    postconditions: Postconditions::Ran {
                        outcomes: vec![PostconditionOutcome {
                            kind: CheckKind::Postcondition,
                            name: "Post".into(),
                            at: "line 1".into(),
                            held,
                        }],
                    },
                    transcript: Transcript::default(),
                    trace_dumps: Vec::new(),
                },
                simulation: None,
            };
            let output = Output {
                json: true,
                ..Default::default()
            };
            let effects = CheckEffects::new().unwrap();
            assert_eq!(
                output.show(Ok(Completion::finished(report)), startup, &effects),
                ExitCode::FAILURE
            );
            return;
        }

        let verdict_stop = child_report(
            "verdict_stop_omits_postcondition_and_check_prints",
            CHILD,
            "verdict",
        );
        assert_eq!(verdict_stop["result"], "stopped", "{verdict_stop}");
        assert_eq!(verdict_stop["exit_code"], 1, "{verdict_stop}");
        assert_eq!(
            verdict_stop["prints"],
            json!(["\"startup\""]),
            "{verdict_stop}"
        );
        assert!(verdict_stop["postcondition"].is_null(), "{verdict_stop}");
        for key in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
            assert!(verdict_stop[key].is_null(), "{verdict_stop}");
        }

        let checks_stop = child_report(
            "verdict_stop_omits_postcondition_and_check_prints",
            CHILD,
            "checks",
        );
        assert_eq!(checks_stop["result"], "stopped", "{checks_stop}");
        assert_eq!(checks_stop["exit_code"], 1, "{checks_stop}");
        assert_eq!(
            checks_stop["prints"],
            json!(["\"startup\""]),
            "{checks_stop}"
        );
        assert_eq!(
            checks_stop["postcondition"]["checked"][0]["name"], "Post",
            "{checks_stop}"
        );
        assert_eq!(
            checks_stop["postcondition"]["checked"][0]["outcome"], "refused",
            "{checks_stop}"
        );
        assert_eq!(
            checks_stop["postcondition"]["printed"],
            json!(["\"post ran\""]),
            "{checks_stop}"
        );
    }
}
