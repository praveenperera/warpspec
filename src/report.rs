//! A check's report, printed as a TLC-style summary or as one JSON object

use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use crate::alias::AliasReport;
use crate::eligibility::Ineligible;
use crate::outcome::{
    CheckStage, Diagnostics, EvalError, Failure, Found, InitReported, IntError, OverflowAt,
    OverflowSite, Raised, SimRun, Stats, Verdict,
};
use crate::postcondition::PostconditionReport;
use crate::runner::Simulate;
use crate::symmetry_liveness::SymmetryRun;

/// The version of the `--json` report's contract, `docs/schema/check-v<N>.json`; it changes
/// only when a field is removed, renamed or retyped
pub const SCHEMA_VERSION: u32 = 1;

/// The cache entry a check used
#[derive(Debug)]
pub struct CacheInfo {
    pub key: String,
    /// The spec, cfg, modules and generator matched a recorded generation, so the generator
    /// did not run
    pub inputs_hit: bool,
    /// The runner was already compiled
    pub hit: bool,
    /// `None` under `--no-cache`, whose scratch entry is gone after the run
    pub dir: Option<PathBuf>,
}

/// Whether a check searches every reachable state, only the behaviors up to a depth (`--dfid`),
/// or walks random behaviors (`--simulate`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Exhaustive,
    Dfid,
    Simulate,
}

impl Mode {
    /// The mode of a check with these options: `--simulate`, else `--dfid`, else a full search
    pub fn of(simulate: bool, dfid: bool) -> Self {
        match (simulate, dfid) {
            (true, _) => Self::Simulate,
            (false, true) => Self::Dfid,
            (false, false) => Self::Exhaustive,
        }
    }

    /// Whether TLC checks its postconditions once a run in this mode ends: the cfg's
    /// POSTCONDITIONs and `_POSSIBLE` predicates, `-postCondition` and `-dumpTrace`. Its
    /// depth-first search (`DFIDModelChecker`) never calls `checkPostCondition`, so a false
    /// one, or one naming an operator its module lacks, still completes there
    pub fn checks_postconditions(self) -> bool {
        match self {
            Self::Exhaustive | Self::Simulate => true,
            Self::Dfid => false,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Exhaustive => "exhaustive",
            Self::Dfid => "dfid",
            Self::Simulate => "simulate",
        }
    }
}

/// A `--simulate` check: what it asked for, and what the runner measured once it ran
#[derive(Debug)]
pub struct Simulation {
    pub plan: Simulate,
    pub run: Option<SimRun>,
}

impl Simulation {
    fn to_json(&self) -> Value {
        let mut v = json!({
            "seed": self.plan.seed,
            "traces": self.plan.traces,
            "depth": self.plan.depth,
        });
        if let (Some(o), Ok(Value::Object(run))) =
            (v.as_object_mut(), serde_json::to_value(&self.run))
        {
            o.extend(run);
        }
        v
    }
}

/// Wall-clock seconds of each phase
#[derive(Debug, Default)]
pub struct Timings {
    pub generate_s: f64,
    pub build_s: f64,
    /// The runner process, including table allocation
    pub run_s: f64,
    /// The breadth-first search alone, as the runner measured it
    pub search_s: f64,
    pub total_s: f64,
}

/// A counterexample state whose VIEW fails to evaluate under `-view`, where TLC stops
/// printing the trace with that error
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewError {
    /// The state's place in the trace, from 0, after at least one state that prints
    pub state: std::num::NonZeroUsize,
    /// TLC's error
    pub message: String,
}

/// The error TLC raises (or may raise) as it prints a counterexample, rebuilding its last step
/// from the state before it action by action: TLC keeps its verdict, prints the states before
/// that step, then stops with the error, before its postconditions and `-dumpTrace` files
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rebuild {
    pub kind: crate::outcome::TraceRebuild,
    /// The Java exception class TLC names for this rebuild error
    pub exception: &'static str,
    /// TLC's error, or how warpspec describes it where it does not know TLC's text
    pub message: String,
}

impl Rebuild {
    /// The failure the runner names, described in warpspec's words until TLC's are known
    pub fn of(kind: crate::outcome::TraceRebuild) -> Self {
        let (exception, message) = match kind {
            crate::outcome::TraceRebuild::NullSuccessor
            | crate::outcome::TraceRebuild::RecoveredNull => (
                "java.lang.NullPointerException",
                r#"Cannot read field "state" because "current" is null"#,
            ),
            crate::outcome::TraceRebuild::Raised(crate::outcome::Raised::Assert) => (
                "tlc2.tool.EvalException",
                "The first argument of Assert evaluated to FALSE rebuilding the trace's last step.",
            ),
            crate::outcome::TraceRebuild::Raised(
                crate::outcome::Raised::Error
                | crate::outcome::Raised::Module
                | crate::outcome::Raised::Undefined
                | crate::outcome::Raised::Unknown,
            ) => (
                "tlc2.tool.EvalException",
                "Evaluating the action of the trace's last step failed rebuilding that step.",
            ),
            crate::outcome::TraceRebuild::TooManyNextStates => (
                "java.lang.RuntimeException",
                "Too many possible next states for the last state in the trace.",
            ),
            crate::outcome::TraceRebuild::Unknown => (
                "tlc2.tool.EvalException",
                "Whether TLC fails rebuilding the trace's last step is not known.",
            ),
        };
        Self {
            kind,
            exception,
            message: message.to_string(),
        }
    }
}

/// What the interpreter's finalizers printed, read off their transcript in TLC's order: the
/// lines before the error header, before each state the printer showed, before the printer's
/// error, after the trace before the checks, and those the checks printed
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct FinalOutput {
    /// The lines printed before TLC's error header: an initial state's or a lasso's ALIAS
    pub(crate) before_header: Vec<String>,
    /// The lines printed between TLC's error header and "The behavior up to this point is:"
    /// (prefix recovery prints)
    pub(crate) before_behavior: Vec<String>,
    /// The lines printed before each state of the trace, the state's ALIAS's last
    pub(crate) rows: Vec<Vec<String>>,
    /// The lines printed after the last state shown, before the printer's error
    pub(crate) interrupted: Vec<String>,
    /// The lines the worker's walk of the counterexample printed, after the trace
    pub(crate) walk: Vec<String>,
    /// The lines the `_POSSIBLE` checks and POSTCONDITIONs printed
    pub(crate) checks: Vec<String>,
}

impl FinalOutput {
    /// The transcript's prints, each as the lines TLC writes for it, placed by the events
    /// around them
    pub(crate) fn of(transcript: &warpspec_interp::Transcript) -> Self {
        use warpspec_abi::finalization::OutputEvent;
        let mut out = FinalOutput::default();
        let mut pending = Vec::new();
        let mut checking = false;
        for event in transcript.events() {
            match event {
                OutputEvent::Print(values) => {
                    let lines = crate::interp::print_lines(std::slice::from_ref(values));
                    match checking {
                        true => out.checks.extend(lines),
                        false => pending.extend(lines),
                    }
                }
                OutputEvent::Header => out.before_header = std::mem::take(&mut pending),
                OutputEvent::Behavior => out.before_behavior = std::mem::take(&mut pending),
                OutputEvent::Row => out.rows.push(std::mem::take(&mut pending)),
                OutputEvent::Interrupted => {
                    out.interrupted = std::mem::take(&mut pending);
                }
                OutputEvent::Checking => checking = true,
                OutputEvent::Checked => {}
            }
        }
        out.walk = pending;
        out
    }

    /// The lines printed before any check, in order
    pub(crate) fn before_checks(&self) -> impl Iterator<Item = &String> {
        self.before_header
            .iter()
            .chain(&self.before_behavior)
            .chain(self.rows.iter().flatten())
            .chain(&self.interrupted)
            .chain(&self.walk)
    }
}

/// Everything known about a check before its verdict
#[derive(Debug)]
pub struct Draft {
    pub(crate) pending_writes: warpspec_interp::PendingWrites,
    pub(crate) finalizer_writes: warpspec_gen::FinalizerWrites,
    /// What TLC prints replaying the failing step for its call stack, which it prints at that
    /// diagnostic rather than with the search's prints
    pub(crate) diagnostic_prints: Vec<String>,
    /// What the interpreter's finalizers printed, placed among the trace's states and checks
    /// as TLC prints it
    pub(crate) finalized_output: FinalOutput,
    /// The spec as given, until it resolves; `None` when the arguments did not parse
    pub spec_arg: Option<PathBuf>,
    pub spec: Option<PathBuf>,
    pub cfg: Option<PathBuf>,
    pub backend: Option<&'static str>,
    /// What compiled the model a CPU check ran
    pub cpu_backend: Option<crate::cpu_backend::CpuBackend>,
    pub threads: Option<usize>,
    pub device: Option<String>,
    pub mode: Mode,
    /// Set for a `--simulate` check once its options parsed, from before it runs
    pub simulation: Option<Simulation>,
    pub notes: Vec<String>,
    /// Stale PlusCal translation warnings detected in loaded `.tla` files
    pub pcal_warnings: Vec<String>,
    /// What Print and PrintT printed, in the order TLC prints it, one line each: the ASSUMEs'
    /// and constant definitions' lines, then the search's
    pub prints: Vec<String>,
    /// How many of `prints`, from the first, startup printed before any search
    /// ([`Draft::set_startup_prints`])
    pub startup_prints: usize,
    /// Why the check did not run on its GPU backend, when it could not
    pub gpu_ineligible: Option<Ineligible>,
    pub model_summary: Option<String>,
    pub cache: Option<CacheInfo>,
    pub timings: Timings,
    pub runner_log: Vec<String>,
    pub runner: Option<Value>,
    /// Counterexample trace steps as JSON, when a violation or deadlock was traced
    pub trace: Option<Value>,
    /// A private recovery path, removed from runner output before reporting
    pub verification_trace: Option<Value>,
    /// A liveness counterexample's decoded stem, cycle and closing step, when one was traced
    pub lasso_trace: Option<Value>,
    /// TLC-formatted counterexample trace text for human output
    pub trace_text: Option<String>,
    /// The last state of `trace_text` prints with no newline after it, as TLC's `-view`
    /// prints a VIEW value that is no tuple of the variables, so TLC prints the next line, or
    /// closes the message, right after it
    pub trace_bare_end: bool,
    /// Where `-view` stops printing `trace_text`: the first state whose VIEW fails to
    /// evaluate, as TLC stops printing there with that error
    pub view_error: Option<ViewError>,
    /// The error TLC raises printing the counterexample, after the states before its last
    pub rebuild: Option<Rebuild>,
    /// The error computing a successor the check stopped on came before Next generated any
    /// successor of the state, with deadlock checking, so TLC checked that state for a
    /// deadlock too, which without `-continue` prints nothing more but runs the
    /// POSTCONDITIONs over the trace to it
    pub then_deadlocked: bool,
    /// The check ran with `--continue`, so the JSON report lists every failure
    pub continue_search: bool,
    /// What a `--dfid` search counted before a failure stopped it, which TLC reports
    pub stopped_dfid: Option<Stats>,
    /// TLC's totals where a failure stopped a breadth-first search: tier 0's at the failure,
    /// a compiled search's, or why warpspec cannot give them
    pub stopped_bfs: Option<crate::outcome::StopTotals>,
    /// TLC's initial-state error detail from replay
    pub init_diagnostic: Option<warpspec_interp::InitDiagnostic>,
    /// What `--coverage` and `--dump-dot` reported
    pub diagnostics: Diagnostics,
    /// The cfg's ALIAS, which the traces are printed through
    pub alias: Option<AliasReport>,
    /// What the tier-0 interpreter did, when the check ran it
    pub tier0: Option<crate::interp::Tier0>,
    /// The counterexample files `--dump-trace-json` and `--dump-trace-tla` wrote
    pub trace_dumps: Vec<crate::trace_dump::Written>,
    /// What the cfg's POSTCONDITIONs came to, when TLC evaluates them after this check
    pub postcondition: Option<PostconditionReport>,
    /// Whether the interpreter ran the cfg's ALIAS and POSTCONDITIONs itself, on the check's
    /// own machine, so nothing after the check runs them again
    pub interpreted_finalizers: bool,
    /// Where a `_POSSIBLE` predicate replayed after the search stopped TLC before the check's
    /// own answer, which decides what TLC wrote to `-dump`
    pub possible_stop: Option<crate::postcondition::PossibleStop>,
    /// `_POSSIBLE`'s register on TLC's workers when tier 0 evaluated the predicates during its
    /// search; None for compiled runs (which replay a witness log) or when no `_POSSIBLE` is set
    pub possible_registers: Option<warpspec_interp::PossibleRegisters>,
    /// How the liveness pass decides the temporal PROPERTIES of a cfg with a SYMMETRY, for a
    /// check that has both
    pub symmetry_liveness: Option<SymmetryRun>,
    /// The overflow sites of the model the check ran, from its generation
    pub overflow_sites: Vec<crate::widen::Site>,
    /// A successor overflowed in the level where the reported invariant failed
    pub level_overflow: bool,
    /// The model's SPECIFICATION has no `[][Next]_v`, from its generation
    pub no_next_action: bool,
    /// What adaptive re-layout did, and the layout flags the last run had; set once the
    /// check is done
    pub auto_widen: Option<(crate::widen::Log, crate::widen::Room)>,
}

/// A finished check
#[derive(Debug)]
pub struct Report {
    pub draft: Draft,
    pub verdict: Verdict,
}

impl Draft {
    pub fn new(spec: Option<&Path>) -> Self {
        Self {
            spec_arg: spec.map(Path::to_path_buf),
            spec: None,
            cfg: None,
            backend: None,
            cpu_backend: None,
            threads: None,
            device: None,
            mode: Mode::Exhaustive,
            simulation: None,
            notes: Vec::new(),
            pcal_warnings: Vec::new(),
            prints: Vec::new(),
            pending_writes: Default::default(),
            finalizer_writes: Default::default(),
            diagnostic_prints: Vec::new(),
            finalized_output: FinalOutput::default(),
            gpu_ineligible: None,
            model_summary: None,
            cache: None,
            timings: Timings::default(),
            runner_log: Vec::new(),
            runner: None,
            trace: None,
            verification_trace: None,
            lasso_trace: None,
            trace_text: None,
            trace_bare_end: false,
            view_error: None,
            rebuild: None,
            then_deadlocked: false,
            continue_search: false,
            startup_prints: 0,
            stopped_dfid: None,
            stopped_bfs: None,
            init_diagnostic: None,
            diagnostics: Diagnostics::default(),
            alias: None,
            tier0: None,
            trace_dumps: Vec::new(),
            postcondition: None,
            interpreted_finalizers: false,
            possible_stop: None,
            possible_registers: None,
            symmetry_liveness: None,
            overflow_sites: Vec::new(),
            level_overflow: false,
            no_next_action: false,
            auto_widen: None,
        }
    }

    /// Drops the counterexample trace fields that belong to a verdict the check no longer reports
    pub fn clear_trace(&mut self) {
        self.trace = None;
        self.verification_trace = None;
        self.lasso_trace = None;
        self.trace_text = None;
    }

    /// Drops the path and the information needed to render it when the verdict is discarded
    fn discard_formatted_trace(&mut self) {
        self.clear_trace();
        self.trace_bare_end = false;
        self.view_error = None;
        self.alias = None;
    }

    /// Drops every trace the report would show, the verdict's own and those of the failures a
    /// continued search found, once nothing after the search reads them
    pub fn hide_traces(&mut self, verdict: &mut Verdict) {
        self.clear_trace();
        if let Some(obj) = self.runner.as_mut().and_then(Value::as_object_mut) {
            obj.remove("trace");
            obj.remove("counterexample");
            if let Some(vs) = obj.get_mut("violations").and_then(Value::as_array_mut) {
                for v in vs {
                    if let Some(entry) = v.as_object_mut() {
                        entry.insert("trace".into(), Value::Null);
                        entry.insert("text".into(), Value::Null);
                    }
                }
            }
        }
        if let Some(crate::outcome::StopTotals::Interrupted(stop)) = &mut self.stopped_bfs {
            for f in &mut stop.before {
                (f.trace, f.trace_text) = (None, None);
            }
        }
        if let Verdict::Violations { found, .. } = verdict {
            found.clear_traces();
        }
    }

    /// Adds what the search printed after startup, which TLC prints before any verdict
    pub(crate) fn push_search_prints(&mut self, lines: Vec<String>) {
        self.prints.extend(lines);
    }

    /// Every line printed, in order, but what the checks after the search printed: startup's
    /// and the search's, the interpreter's finalizers' before their checks, and the call
    /// stack's replay
    pub(crate) fn all_prints(&self) -> impl Iterator<Item = &String> {
        self.prints
            .iter()
            .chain(self.finalized_output.before_checks())
            .chain(&self.diagnostic_prints)
    }

    /// Puts what startup printed before any search in `prints`, a line each, which a stopped
    /// report keeps as TLC prints it before any verdict; a print TLC lays out over several
    /// lines gives each of them
    pub fn set_startup_prints(&mut self, prints: Vec<String>) {
        self.prints = prints
            .iter()
            .flat_map(|p| p.split('\n'))
            .map(str::to_string)
            .collect();
        self.startup_prints = self.prints.len();
    }

    /// Leaves a check that ended stopped with no part of an answer, once nothing after the
    /// search can change that: no trace, totals but a compiled stop's partial ones, simulation,
    /// interpreter verdict or print the search made. The finalizers' report stays only where
    /// it says why they stopped the check. An encoding limit keeps its path and prints. A full table
    /// keeps what it printed on the way, as it printed it before it stopped
    pub fn close_stop(&mut self, verdict: &mut Verdict) {
        let reported = verdict.reported();
        let keep_prints = match reported.as_ref() {
            Verdict::Stopped(stop) => {
                self.discard_formatted_trace();
                stop.kind == crate::outcome::StopKind::Capacity
            }
            Verdict::EncodingLimit(_) => {
                // the path to the limit and its prints still describe the run
                self.verification_trace = None;
                self.lasso_trace = None;
                true
            }
            Verdict::Passed(_)
            | Verdict::Simulated
            | Verdict::Built
            | Verdict::Paused { .. }
            | Verdict::Violated { .. }
            | Verdict::Violations { .. }
            | Verdict::Deadlock
            | Verdict::PropertyViolated { .. }
            | Verdict::LivenessViolated { .. }
            | Verdict::PostconditionFailed { .. }
            | Verdict::Error(_) => return,
        };
        // a continued search whose primary failure stopped the check has no final list or totals
        if let std::borrow::Cow::Owned(stop) = reported {
            *verdict = stop;
        }
        // only the typed fields below can describe a partial search
        self.runner = None;
        self.clear_search_outputs(keep_prints);
        self.stopped_dfid = None;
        // replay can place the stop even when a runtime effect leaves the verdict unsettled
        if self
            .stopped_bfs
            .as_ref()
            .and_then(crate::outcome::StopTotals::compiled)
            .is_none()
        {
            self.stopped_bfs = None;
        }
        self.simulation = None;
        if self.tier0.as_ref().is_some_and(|t| t.outcome.answered()) {
            self.tier0 = None;
        }
        if !self
            .postcondition
            .as_ref()
            .is_some_and(PostconditionReport::explains_stop)
        {
            self.postcondition = None;
        }
    }

    fn clear_search_outputs(&mut self, keep_prints: bool) {
        if !keep_prints {
            self.prints.truncate(self.startup_prints);
        }
        self.diagnostics.clear_outputs();
        self.diagnostic_prints.clear();
        self.finalized_output = FinalOutput::default();
        self.rebuild = None;
        self.trace_dumps.clear();
    }

    /// Drops the public verdict-derived outputs (traces, the rebuild and VIEW errors, stop
    /// totals, alias and postcondition reports, trace dumps) while keeping any raw compiled output in `runner` and `runner_log` as diagnostics
    pub fn clear_verdict_outputs(&mut self) {
        self.clear_search_outputs(false);
        self.discard_formatted_trace();
        self.then_deadlocked = false;
        self.stopped_bfs = None;
        self.init_diagnostic = None;
        self.postcondition = None;
    }
}

impl Report {
    /// TLC's exit code for this report, which depends on how it searched; simulation exits 151
    /// on a constant cfg POSTCONDITION
    pub fn exit_code(&self) -> u8 {
        self.verdict
            .report_exit(self.draft.mode, self.draft.postcondition.as_ref())
    }

    /// The `violation` and `error` fields of the JSON report for `verdict`
    fn verdict_json(&self, verdict: &Verdict) -> (Value, Value) {
        match verdict {
            Verdict::Passed(_)
            | Verdict::Simulated
            | Verdict::Deadlock
            | Verdict::Built
            | Verdict::Paused { .. } => (Value::Null, Value::Null),
            Verdict::Violated { property } => (json!({ "property": property }), Value::Null),
            Verdict::PropertyViolated { kind, property, .. } => {
                (json!({ "kind": kind, "property": property }), Value::Null)
            }
            Verdict::LivenessViolated {
                property, lasso, ..
            } => (
                json!({ "kind": "temporal", "property": property, "lasso": lasso }),
                Value::Null,
            ),
            Verdict::PostconditionFailed {
                kind,
                postcondition,
                ..
            } => (
                json!({ "kind": kind.name(), "property": postcondition }),
                Value::Null,
            ),
            Verdict::Error(e) => {
                let (kind, invariant) = match e {
                    EvalError::Assumption(_) => ("assumption", None),
                    EvalError::Invariant { name: n, .. }
                    | EvalError::ContinuedInvariant { name: n, .. }
                    | EvalError::InitInvariant(n)
                    | EvalError::SimInitInvariant(n)
                    | EvalError::PrunedInvariant { name: n, .. } => ("evaluation", Some(n.clone())),
                    EvalError::Next {
                        raised: Raised::Assert,
                        ..
                    } => ("assert", None),
                    EvalError::Next {
                        raised: Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
                        ..
                    } => ("next_evaluation", None),
                    EvalError::Composed { .. } => ("composed_evaluation", None),
                    EvalError::Incomplete { .. } => ("incomplete_successor", None),
                    EvalError::ActionProperty {
                        raised: Raised::Assert,
                        ..
                    } => ("action_property_assert", None),
                    EvalError::ActionProperty {
                        raised: Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
                        ..
                    } => ("action_property_evaluation", None),
                    EvalError::Init(_)
                    | EvalError::InitIncomplete(_)
                    | EvalError::InitUnexpected(_) => ("init_evaluation", None),
                    EvalError::InitPossible { .. } => ("possible_evaluation", None),
                    EvalError::InitView => ("view_evaluation", None),
                    EvalError::NoNextAction => ("no_next_action", None),
                    EvalError::InvariantLevel(n) => ("invariant_level", Some(n.clone())),
                    EvalError::Tautology => ("tautology", None),
                    EvalError::Temporal { .. } => ("temporal_evaluation", None),
                    EvalError::Spec(_) => ("spec_evaluation", None),
                    EvalError::InitAtom(_) => ("property_evaluation", None),
                    EvalError::InitTemporal { atom, .. } => {
                        ("temporal_evaluation", Some(atom.clone()))
                    }
                    EvalError::NumberTooBig { .. } => ("number_too_big", None),
                    EvalError::LivenessAtom {
                        raised: Some(Raised::Assert),
                        ..
                    } => ("liveness_assert", None),
                    EvalError::LivenessAtom { .. } => ("liveness_evaluation", None),
                    EvalError::Int { at, error } => (
                        match error {
                            IntError::Overflow { .. } => "int_overflow",
                            IntError::ZeroPowZero | IntError::NegativeExponent(_) => "int_error",
                        },
                        match at {
                            OverflowAt::Invariant { name, .. } => Some(name.clone()),
                            OverflowAt::Init | OverflowAt::Next { .. } => None,
                        },
                    ),
                };
                let mut error = json!({ "kind": kind, "invariant": invariant, "message": describe(verdict), "hint": eval_hint(e) });
                match e {
                    EvalError::Int {
                        at: OverflowAt::Next { action },
                        ..
                    }
                    | EvalError::Next { action, .. }
                    | EvalError::Composed { action }
                    | EvalError::Incomplete { action } => error["action"] = json!(action),
                    EvalError::ActionProperty { property, .. }
                    | EvalError::Temporal { property, .. } => error["property"] = json!(property),
                    EvalError::InitAtom(atom) => error["property"] = json!(atom),
                    EvalError::LivenessAtom { atom, .. } => error["atom"] = json!(atom),
                    _ => {}
                }
                // the false check TLC reported with its state beside the atom's error
                let violation = match e {
                    EvalError::InitTemporal {
                        reported: Some(InitReported::Invariant(n)),
                        ..
                    } => json!({ "property": n }),
                    EvalError::InitTemporal {
                        reported: Some(InitReported::Property(n)),
                        ..
                    } => json!({ "kind": "initial", "property": n }),
                    _ => Value::Null,
                };
                if let EvalError::NumberTooBig { numeral, in_cfg } = e {
                    error["numeral"] = json!(numeral);
                    error["site"] = json!(if *in_cfg { "cfg" } else { "spec" });
                }
                if let EvalError::Int { at, error: int } = e {
                    if let IntError::Overflow { computing } = int {
                        error["computing"] = json!(computing);
                    }
                    error["site"] = json!(match at {
                        OverflowAt::Init => "init",
                        OverflowAt::Next { .. } => "next",
                        OverflowAt::Invariant { .. } => "invariant",
                    });
                }
                (violation, error)
            }
            Verdict::EncodingLimit(site) => {
                let cause = self.overflow_cause();
                let mut error = json!({
                    "kind": "encoding_overflow",
                    "invariant": null,
                    "message": describe(verdict),
                    "hint": limit_hint(cause, &self.draft.notes),
                    "cause": cause.map_or(Value::Null, crate::widen::Cause::to_json),
                });
                match site {
                    OverflowSite::Invariant(n) => error["invariant"] = json!(n),
                    OverflowSite::Next { action, .. } => error["action"] = json!(action),
                    OverflowSite::LivenessAtom(atom) => error["atom"] = json!(atom),
                }
                (Value::Null, error)
            }
            Verdict::Stopped(s) => {
                let mut error = json!({ "kind": s.kind, "message": s.message, "hint": s.hint });
                if let Some(reason) = s.disposition {
                    error["reason"] = json!(reason);
                }
                (Value::Null, error)
            }
            Verdict::Violations { .. } => unreachable!("replaced by its primary failure"),
        }
    }

    pub fn to_json(&self) -> Value {
        let reported = self.verdict.reported();
        let verdict = reported.as_ref();
        let (violation, error) = self.verdict_json(verdict);
        let stats = self
            .verdict
            .stats()
            .and_then(|s| serde_json::to_value(s).ok())
            .unwrap_or(Value::Null);
        let path = |p: &Option<PathBuf>| p.as_ref().map(|p| p.display().to_string());
        let mut out = json!({
            "tool": "warpspec",
            "schema_version": SCHEMA_VERSION,
            "version": env!("CARGO_PKG_VERSION"),
            "result": self.verdict.label(),
            "exit_code": self.exit_code(),
            "mode": self.draft.mode.name(),
            "spec": path(&self.draft.spec).or_else(|| path(&self.draft.spec_arg)),
            "cfg": path(&self.draft.cfg),
            "backend": self.draft.backend,
            "cpu_backend": self.draft.cpu_backend.map(crate::cpu_backend::CpuBackend::name),
            "threads": self.draft.threads,
            "device": self.draft.device,
            "stats": stats,
            "stopped_bfs": self.draft.stopped_bfs.as_ref().and_then(crate::outcome::StopTotals::tier0),
            "compiled_bfs": self.draft.stopped_bfs.as_ref().and_then(crate::outcome::StopTotals::compiled),
            "simulation": self.draft.simulation.as_ref().map(Simulation::to_json),
            "violation": violation,
            "trace": self.draft.trace,
            "lasso_trace": self.draft.lasso_trace,
            "error": error,
            "notes": self
                .draft
                .notes
                .iter()
                .chain(&self.draft.pcal_warnings)
                .collect::<Vec<_>>(),
            "prints": self.draft.all_prints().collect::<Vec<_>>(),
            "gpu_ineligible": self.draft.gpu_ineligible,
            "model": self.draft.model_summary,
            "cache": self.draft.cache.as_ref().map(|c| json!({ "key": c.key, "inputs_hit": c.inputs_hit, "hit": c.hit, "dir": c.dir.as_ref().map(|d| d.display().to_string()) })),
            "timings": {
                "generate_s": self.draft.timings.generate_s,
                "build_s": self.draft.timings.build_s,
                "run_s": self.draft.timings.run_s,
                "search_s": self.draft.timings.search_s,
                "total_s": self.draft.timings.total_s,
            },
            "checkpoint": self.draft.diagnostics.checkpoint,
            "runner_log": self.draft.runner_log,
            "runner": self.draft.runner,
            "auto_widen": self.widened().map_or(Value::Null, |(log, room)| log.to_json(*room)),
        });
        if let Some(rebuild) = &self.draft.rebuild {
            out["trace_rebuild"] = rebuild.kind.name().into();
        }
        if let Some(a) = &self.draft.alias {
            out["alias"] = a.to_json();
        }
        if let Some(t) = &self.draft.tier0 {
            out["tier0"] = crate::interp::json(t);
        }
        if let Some(p) = &self.draft.postcondition {
            out["postcondition"] = p.to_json();
        }
        if let Some(s) = &self.draft.symmetry_liveness {
            out["symmetry_liveness"] = s.to_json();
        }
        if self.draft.continue_search {
            if let Some(crate::outcome::StopTotals::Interrupted(stop)) = &self.draft.stopped_bfs {
                out["invariants_before_stop"] = json!(stop.before_names());
                if let Some(e) = &stop.raised {
                    out["error_before_stop"] = self.verdict_json(&Verdict::Error(e.clone())).1;
                }
            }
            out["violations"] = match &self.verdict {
                Verdict::Violations { found, .. } => found
                    .all()
                    .iter()
                    .map(found_json)
                    .collect::<Vec<_>>()
                    .into(),
                Verdict::Passed(_) => json!([]),
                _ => Value::Null,
            };
        }
        // present only when asked for, so the default report keeps its shape
        let d = &self.draft.diagnostics;
        if let Some(c) = &d.coverage {
            let rows: Vec<Value> = c
                .actions
                .iter()
                .zip(coverage_names(&self.draft, c))
                .map(|(a, (_, at))| {
                    let mut row = json!(a);
                    if let Some(at) = at {
                        row["location"] = json!(at);
                    }
                    row
                })
                .collect();
            out["coverage"] = rows.into();
            out["coverage_constraint_pruned"] = json!(c.constraint_pruned);
        }
        if let Some(dump) = &d.dump_states {
            out["dump_states"] = json!(dump);
        }
        if !self.draft.trace_dumps.is_empty() {
            out["trace_dumps"] = json!(self.draft.trace_dumps);
        }
        if let Some(dump) = &d.dump_dot {
            out["dump_dot"] = json!(dump);
        }
        out
    }

    /// What adaptive re-layout did, when it widened the layout or said why it did not
    fn widened(&self) -> Option<&(crate::widen::Log, crate::widen::Room)> {
        self.draft
            .auto_widen
            .as_ref()
            .filter(|(log, _)| !log.steps.is_empty() || log.refused.is_some())
    }

    /// The cause auto-widening named for the overflow in Next the check stopped on
    pub fn overflow_cause(&self) -> Option<&crate::widen::Cause> {
        self.draft.auto_widen.as_ref()?.0.cause.as_ref()
    }

    pub fn print_human(&self) {
        let name = |p: &Option<PathBuf>| {
            p.as_ref()
                .and_then(|p| p.file_name())
                .map(|f| f.to_string_lossy().into_owned())
        };
        if let (Some(spec), Some(cfg), Some(backend)) = (
            name(&self.draft.spec),
            name(&self.draft.cfg),
            self.draft.backend,
        ) {
            let with = self
                .draft
                .cpu_backend
                .map(|b| format!(" with the {b}"))
                .unwrap_or_default();
            let on = match (backend, self.draft.threads, &self.draft.device) {
                (_, _, Some(dev)) => format!("on {dev}"),
                (_, Some(1), None) => format!("on the CPU (1 thread){with}"),
                (_, Some(t), None) => format!("on the CPU ({t} threads){with}"),
                _ => format!("on the CPU{with}"),
            };
            let verb = match self.draft.mode {
                Mode::Simulate => "simulating",
                Mode::Exhaustive | Mode::Dfid => "checking",
            };
            println!(
                "warpspec {}: {verb} {spec} with {cfg} {on}",
                env!("CARGO_PKG_VERSION")
            );
        }
        for w in &self.draft.pcal_warnings {
            println!("Warning: {w}");
        }
        // TLC prints these as it evaluates the ASSUMEs and constants and explores states,
        // before its result
        for line in self.draft.all_prints() {
            println!("{line}");
        }
        for line in &self.draft.runner_log {
            println!("{line}");
        }
        if let Some(crate::outcome::StopTotals::Interrupted(stop)) = &self.draft.stopped_bfs {
            for name in stop.before_names() {
                println!("Invariant {name} is violated.");
            }
            // TLC printed the error computing the deadlocked state's successors first
            if let Some(e) = &stop.raised {
                println!("{}", describe(&Verdict::Error(e.clone())));
            }
        }
        if let Some(a) = &self.draft.alias {
            if let Some(e) = &a.error {
                println!("Error: {e}.");
            }
            for w in &a.warnings {
                println!("Warning: {w}.");
            }
        }

        // TLC evaluates the POSTCONDITIONs before it reports a clean finish, and after a
        // violation's counterexample
        let post_first = matches!(
            self.verdict,
            Verdict::Passed(_) | Verdict::Simulated | Verdict::PostconditionFailed { .. }
        );
        if post_first {
            self.print_postcondition();
        }
        match &self.verdict {
            Verdict::Passed(s) => {
                print_stats(s);
            }
            Verdict::PostconditionFailed { stats, .. } => match stats {
                Some(s) => print_totals(s),
                None => {
                    if let Some(r) = self.draft.simulation.as_ref().and_then(|s| s.run.as_ref()) {
                        println!(
                            "{} states generated in {} behaviors.",
                            r.states_generated, r.traces_completed
                        );
                    }
                }
            },
            Verdict::Paused { stats, checkpoint } => {
                println!("{}", describe(&self.verdict));
                println!(
                    "{} states generated, {} distinct states found so far, to depth {}.",
                    stats.generated, stats.distinct, stats.depth
                );
                println!("Resume with: --recover {checkpoint}");
            }
            Verdict::Simulated => {
                if let Some(sim) = &self.draft.simulation {
                    print_simulation(sim);
                }
            }
            Verdict::Stopped(s) => {
                println!("warpspec: {}", describe(&self.verdict));
                if let Some(h) = &s.hint {
                    println!("hint: {h}");
                }
            }
            Verdict::Error(e) => {
                // the runner keeps only a trace that leads to this error, under its own heading
                match &self.draft.trace_text {
                    Some(t) => println!("{t}"),
                    None => println!("{}", describe(&self.verdict)),
                }
                if let Some(h) = eval_hint(e) {
                    println!("hint: {h}");
                }
            }
            Verdict::EncodingLimit(_) => {
                match &self.draft.trace_text {
                    Some(t) => println!("{t}"),
                    None => println!("{}", describe(&self.verdict)),
                }
                let cause = self.overflow_cause();
                if let Some(c) = cause.filter(|c| **c != crate::widen::Cause::Unknown) {
                    println!("The successor stopped the run because {}.", c.describe());
                }
                println!("{LIMIT_NOTE}");
                if let Some(h) = limit_hint(cause, &self.draft.notes) {
                    println!("hint: {h}");
                }
            }
            Verdict::Violations { found, stats, .. } => {
                for f in found.all() {
                    match &f.trace_text {
                        Some(t) => println!("{t}\n"),
                        None => println!("{}", describe(&f.failure.verdict())),
                    }
                    if let Some(e) = &f.trace_error {
                        println!("No counterexample trace: {e}");
                    }
                }
                // a state can fail in more than one way, so the kinds' states are not summed;
                // an error inside Init stops TLC before it expands any initial state
                let in_init = found.init_stop().is_some();
                println!(
                    "Model checking {}. Found {} kind{} of error:",
                    if in_init {
                        "stopped in Init"
                    } else {
                        "completed"
                    },
                    found.all().len(),
                    plural(found.all().len() as u64)
                );
                for f in found.all() {
                    println!("  {}", found_line(f));
                }
                if found
                    .all()
                    .iter()
                    .any(|f| f.failure == Failure::EncodingOverflow(None))
                {
                    println!(
                        "The search skipped the successors it could not build, so these totals cover only the states it reached."
                    );
                }
                print_totals(stats);
            }
            Verdict::Violated { .. }
            | Verdict::Deadlock
            | Verdict::LivenessViolated { .. }
            | Verdict::PropertyViolated { .. } => {
                if let Some(t) = &self.draft.trace_text {
                    println!("{t}");
                } else {
                    println!("{}", describe(&self.verdict));
                }
            }
            v => println!("{}", describe(v)),
        }
        // a refused POSTCONDITION is the stop's own message
        if !post_first && !matches!(self.verdict, Verdict::Stopped(_)) {
            self.print_postcondition();
        }

        if let Some(sim) = &self.draft.simulation {
            print_seed(sim);
        }

        print_diagnostics(&self.draft);
        for w in &self.draft.trace_dumps {
            match &w.error {
                None => println!("Wrote the counterexample to {}.", w.path.display()),
                Some(e) => println!("Warning: no counterexample written: {e}."),
            }
        }
        if let Some((log, room)) = self.widened()
            && !log.steps.is_empty()
        {
            let words = room
                .seq_words
                .map_or("its default".to_string(), |n| n.to_string());
            let cap_room = if room.seq_cap_room {
                ", with --seq-cap-room"
            } else {
                ""
            };
            let set_cap = room
                .set_cap
                .map_or(String::new(), |n| format!(" and --set-cap {n}"));
            println!(
                "A value outgrew the state encoding, so the check ran again from the start with a wider one {} time{}, ending at --int-bits {} and --seq-words {words}{set_cap}{cap_room}.",
                log.steps.len(),
                plural(log.steps.len() as u64),
                room.int_bits
            );
        }
        let t = &self.draft.timings;
        if let Some(c) = &self.draft.cache {
            let compile = if c.hit {
                "compile cached".to_string()
            } else {
                format!("compile {}", secs(t.build_s))
            };
            let generate = if c.inputs_hit {
                "generate cached".to_string()
            } else {
                format!("generate {}", secs(t.generate_s))
            };
            println!(
                "Times: {generate}, {compile}, run {}, total {}.",
                secs(t.run_s),
                secs(t.total_s)
            );
        }
    }
}

impl Report {
    /// What the POSTCONDITIONs printed, and the error of one that does not hold
    fn print_postcondition(&self) {
        for line in self.draft.postcondition.iter().flat_map(|p| p.lines()) {
            println!("{line}");
        }
    }
}

fn print_stats(s: &Stats) {
    match &s.dfid {
        None => {
            println!("Model checking completed. No error has been found.");
            print_totals(s);
        }
        // TLC's -dfid summary has no queue; a search the bound cut short says so
        Some(b) if b.complete => {
            println!("Model checking completed. No error has been found.");
            println!(
                "{} states generated, {} distinct states found.",
                s.generated, s.distinct
            );
            println!(
                "The depth of the complete state graph search is {}.",
                s.depth
            );
            print_search_time(s);
        }
        Some(b) => {
            // a state at the bound is found but not expanded, so its deadlock goes unseen
            let deadlock = match b.deadlock {
                true => format!(" (a deadlock only in their first {})", b.max_depth - 1),
                false => String::new(),
            };
            println!(
                "No error has been found in behaviors of up to {} states{deadlock}; deeper states were not explored.",
                b.max_depth
            );
            println!(
                "{} states generated, {} distinct states found.",
                s.generated, s.distinct
            );
            print_search_time(s);
        }
    }
}

/// TLC's closing totals, including states left to expand
fn print_totals(s: &Stats) {
    println!(
        "{} states generated, {} distinct states found, {} states left on queue.",
        s.generated, s.distinct, s.search.queue
    );
    println!(
        "The depth of the complete state graph search is {}.",
        s.depth
    );
    print_search_time(s);
}

/// How long the search took and how fast it went
fn print_search_time(s: &Stats) {
    println!(
        "Search took {} ({} states/s, {} distinct states/s).",
        secs(s.search.seconds),
        rate(s.search.generated_per_s),
        rate(s.search.distinct_per_s)
    );
}

fn plural(n: u64) -> &'static str {
    if n == 1 { "" } else { "s" }
}

/// The words naming the action a successor was computed with, if the trace names one
fn with_action(action: Option<&str>) -> String {
    action
        .map(|a| format!(" with action {a}"))
        .unwrap_or_default()
}

/// One failure of a `--continue` search, how often and how deep it first occurred
fn found_line(f: &Found) -> String {
    let n = f.states;
    let what = match &f.failure {
        Failure::Invariant(name) => format!("Invariant {name} is violated in"),
        Failure::Evaluation { name, .. } | Failure::PrunedEvaluation { name, .. } => {
            format!("Evaluating invariant {name} failed in")
        }
        Failure::EncodingOverflow(Some(name)) => {
            format!("Encoding overflow while evaluating invariant {name} in")
        }
        Failure::EncodingOverflow(None) => {
            "A successor overflows the state encoding, or an action fails to evaluate, in"
                .to_string()
        }
        Failure::Next {
            action,
            raised,
            stage,
        } => {
            let with = action
                .as_ref()
                .map(|a| format!(" with action {a}"))
                .unwrap_or_default();
            match (raised, stage) {
                (Raised::Assert, CheckStage::Next) => format!(
                    "The first argument of Assert evaluated to FALSE computing a successor{with} in"
                ),
                (Raised::Assert, CheckStage::Constraint) => format!(
                    "The first argument of Assert evaluated to FALSE evaluating the CONSTRAINT on a successor{with} in"
                ),
                (Raised::Assert, CheckStage::ActionConstraint) => format!(
                    "The first argument of Assert evaluated to FALSE evaluating the ACTION_CONSTRAINT on a successor{with} in"
                ),
                (
                    Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
                    CheckStage::Next,
                ) => {
                    format!("Evaluating a successor{with} failed in")
                }
                (
                    Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
                    CheckStage::Constraint,
                ) => {
                    format!("Evaluating the CONSTRAINT on a successor{with} failed in")
                }
                (
                    Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
                    CheckStage::ActionConstraint,
                ) => {
                    format!("Evaluating the ACTION_CONSTRAINT on a successor{with} failed in")
                }
            }
        }
        Failure::Composed { action } => format!(
            "Evaluating an action composition{} failed in",
            with_action(action.as_deref())
        ),
        Failure::Incomplete { action } => format!(
            "A successor{} leaves a variable unassigned in",
            with_action(action.as_deref())
        ),
        Failure::Deadlock => "Deadlock reached in".to_string(),
        Failure::Init(m) | Failure::InitIncomplete(m) => {
            return format!("{m}, after the initial states before it.");
        }
    };
    format!(
        "{what} {n} state{}; the shortest trace has {} state{}.",
        plural(n),
        f.depth,
        plural(f.depth)
    )
}

/// One failure of a `--continue` search in the JSON report
fn found_json(f: &Found) -> Value {
    json!({
        "kind": f.failure.kind(),
        "name": f.failure.name(),
        "states": f.states,
        "depth": f.depth,
        "trace": f.trace,
        "trace_error": f.trace_error.as_ref().map(crate::outcome::TraceGap::message),
    })
}

fn print_simulation(sim: &Simulation) {
    let p = &sim.plan;
    println!(
        "Simulation completed. No error has been found in {} behaviors of up to {} steps.",
        p.traces, p.depth
    );
    if let Some(r) = &sim.run {
        println!(
            "{} states generated; a behavior took {:.1} steps on average, the longest {}.",
            r.states_generated, r.mean_depth, r.max_depth_reached
        );
        println!(
            "Simulation took {} ({} states/s).",
            secs(r.seconds),
            rate(r.states_per_s)
        );
    }
}

/// The seed a simulation ran with and how to repeat it, once the runner walked its behaviors
fn print_seed(sim: &Simulation) {
    let seed = sim.plan.seed;
    let aril = if sim.plan.aril != 0 {
        format!(" --aril {}", sim.plan.aril)
    } else {
        String::new()
    };
    let Some(run) = &sim.run else { return };
    match run.failing_trace {
        Some(i) => println!(
            "The simulation with seed {seed} found this in behavior {i} (counting from 0), after {} behaviors passed and {} states were generated; rerun with --seed {seed}{aril} to reproduce it, or add --replay {i} to walk that behavior alone.",
            run.traces_completed, run.states_generated
        ),
        None => println!(
            "Simulation seed: {seed} (rerun with --seed {seed}{aril} to repeat these behaviors)."
        ),
    }
}

/// Each row of coverage `c` named as TLC's coverage names it, Init by the cfg's INIT or the
/// initial predicate its SPECIFICATION opens with, and where the spec defines that operator
/// (`line 5, col 1 to line 5, col 2 of module M`) when it is found
pub(crate) fn coverage_names(
    draft: &Draft,
    c: &crate::outcome::Coverage,
) -> Vec<(String, Option<String>)> {
    let (info, init) = action_locations(draft);
    coverage_locations(c, info, init)
}

/// The actions named by coverage and simulated counterexamples
pub(crate) fn action_locations(draft: &Draft) -> (crate::trace_dump::SpecInfo, Option<String>) {
    let info = draft
        .spec
        .as_deref()
        .map(|spec| crate::trace_dump::SpecInfo::load(spec, &[]))
        .unwrap_or_default();
    let cfg = draft
        .cfg
        .as_deref()
        .and_then(|cfg| warpspec_syntax::cfg::parse_file(cfg).ok());
    let init = cfg.and_then(|cfg| match (cfg.init, cfg.specification) {
        (Some(init), _) => Some(init.as_str().to_string()),
        (None, Some(spec)) => info.initial_predicate(spec.as_str()).map(str::to_string),
        (None, None) => None,
    });
    (info, init)
}

fn coverage_locations(
    c: &crate::outcome::Coverage,
    info: crate::trace_dump::SpecInfo,
    init: Option<String>,
) -> Vec<(String, Option<String>)> {
    c.actions
        .iter()
        .enumerate()
        .map(|(i, a)| {
            let name = match (i, &init) {
                (0, Some(init)) => init.clone(),
                _ => a.action.clone(),
            };
            // an action of an instance, `I!A`, is where the spec names the instance `I`
            let loc = match name.split_once('!') {
                Some((i, _)) => info.instance(i),
                None => info.definition(&name).map(|(loc, _)| loc),
            };
            let at = loc.map(|loc| {
                let r = &loc.range;
                format!(
                    "line {}, col {} to line {}, col {} of module {}",
                    r.begin_line, r.begin_col, r.end_line, r.end_col, loc.module
                )
            });
            (name, at)
        })
        .collect()
}

/// Puts the coverage rows in TLC's order: Init's first, then each action by where the spec
/// defines it, the root module's first and then each module it extends in the order it names
/// them, those it cannot place last in the runner's order
pub(crate) fn order_coverage(draft: &mut Draft) {
    let Some(c) = draft.diagnostics.coverage.as_ref() else {
        return;
    };
    let info = draft
        .spec
        .as_deref()
        .map(|spec| crate::trace_dump::SpecInfo::load(spec, &[]))
        .unwrap_or_default();
    let unplaced = (usize::MAX, u64::MAX, u64::MAX);
    let at: Vec<(usize, u64, u64)> = coverage_names(draft, c)
        .into_iter()
        .map(|(_, at)| {
            at.and_then(|at| {
                let rest = at.strip_prefix("line ")?;
                let (line, rest) = rest.split_once(", col ")?;
                let (col, rest) = rest.split_once(' ')?;
                let (_, module) = rest.rsplit_once(" of module ")?;
                Some((
                    info.module_place(module).unwrap_or(usize::MAX),
                    line.parse().ok()?,
                    col.parse().ok()?,
                ))
            })
            .unwrap_or(unplaced)
        })
        .collect();
    let Some(c) = draft.diagnostics.coverage.as_mut() else {
        return;
    };
    let mut rows: Vec<_> = c.actions.drain(..).zip(at).collect();
    if let Some((_, rest)) = rows.split_first_mut() {
        rest.sort_by_key(|(_, at)| *at);
    }
    c.actions = rows.into_iter().map(|(a, _)| a).collect();
}

/// The coverage table as TLC prints it, `<Action location>: distinct:generated`, with
/// actions that generated no state flagged, and where the state graph went
fn print_diagnostics(draft: &Draft) {
    let d = &draft.diagnostics;
    if let Some(c) = &d.coverage {
        // a pruned successor is in no action's count, so an action at 0 may have fired
        let (flag, none) = if c.constraint_pruned == 0 {
            ("never generated a state", "generated no states")
        } else {
            (
                "generated no state the CONSTRAINT kept",
                "generated no states the CONSTRAINT kept",
            )
        };
        println!("Coverage (distinct states found:states generated, per action):");
        for (a, (name, at)) in c.actions.iter().zip(coverage_names(draft, c)) {
            let row = match at {
                Some(at) => format!("  <{name} {at}>: {}:{}", a.distinct, a.generated),
                None => format!("  <{name}>: {}:{}", a.distinct, a.generated),
            };
            if a.generated == 0 {
                println!("{row}  <- {flag}");
            } else {
                println!("{row}");
            }
        }
        let zero: Vec<&str> = c
            .actions
            .iter()
            .filter(|a| a.generated == 0)
            .map(|a| a.action.as_str())
            .collect();
        if !zero.is_empty() {
            println!(
                "Warning: {} {none} (zero coverage): {}.",
                if zero.len() == 1 {
                    "1 action"
                } else {
                    "these actions"
                },
                zero.join(", ")
            );
        }
        if c.constraint_pruned > 0 {
            println!(
                "{} generated successors the CONSTRAINT pruned are not in any action's count (TLC counts them under the action that generated them).",
                c.constraint_pruned
            );
        }
    }
    if let Some(dump) = &d.dump_states {
        println!("Wrote {} states to {}.", dump.states, dump.path.display());
    }
    if let Some(dump) = &d.dump_dot {
        println!(
            "Wrote the state graph ({} states, {} transitions) to {}.",
            dump.nodes,
            dump.edges,
            dump.path.display()
        );
    }
}

/// An assumption failure for both CLIs. Some evaluator messages already
/// include their final period
pub(crate) fn assumption_message(message: &str) -> String {
    let mut text = message.to_string();
    if !text.ends_with('.') {
        text.push('.');
    }
    text
}

/// One line naming what happened, in TLC's words where TLC has them
pub fn describe(v: &Verdict) -> String {
    match v {
        Verdict::Passed(_) => "No error has been found.".to_string(),
        Verdict::Simulated => "No error has been found in the simulated behaviors.".to_string(),
        Verdict::Built => "Compiled the model; no search ran (--build-only).".to_string(),
        Verdict::Paused { checkpoint, .. } => {
            format!("Paused: the search is saved in the checkpoint at {checkpoint}.")
        }
        Verdict::Violated { property } => format!("Error: Invariant {property} is violated."),
        Verdict::PropertyViolated { kind, property, .. } if kind == "safety_temporal" => {
            format!("Error: Temporal property {property} was violated.")
        }
        Verdict::PropertyViolated { kind, property, .. } => {
            format!("Error: Property {property} ({kind}) is violated.")
        }
        Verdict::LivenessViolated {
            property, lasso, ..
        } => match lasso {
            Some(l) => format!(
                "Error: Temporal property {property} is violated (lasso: stem {}, cycle {}).",
                l.stem, l.cycle
            ),
            None => format!("Error: Temporal property {property} is violated."),
        },
        Verdict::Deadlock => "Error: Deadlock reached.".to_string(),
        Verdict::PostconditionFailed { message, .. } => format!("Error: {message}"),
        Verdict::Error(EvalError::Assumption(m)) => format!("Error: {}", assumption_message(m)),
        Verdict::Error(EvalError::Invariant { name: n, .. } | EvalError::ContinuedInvariant { name: n, .. }) => format!("Error: Evaluating invariant {n} failed."),
        Verdict::Error(EvalError::InitInvariant(n) | EvalError::SimInitInvariant(n)) => format!("Error: Evaluating invariant {n} failed on an initial state."),
        Verdict::Error(EvalError::PrunedInvariant { name: n, .. }) => format!("Error: Evaluating invariant {n} failed on a successor CONSTRAINT or ACTION_CONSTRAINT prunes."),
        Verdict::EncodingLimit(OverflowSite::Invariant(n)) => format!("Encoding overflow while evaluating invariant {n}: a value fell outside warpspec's state encoding."),
        Verdict::EncodingLimit(OverflowSite::LivenessAtom(atom)) => format!("Encoding overflow while evaluating the liveness check {atom}: a value fell outside warpspec's state encoding."),
        Verdict::EncodingLimit(OverflowSite::Next { action: None, .. }) => "Encoding overflow: a successor holds a value outside warpspec's state encoding, or evaluating an action or the cfg's VIEW failed where the model cannot tell which.".to_string(),
        Verdict::Error(EvalError::InitView) => "Error: Evaluating the cfg's VIEW on an initial state failed.".to_string(),
        Verdict::Error(EvalError::InitAtom(atom)) => format!("Error: Evaluating the property's predicate {atom} failed on an initial state."),
        Verdict::Error(EvalError::InitTemporal { atom, reported, .. }) => {
            let then = match reported {
                Some(InitReported::Invariant(n)) => format!("; checking Init again, invariant {n} is violated by an initial state"),
                Some(InitReported::Property(n)) => format!("; checking Init again, property {n} is violated by an initial state"),
                None => String::new(),
            };
            format!("Error: Evaluating the temporal property's state predicate {atom} failed on an initial state{then}.")
        }
        Verdict::Error(EvalError::Next {
            action,
            raised,
            stage,
            ..
        }) => {
            let with = action
                .as_ref()
                .map(|a| format!(" with action {a}"))
                .unwrap_or_default();
            match (raised, stage) {
                (Raised::Assert, CheckStage::Next) => format!(
                    "Error: The first argument of Assert evaluated to FALSE computing a successor{with}."
                ),
                (Raised::Assert, CheckStage::Constraint) => format!(
                    "Error: The first argument of Assert evaluated to FALSE evaluating the CONSTRAINT on a successor{with}."
                ),
                (Raised::Assert, CheckStage::ActionConstraint) => format!(
                    "Error: The first argument of Assert evaluated to FALSE evaluating the ACTION_CONSTRAINT on a successor{with}."
                ),
                (
                    Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
                    CheckStage::Next,
                ) => {
                    format!("Error: Evaluating Next failed computing a successor{with}.")
                }
                (
                    Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
                    CheckStage::Constraint,
                ) => {
                    format!("Error: Evaluating the CONSTRAINT failed on a successor{with}.")
                }
                (
                    Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
                    CheckStage::ActionConstraint,
                ) => format!(
                    "Error: Evaluating the ACTION_CONSTRAINT failed on a successor{with}."
                ),
            }
        }
        Verdict::Error(EvalError::Composed { action }) => format!("Error: Evaluating an action composition (\\cdot) failed computing a successor{}.", with_action(action.as_deref())),
        Verdict::Error(EvalError::Incomplete { action }) => match action {
            Some(a) => format!("Error: Successor state is not completely specified by action {a} of the next-state relation."),
            None => "Error: Successor state is not completely specified by the next-state action.".to_string(),
        },
        Verdict::Error(EvalError::ActionProperty {
            property, raised, ..
        }) => match raised {
            Raised::Assert => format!("Error: Evaluating action property {property} failed: the first argument of Assert evaluated to FALSE."),
            Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown => format!("Error: Evaluating action property {property} failed."),
        },
        Verdict::Error(EvalError::InvariantLevel(n)) => format!("Error: The invariant {n} is not a state predicate (one with no primes or temporal operators)."),
        Verdict::Error(EvalError::Tautology) => "Error: Temporal formula is a tautology (its negation is unsatisfiable).".to_string(),
        Verdict::Error(EvalError::Temporal { property, failure }) => format!("Error: Evaluating a constant part of the temporal property {property} failed as TLC builds its tableau: {}", failure.message()),
        Verdict::Error(EvalError::Spec(m)) => format!("Error: {m}"),
        Verdict::Error(EvalError::Init(m)) => format!("Error: {}.", m.trim_end_matches('.')),
        Verdict::Error(EvalError::InitIncomplete(m) | EvalError::InitUnexpected(m)) => {
            format!("Error: {m}")
        }
        Verdict::Error(EvalError::InitPossible { predicate, message }) => {
            format!("Error: Evaluating _POSSIBLE {predicate} on an initial state failed: {message}.")
        }
        Verdict::Error(EvalError::LivenessAtom { atom, raised }) => match raised {
            Some(Raised::Assert) => format!("Error: Evaluating the liveness check {atom} failed: the first argument of Assert evaluated to FALSE."),
            Some(Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown) | None => format!("Error: Evaluating the liveness check {atom} failed."),
        },
        Verdict::Error(EvalError::NoNextAction) => "Error: No next state actions defined to generate successor states from.".to_string(),
        Verdict::EncodingLimit(OverflowSite::Next { action: Some(a), .. }) => format!("Encoding overflow computing a successor with action {a}: a value fell outside warpspec's state encoding, or evaluating the action or the cfg's VIEW failed where the model cannot tell which."),
        Verdict::Error(EvalError::Int { at: OverflowAt::Invariant { name, initial: false, .. }, error }) => format!("Error: Evaluating invariant {name} failed.\n{}", error.message()),
        Verdict::Error(EvalError::Int { error, .. }) => format!("Error: {}", error.message()),
        Verdict::Error(EvalError::NumberTooBig { numeral, .. }) => format!("Error: TLC can't handle a number this big.\n{numeral}"),
        Verdict::Stopped(s) => format!("{}: {}", serde_json::to_value(s.kind).ok().and_then(|k| k.as_str().map(str::to_string)).unwrap_or_default().replace('_', " "), s.message),
        Verdict::Violations { found, .. } => describe(&found.primary().failure.verdict()),
    }
}

/// What the human report says after an encoding limit's message: it is warpspec's limit,
/// which TLC does not have, so the check gives no verdict of TLC's
pub const LIMIT_NOTE: &str = "This is a limit of warpspec's state encoding, not an error TLC raises, so the check stops without TLC's verdict.";

/// What to try after an encoding limit. Where the run named its site, it names what bounds
/// that site; otherwise only the bounds the generator's `notes` say it chose itself, so
/// `--int-bits` is offered only when an integer was encoded with room it gives, and never
/// for a tuple, record or set that outgrew what Init or a type showed
pub fn limit_hint(cause: Option<&crate::widen::Cause>, notes: &[String]) -> Option<String> {
    use crate::widen::{Cause, SiteKind};
    Some(match cause {
        Some(Cause::Site(s)) if matches!(s.kind, SiteKind::RuntimeEffect | SiteKind::InvariantEffect) => return None,
        Some(Cause::EvalError) => "the model could not tell this successor's error, which TLC raises too, such as a division by zero or a function applied outside its domain, from a value outside the encoding: check it on the CPU, whose trace tells them apart".to_string(),
        Some(Cause::Fork) => "an action forked one successor past what the check counts: make its primeless \\E and \\/ fork less, such as `S # {}` for `\\E a \\in S : TRUE`".to_string(),
        Some(Cause::Site(s)) if s.kind == SiteKind::Int => "bound the integer in TypeOK or a CONSTRAINT, or pass a larger --int-bits; past 32 bits TLC's integers overflow too".to_string(),
        Some(Cause::Site(s)) if s.kind == SiteKind::Cut => "TLC checks the invariants on a successor the CONSTRAINT prunes, which here holds more elements than the cap that sizes the sequence: pass --seq-cap-room for one element more (a check that widens sets it itself), or guard the action that grows it with `Len(s) < k` so the CONSTRAINT never prunes it".to_string(),
        Some(Cause::Site(s)) if s.kind == SiteKind::SeqLen => "bound the sequence's length with `Len(s) <= k` in TypeOK or a CONSTRAINT, or pass a larger --seq-words".to_string(),
        Some(Cause::Site(s)) if s.kind == SiteKind::SetCap => "bound the set's size with `Cardinality(s) <= k` in TypeOK or a CONSTRAINT, or pass a larger --set-cap (up to 64)".to_string(),
        _ => overflow_hint(notes),
    })
}

/// What to try after an evaluation error TLC raises too
pub fn eval_hint(e: &EvalError) -> Option<String> {
    match e {
        EvalError::Invariant { .. }
        | EvalError::ContinuedInvariant { .. }
        | EvalError::InitInvariant(_)
        | EvalError::SimInitInvariant(_) => Some(
            "TLC reports an error evaluating this invariant too, such as a failed Assert or a function applied outside its domain".to_string(),
        ),
        EvalError::PrunedInvariant { .. } => Some(
            "TLC reports an error evaluating this invariant too, then replays the parent state's Next on the pruned successor as it prints the trace".to_string(),
        ),
        EvalError::LivenessAtom {
            raised: Some(Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown),
            ..
        } => Some(
            "TLC stops with this error too as it checks the temporal PROPERTY or fairness condition on a state or step, such as a division by zero".to_string(),
        ),
        EvalError::LivenessAtom { raised: None, .. } => Some(
            "the model cannot tell an error TLC raises too as it checks the temporal PROPERTY or fairness condition, such as a division by zero, from a value outside the state encoding".to_string(),
        ),
        EvalError::InitView => Some(
            "TLC stops with this error too, such as a function the view applies outside its domain".to_string(),
        ),
        EvalError::InitAtom(_) => Some(
            "TLC stops with this error too as it computes the initial states, such as a division by zero or a function applied outside its domain".to_string(),
        ),
        EvalError::InitTemporal { .. } => Some(
            "TLC raises this error too as it adds the initial state to its liveness graph, such as a division by zero or a function applied outside its domain".to_string(),
        ),
        EvalError::Init(_) | EvalError::InitIncomplete(_) | EvalError::InitUnexpected(_) => Some(
            "TLC stops computing the initial states with this error too; fix the expression Init evaluates".to_string(),
        ),
        EvalError::InitPossible { .. } => Some(
            "TLC evaluates the _POSSIBLE predicates on each initial state and stops computing them with this error too, before anything its search would find; fix the predicate".to_string(),
        ),
        EvalError::Incomplete { .. } => Some(
            "TLC stops with this error too: each branch of the action must assign every variable, such as with `UNCHANGED y`".to_string(),
        ),
        EvalError::Next {
            raised: Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
            ..
        }
        | EvalError::Composed { .. }
        | EvalError::ActionProperty {
            raised: Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown,
            ..
        } => Some(
            "TLC stops with this error too, such as a function applied outside its domain or a division by zero"
                .to_string(),
        ),
        EvalError::Next {
            raised: Raised::Assert,
            ..
        }
        | EvalError::ActionProperty {
            raised: Raised::Assert,
            ..
        }
        | EvalError::LivenessAtom {
            raised: Some(Raised::Assert),
            ..
        }
        | EvalError::Assumption(_)
        | EvalError::NoNextAction
        | EvalError::Int { .. }
        | EvalError::NumberTooBig { .. }
        | EvalError::InvariantLevel(_)
        | EvalError::Tautology
        | EvalError::Temporal { .. }
        | EvalError::Spec(_) => None,
    }
}

/// The fixes for an encoding overflow that the generator's notes leave open
fn overflow_hint(notes: &[String]) -> String {
    let any = |keys: &[&str]| notes.iter().any(|n| keys.iter().any(|k| n.contains(k)));
    let mut fixes = vec!["declare each variable's full domain in TypeOK (`v \\in S`)"];
    if any(&["type inferred from Init"]) {
        fixes[0] = "give each variable typed from Init (see the notes) its full domain in TypeOK (`v \\in S`)";
    }
    if any(&["no length bound;"]) {
        fixes.push("bound each sequence with an invariant such as Len(s) <= k");
    }
    if any(&["no Cardinality bound;"]) {
        fixes.push("bound each large set with an invariant such as Cardinality(s) <= k");
    }
    if any(&[
        "no upper bound;",
        "no lower bound;",
        "unbounded; encoded as",
        "Init's values reach",
    ]) {
        fixes.push("rerun with a larger --int-bits for the integers the notes say it encoded");
    }
    let last = fixes.pop().expect("one fix at least");
    let fixes = match fixes.len() {
        0 => last.to_string(),
        _ => format!("{}, or {last}", fixes.join(", ")),
    };
    let hint = format!(
        "if TLC accepts the spec, a value outgrew the state encoding the generator chose: {fixes}"
    );
    // the generator's note on a slot whose primeless forks can count past what `build` packs
    if any(&["which a run cannot count"]) {
        return format!(
            "{hint}; or an action the notes name forked one successor past what the check counts: make its primeless \\E and \\/ fork less, such as `S # {{}}` for `\\E a \\in S : TRUE`"
        );
    }
    hint
}

fn secs(s: f64) -> String {
    if s < 10.0 {
        format!("{s:.2} s")
    } else {
        format!("{s:.1} s")
    }
}

fn rate(r: f64) -> String {
    match r {
        r if r >= 1e9 => format!("{:.2}G", r / 1e9),
        r if r >= 1e6 => format!("{:.1}M", r / 1e6),
        r if r >= 1e3 => format!("{:.1}K", r / 1e3),
        r => format!("{r:.0}"),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::Path;

    use serde_json::Value;

    use super::{Draft, Report};
    use crate::outcome::{
        CheckStage, ContinuedRaise, EvalError, InitReported, IntError, InvariantReplay,
        KeepCallStack, OverflowAt, PrunedCause, Raised, TemporalFailure, Verdict,
    };

    #[test]
    fn a_late_stop_discards_the_runner_even_when_capacity_keeps_prints() {
        use crate::outcome::{Stop, StopKind};

        for stop in [
            Stop::new(StopKind::Generation, "stopped"),
            Stop::unsettled("stopped"),
            Stop::new(StopKind::Capacity, "stopped"),
        ] {
            let mut draft = Draft::new(None);
            draft.runner = Some(serde_json::json!({
                "violations": [{"name":"Late"}], "distinct": 600, "trace": [{"state":1}],
                "checkpoint": {"dir":"pending"}, "simulation": {"states_generated":1}
            }));
            draft.alias = Some(crate::alias::AliasReport {
                name: "Display".into(),
                ..Default::default()
            });
            draft.trace_bare_end = true;
            draft.diagnostics.coverage = Some(crate::outcome::Coverage {
                actions: Vec::new(),
                constraint_pruned: 3,
            });
            draft.diagnostics.dump_dot = Some(crate::outcome::DumpDot {
                path: "graph".into(),
                nodes: 2,
                edges: 1,
            });
            draft.diagnostics.dump_states = Some(crate::outcome::DumpStates {
                path: "states".into(),
                states: 2,
            });
            draft.set_startup_prints(vec!["startup".into()]);
            draft.prints.push("search".into());
            let kind = stop.kind;
            let mut verdict = Verdict::Stopped(stop);
            draft.close_stop(&mut verdict);
            assert_eq!(draft.runner, None);
            assert!(draft.alias.is_none() && !draft.trace_bare_end);
            if kind == StopKind::Capacity {
                assert_eq!(draft.prints, ["startup", "search"]);
            } else {
                assert_eq!(draft.prints, ["startup"]);
            }
            let report = Report { draft, verdict }.to_json();
            for field in [
                "coverage",
                "coverage_constraint_pruned",
                "dump_states",
                "dump_dot",
            ] {
                assert!(report.get(field).is_none(), "{field}");
            }
            assert_eq!(
                report["error"]["reason"].as_str(),
                (kind == StopKind::Runner).then_some("unsettled")
            );
        }
    }

    #[test]
    fn encoding_limit_keeps_the_path_and_prints_without_the_runner() {
        use super::ViewError;
        use crate::alias::AliasReport;
        use crate::outcome::OverflowSite;
        use std::num::NonZeroUsize;

        let mut draft = Draft::new(None);
        let path = serde_json::json!([{"state":1},{"state":2}]);
        draft.trace = Some(path.clone());
        let alias = AliasReport {
            name: "Display".into(),
            error: Some("failed".into()),
            warnings: Vec::new(),
        };
        let view_error = ViewError {
            state: NonZeroUsize::MIN,
            message: "undefined".into(),
        };
        draft.alias = Some(alias.clone());
        draft.view_error = Some(view_error.clone());
        draft.trace_bare_end = true;
        draft.runner = Some(serde_json::json!({"trace":path, "violation":{"name":"Late"}}));
        draft.prints.push("search".into());
        draft.close_stop(&mut Verdict::EncodingLimit(OverflowSite::Invariant(
            "Inv".into(),
        )));
        assert_eq!(draft.runner, None);
        assert_eq!(draft.trace, Some(path));
        assert_eq!(draft.alias, Some(alias));
        assert_eq!(draft.view_error, Some(view_error));
        assert!(draft.trace_bare_end);
        assert_eq!(draft.prints, ["search"]);
    }

    /// Limits every object schema that lists `properties` to those keys, matching `tests/schema.rs`
    fn close_schema(schema: &mut Value) {
        match schema {
            Value::Object(map) => {
                if map.contains_key("properties") && !map.contains_key("additionalProperties") {
                    map.insert("additionalProperties".into(), Value::Bool(false));
                }
                map.values_mut().for_each(close_schema);
            }
            Value::Array(items) => items.iter_mut().for_each(close_schema),
            _ => {}
        }
    }

    /// Names the variant so adding a new `EvalError` variant fails compilation until this test
    /// exercises it
    fn variant_tag(err: &EvalError) -> &'static str {
        match err {
            EvalError::Assumption(_) => "Assumption",
            EvalError::Invariant { .. } => "Invariant",
            EvalError::ContinuedInvariant { .. } => "ContinuedInvariant",
            EvalError::InitInvariant(_) => "InitInvariant",
            EvalError::PrunedInvariant { .. } => "PrunedInvariant",
            EvalError::SimInitInvariant(_) => "SimInitInvariant",
            EvalError::InitAtom(_) => "InitAtom",
            EvalError::Next {
                raised: Raised::Assert,
                ..
            } => "Next(Assert)",
            EvalError::Next { .. } => "Next(Other)",
            EvalError::Composed { .. } => "Composed",
            EvalError::Incomplete { .. } => "Incomplete",
            EvalError::ActionProperty {
                raised: Raised::Assert,
                ..
            } => "ActionProperty(Assert)",
            EvalError::ActionProperty { .. } => "ActionProperty(Other)",
            EvalError::LivenessAtom {
                raised: Some(Raised::Assert),
                ..
            } => "LivenessAtom(Assert)",
            EvalError::LivenessAtom { .. } => "LivenessAtom(Other)",
            EvalError::InitView => "InitView",
            EvalError::NoNextAction => "NoNextAction",
            EvalError::InitTemporal { .. } => "InitTemporal",
            EvalError::Init(_) => "Init",
            EvalError::InitIncomplete(_) => "InitIncomplete",
            EvalError::InitUnexpected(_) => "InitUnexpected",
            EvalError::InitPossible { .. } => "InitPossible",
            EvalError::Int {
                error: IntError::Overflow { .. },
                ..
            } => "Int(Overflow)",
            EvalError::Int { .. } => "Int(Other)",
            EvalError::NumberTooBig { .. } => "NumberTooBig",
            EvalError::InvariantLevel(_) => "InvariantLevel",
            EvalError::Tautology => "Tautology",
            EvalError::Temporal { .. } => "Temporal",
            EvalError::Spec(_) => "Spec",
        }
    }

    #[test]
    fn every_eval_error_kind_matches_check_v1_schema() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/schema/check-v1.json");
        let text = std::fs::read_to_string(&path).expect("read check-v1.json");
        let mut schema: Value = serde_json::from_str(&text).expect("parse check-v1.json");
        let schema_kinds: BTreeSet<String> =
            schema["$defs"]["eval_error"]["properties"]["kind"]["enum"]
                .as_array()
                .expect("eval_error kind enum")
                .iter()
                .map(|v| v.as_str().expect("kind string").to_string())
                .collect();
        close_schema(&mut schema);
        let validator = jsonschema::draft202012::new(&schema).expect("compile check-v1.json");

        let cases = vec![
            EvalError::Assumption("Assumption A is false".into()),
            EvalError::Invariant {
                name: "Inv".into(),
                replay: InvariantReplay::Quiet,
            },
            EvalError::ContinuedInvariant {
                name: "Inv".into(),
                raised: Box::new(ContinuedRaise {
                    own: None,
                    state: None,
                    replay: InvariantReplay::Quiet,
                }),
            },
            EvalError::InitInvariant("Inv".into()),
            EvalError::PrunedInvariant {
                name: "Inv".into(),
                cause: PrunedCause::Eval,
                keep_call_stack: KeepCallStack::Kept,
            },
            EvalError::SimInitInvariant("Inv".into()),
            EvalError::InitAtom("P: initial predicate".into()),
            EvalError::Next {
                action: Some("Step".into()),
                raised: Raised::Assert,
                stage: CheckStage::Next,
                keep_call_stack: KeepCallStack::Kept,
            },
            EvalError::Next {
                action: Some("Step".into()),
                raised: Raised::Error,
                stage: CheckStage::Next,
                keep_call_stack: KeepCallStack::Kept,
            },
            EvalError::Composed {
                action: Some("Step".into()),
            },
            EvalError::Incomplete {
                action: Some("Step".into()),
            },
            EvalError::ActionProperty {
                property: "Prop".into(),
                raised: Raised::Assert,
                keep_call_stack: KeepCallStack::Kept,
            },
            EvalError::ActionProperty {
                property: "Prop".into(),
                raised: Raised::Error,
                keep_call_stack: KeepCallStack::Kept,
            },
            EvalError::LivenessAtom {
                atom: "Live: state predicate 0".into(),
                raised: Some(Raised::Assert),
            },
            EvalError::LivenessAtom {
                atom: "Live: state predicate 0".into(),
                raised: Some(Raised::Error),
            },
            EvalError::LivenessAtom {
                atom: "Live: state predicate 0".into(),
                raised: None,
            },
            EvalError::InitView,
            EvalError::NoNextAction,
            EvalError::InitTemporal {
                atom: "Live: state predicate 0".into(),
                reported: None,
                raised: None,
            },
            EvalError::InitTemporal {
                atom: "Live: state predicate 0".into(),
                reported: Some(InitReported::Invariant("Inv".into())),
                raised: None,
            },
            EvalError::InitTemporal {
                atom: "Live: state predicate 0".into(),
                reported: Some(InitReported::Property("Prop".into())),
                raised: None,
            },
            EvalError::Init("Evaluating Init failed".into()),
            EvalError::InitIncomplete("Initial state is not completely specified".into()),
            EvalError::InitUnexpected("RuntimeException".into()),
            EvalError::InitPossible {
                predicate: "Witness".into(),
                message: "boom".into(),
            },
            EvalError::Int {
                at: OverflowAt::Init,
                error: IntError::Overflow {
                    computing: "2147483647+1".into(),
                },
            },
            EvalError::Int {
                at: OverflowAt::Next {
                    action: Some("Step".into()),
                },
                error: IntError::ZeroPowZero,
            },
            EvalError::Int {
                at: OverflowAt::Invariant {
                    name: "Inv".into(),
                    initial: false,
                    replayed: false,
                },
                error: IntError::NegativeExponent("2^-1".into()),
            },
            EvalError::NumberTooBig {
                numeral: "99999999999999999999".into(),
                in_cfg: false,
            },
            EvalError::NumberTooBig {
                numeral: "99999999999999999999".into(),
                in_cfg: true,
            },
            EvalError::InvariantLevel("Primed".into()),
            EvalError::Tautology,
            EvalError::Temporal {
                property: "Live".into(),
                failure: TemporalFailure::DivisionByZero,
            },
            EvalError::Spec("StackOverflowError".into()),
        ];

        let mut emitted_kinds = BTreeSet::new();
        for err in cases {
            let tag = variant_tag(&err);
            let report = Report {
                draft: Draft::new(None),
                verdict: Verdict::Error(err),
            }
            .to_json();
            let errors: Vec<String> = validator
                .iter_errors(&report)
                .map(|e| format!("{e} at {}", e.instance_path()))
                .collect();
            assert!(
                errors.is_empty(),
                "{tag} failed check-v1.json validation:\n{}\n{report:#}",
                errors.join("\n")
            );
            let kind = report["error"]["kind"]
                .as_str()
                .expect("eval_error kind is a string");
            emitted_kinds.insert(kind.to_string());
        }

        assert_eq!(
            emitted_kinds, schema_kinds,
            "docs/schema/check-v1.json eval_error kinds must match report.rs"
        );
    }
}
