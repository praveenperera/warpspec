//! Publish a result only after the interpreter finishes all checks
use super::diagnostics::{Diagnostics, WrittenDump};
use super::totals::{self, Search};
use super::{Output, Staged, TraceDisplay, lines, stop};
use serde_json::{Value, json};
use std::process::ExitCode;
use warpspec_abi::check_order::CheckMode;
use warpspec_abi::finalization::OutputEvent;
use warpspec_abi::finalization::{CheckKind, Disposition, FinalizerField};
use warpspec_abi::trace_recovery::{
    InvariantSite, RecoveryFailureKind, RecoveryPhase, TraceFailure, TraceRecoveryOutcome,
};
use warpspec_interp::{
    CheckMessages, FinalReport, InitDiagnostic, InitReported, PostconditionHeld,
    PostconditionOutcome, Postconditions, PropertyKind, StartupReport, Stats, Stop, Trace, Verdict,
};
use warpspec_value::TlcError;

pub(crate) enum Answer {
    Settled(Box<StartupReport>),
    Finished(Box<FinalReport>),
}

/// What TLC met as it rebuilt `trace`'s last step, by its name in `trace_rebuild`; none where
/// it rebuilt the step, or prints another in its place and goes on
fn rebuild_error(trace: &Trace) -> Option<&'static str> {
    let outcome = trace.recovery.as_ref()?.decided.outcome();
    let TraceRecoveryOutcome::FailedLikeTlc(failure) = outcome else {
        return None;
    };
    if failure.phase() != RecoveryPhase::FinalActionRebuild {
        return None;
    }
    match failure.kind() {
        RecoveryFailureKind::NullSuccessor => Some("null_successor"),
        RecoveryFailureKind::RecoveredNull => Some("recovered_null"),
        RecoveryFailureKind::EvalFault(raised) => Some(raised.as_wire()),
        RecoveryFailureKind::TooManyNextStates => Some("too_many_next_states"),
        RecoveryFailureKind::NoMatchingInitialState
        | RecoveryFailureKind::NoMatchingTransition
        | RecoveryFailureKind::PrunedByConstraint
        | RecoveryFailureKind::PrunedSymmetryTwin
        | RecoveryFailureKind::ActionSplitAmbiguous => None,
    }
}

pub(super) fn number_too_big(
    output: &Output,
    site: warpspec_interp::NumeralSite,
    numeral: &str,
    message: &str,
    startup: &[Vec<String>],
) -> ExitCode {
    use warpspec_interp::NumeralSite;
    if let Some(tlc) = &output.tlc {
        return tlc.number_too_big(site, message);
    }
    let site = match site {
        NumeralSite::Spec => "spec",
        NumeralSite::Cfg => "cfg",
    };
    if output.json {
        let mut out = output.envelope("error", 255, startup);
        out["error"] = json!({"kind":"number_too_big","invariant":null,"message":message,"hint":null,"numeral":numeral,"site":site});
        println!("{out}");
    } else {
        eprintln!("Error: {message}");
    }
    ExitCode::from(255)
}

/// What TLC reports of a check that evaluated to FALSE. The `_POSSIBLE` one names only the
/// first predicate no state witnessed
pub(crate) fn false_check(p: &PostconditionOutcome) -> String {
    let (name, at) = (&p.name, &p.at);
    match p.kind {
        CheckKind::Possible => format!(
            "The _POSSIBLE predicate {name} at {at} was never witnessed.\n\
             Others may be unwitnessed too; only witnessed predicates appear with a\n\
             non-zero count in the record printed above.\n\
             See https://explain.tlapl.us/possible-conditions for additional details."
        ),
        CheckKind::Postcondition | CheckKind::TraceDump => {
            format!("Postcondition {name} at {at} is false.")
        }
    }
}

impl Answer {
    /// How many states the counterexample has, a lasso's stem and cycle each once
    fn trace_states(&self) -> u64 {
        let Self::Finished(r) = self else { return 0 };
        match (&r.report.verdict, &r.report.trace) {
            (Verdict::LivenessViolated { lasso, .. }, _) => lasso.stem + lasso.cycle,
            (_, Some(t)) => t.json["trace"]
                .as_array()
                .map_or(0, |rows| rows.len() as u64),
            (_, None) => 0,
        }
    }

    pub(crate) fn simulation(&self) -> Option<&warpspec_interp::Simulation> {
        match self {
            Self::Settled(_) => None,
            Self::Finished(r) => r.simulation.as_ref(),
        }
    }
    pub(crate) fn alias(&self) -> Option<&warpspec_interp::AliasedTrace> {
        match self {
            Self::Settled(_) => None,
            Self::Finished(r) => r.finalized.alias.as_ref(),
        }
    }

    fn alias_warnings(&self) -> Vec<String> {
        use warpspec_interp::DisplayKind;
        let Some(alias) = self.alias() else {
            return Vec::new();
        };
        let reasons = [
            (DisplayKind::NonRecord, "is no record"),
            (DisplayKind::EvalError, "raised an evaluation error"),
        ];
        reasons
            .into_iter()
            .filter_map(|(kind, reason)| {
                let states = alias
                    .rows
                    .iter()
                    .enumerate()
                    .filter(|(_, row)| row.kind == kind)
                    .map(|(i, _)| (i + 1).to_string())
                    .collect::<Vec<_>>();
                if states.is_empty() {
                    return None;
                }
                let states = states.join(", ");
                Some(format!(
                    "ALIAS {} {reason} on states {states}. These states show their variables.",
                    alias.name
                ))
            })
            .collect()
    }

    pub(crate) fn verdict(&self) -> &Verdict {
        match self {
            Self::Settled(r) => &r.verdict,
            Self::Finished(r) => &r.report.verdict,
        }
    }

    pub(crate) fn events(&self) -> &[OutputEvent<Vec<String>>] {
        match self {
            Self::Settled(_) => &[],
            Self::Finished(r) => r.finalized.transcript.events(),
        }
    }

    pub(crate) fn post(&self) -> &Postconditions {
        match self {
            Self::Settled(_) => &Postconditions::NotRun,
            Self::Finished(r) => &r.finalized.postconditions,
        }
    }

    pub(crate) fn checks(&self) -> &[PostconditionOutcome] {
        match self.post() {
            Postconditions::Ran { outcomes } => outcomes,
            _ => &[],
        }
    }

    pub(crate) fn prints(&self) -> impl Iterator<Item = &Vec<String>> {
        let (before, replayed) = match self {
            Self::Settled(r) => (&r.prints, [].as_slice()),
            Self::Finished(r) => {
                let report = &r.report;
                let replayed = init_replay(&report.verdict, report.init_diagnostic.as_ref());
                (&report.prints, replayed)
            }
        };
        before
            .iter()
            .chain(replayed)
            .chain(self.events().iter().filter_map(printed))
            .chain(match self {
                Self::Settled(_) => [].iter(),
                Self::Finished(r) => r.report.liveness_prints.iter(),
            })
    }
}

/// What Init printed again after it raised, as TLC evaluates it a second time before it reports
/// the error. A pass that only places a failing check on an initial state repeats prints the
/// answer has, so those are published once
pub(crate) fn init_replay<'a>(
    verdict: &Verdict,
    diagnostic: Option<&'a InitDiagnostic>,
) -> &'a [Vec<String>] {
    let raised = matches!(
        verdict,
        Verdict::InitError {
            at: warpspec_interp::InitStep::Predicate,
            ..
        }
    );
    match diagnostic {
        Some(
            InitDiagnostic::Predicate { prints, .. } | InitDiagnostic::Evaluation { prints, .. },
        ) if raised => prints,
        Some(
            InitDiagnostic::Predicate { .. }
            | InitDiagnostic::Evaluation { .. }
            | InitDiagnostic::Fingerprint { .. },
        )
        | None => &[],
    }
}

fn printed(event: &OutputEvent<Vec<String>>) -> Option<&Vec<String>> {
    if let OutputEvent::Print(values) = event {
        Some(values)
    } else {
        None
    }
}

pub(crate) struct Resolved<'a> {
    pub(crate) answer: &'a Answer,
    pub(crate) code: u8,
    pub(crate) message: String,
    pub(crate) stats: Option<Stats>,
    pub(crate) warnings: Vec<String>,
    /// How far a trace prints only what each step changed, none for whole states
    pub(crate) diff: Option<Diff>,
    result: AnswerKind,
    disposition: Publication<'a>,
}

/// Which states TLC's `-difftrace` prints with only the variables that changed
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Diff {
    /// Each one after the first
    Rest,
    /// Each one between the first and the last, which its breadth-first checker prints whole
    Between,
}

impl Diff {
    /// How TLC diffs the trace of `verdict`: its liveness printer and its depth-first checker
    /// diff the last state too, and the depth-first checker prints a deadlock's or an error's
    /// states whole
    fn of(verdict: &Verdict, dfid: bool) -> Option<Self> {
        let liveness = matches!(
            verdict,
            Verdict::LivenessViolated { .. }
                | Verdict::PropertyViolated {
                    kind: PropertyKind::SafetyTemporal,
                    ..
                }
        );
        match dfid {
            true if matches!(verdict, Verdict::Deadlock | Verdict::NextError { .. }) => None,
            false if !liveness => Some(Self::Between),
            _ => Some(Self::Rest),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum AnswerKind {
    Passed,
    Violation,
    Deadlock,
    Error,
}

impl AnswerKind {
    fn as_wire(&self) -> &'static str {
        match self {
            Self::Passed => "ok",
            Self::Violation => "violation",
            Self::Deadlock => "deadlock",
            Self::Error => "error",
        }
    }
}

enum Publication<'a> {
    Primary,
    Postcondition(&'a PostconditionOutcome),
    Resolution(String),
}

fn warnings(messages: &CheckMessages) -> Vec<String> {
    crate::pcal::check_stale_files(&messages.modules)
        .into_iter()
        .map(|(_, _, message)| message)
        .collect()
}

fn closing_stats(
    verdict: &Verdict,
    failure: Option<TraceFailure>,
    mut stats: Stats,
) -> Option<Stats> {
    use warpspec_interp::{InitStep, InitTotals, InvariantErrorAt};
    let totals = match verdict {
        // TLC prints no closing totals for a violation on an initial state
        Verdict::Violated { .. }
            if failure == Some(TraceFailure::Invariant(InvariantSite::InitialState)) =>
        {
            return None;
        }
        Verdict::NoNextAction
        | Verdict::PropertyViolated {
            kind: PropertyKind::Initial,
            ..
        } => return None,
        Verdict::InitError {
            at: InitStep::Incomplete | InitStep::Unprintable,
            ..
        } => return None,
        Verdict::InitError {
            at: InitStep::State(t),
            ..
        }
        | Verdict::InvariantError {
            at: InvariantErrorAt::Initial(t),
            ..
        }
        | Verdict::InitPropertyError { totals: t, .. }
        | Verdict::InitTemporalError { totals: t, .. } => *t,
        Verdict::Continued(items) => {
            use warpspec_interp::{ContinueKind as K, ContinueRaise};
            match &super::continued::primary(items)?.kind {
                K::InvariantError {
                    at: ContinueRaise::Initial(t),
                    ..
                }
                | K::InitError { totals: t, .. } => *t,
                K::InitIncomplete { .. } => return None,
                K::Invariant(_)
                | K::InvariantError {
                    at: ContinueRaise::Kept { .. } | ContinueRaise::Pruned(_),
                    ..
                }
                | K::NextError { .. }
                | K::Deadlock => InitTotals::SoFar,
            }
        }
        _ => InitTotals::SoFar,
    };
    match totals {
        InitTotals::Unknown => return None,
        InitTotals::Replayed(n) => stats.generated = n,
        InitTotals::SoFar => {}
    }
    Some(stats)
}

/// Check the whole display schedule before publishing rows or committing any writes
fn prepare_trace(result: &mut FinalReport, json: bool) -> Result<(), Stop> {
    let scheduled = result
        .finalized
        .transcript
        .events()
        .iter()
        .filter(|e| matches!(e, OutputEvent::Row))
        .count();
    prepare_rows(
        &mut result.report.verdict,
        result.report.trace.as_mut(),
        result.finalized.alias.as_ref(),
        scheduled,
        json,
    )
}

fn has_counterexample(verdict: &Verdict) -> bool {
    matches!(
        verdict,
        Verdict::Violated { .. }
            | Verdict::PropertyViolated { .. }
            | Verdict::Deadlock
            | Verdict::LivenessViolated { .. }
    )
}

/// Whether TLC found no successor as it rebuilt the trace's last step, so that it prints only
/// the states before it while the report keeps the whole path the search found
fn lacks_final_step(trace: &Trace) -> bool {
    use RecoveryFailureKind::{NullSuccessor, RecoveredNull};
    trace.recovery.as_ref().is_some_and(|recovery| {
        matches!(
            recovery.decided.outcome(),
            TraceRecoveryOutcome::FailedLikeTlc(failure)
                if failure.phase() == RecoveryPhase::FinalActionRebuild
                    && matches!(failure.kind(), NullSuccessor | RecoveredNull)
        )
    })
}

/// Checks that each state has the row TLC prints for it, and gives the JSON states their ALIAS.
/// A state TLC does not print has no ALIAS, so it keeps its variables and no `unaliased`
fn prepare_rows(
    verdict: &mut Verdict,
    trace: Option<&mut Trace>,
    alias: Option<&warpspec_interp::AliasedTrace>,
    scheduled: usize,
    json: bool,
) -> Result<(), Stop> {
    // initial evaluation diagnostics can carry a partial assignment without a state event
    if scheduled == 0 && alias.is_none() && !has_counterexample(verdict) {
        return Ok(());
    }
    let invalid = || Stop::Fault("trace states and display schedule disagree".into());
    let rows = alias.map(|a| a.checked_rows(scheduled)).transpose()?;
    if let Verdict::LivenessViolated { lasso, .. } = verdict {
        let stem = lasso.json["stem"].as_array().ok_or_else(invalid)?.len();
        let cycle = lasso.json["cycle"].as_array().ok_or_else(invalid)?.len();
        if stem as u64 != lasso.stem
            || cycle as u64 != lasso.cycle
            || cycle == 0
            || scheduled != stem + cycle
        {
            return Err(invalid());
        }
        if json && let Some(rows) = rows {
            let (first, second) = rows.split_at(stem);
            replace_rows(&mut lasso.json["stem"], first)?;
            replace_rows(&mut lasso.json["cycle"], second)?;
        }
    } else {
        let trace = trace.ok_or_else(invalid)?;
        let unrebuilt = lacks_final_step(trace);
        let states = &mut trace.json["trace"];
        let found = states.as_array().ok_or_else(invalid)?.len();
        if scheduled != found && !(unrebuilt && scheduled < found) {
            return Err(invalid());
        }
        if json && let Some(rows) = rows {
            replace_rows(states, rows)?;
        }
    }
    Ok(())
}

fn replace_rows(states: &mut Value, rows: &[warpspec_interp::DisplayRow]) -> Result<(), Stop> {
    let invalid = || Stop::Fault("invalid ALIAS state".into());
    for (state, row) in states
        .as_array_mut()
        .ok_or_else(invalid)?
        .iter_mut()
        .zip(rows)
    {
        let fields = state.as_object_mut().ok_or_else(invalid)?;
        let mut raw = serde_json::Map::new();
        for (key, shown) in [("vars", &row.shown.vars), ("tla", &row.shown.tla)] {
            let original = fields.get_mut(key).ok_or_else(invalid)?;
            raw.insert(key.into(), std::mem::replace(original, shown.clone()));
        }
        fields.insert("unaliased".into(), Value::Object(raw));
    }
    Ok(())
}

/// What a verdict gives the report: an answer TLC's exit is known for, or a stop with no
/// answer where it is not
#[derive(Debug, PartialEq, Eq)]
pub(super) enum VerdictOutcome {
    Answered {
        code: u8,
        result: AnswerKind,
        message: String,
    },
    /// Why the verdict cannot be published
    Stopped(String),
}

impl VerdictOutcome {
    pub(super) fn answered(code: u8, result: AnswerKind, message: impl Into<String>) -> Self {
        Self::Answered {
            code,
            result,
            message: message.into(),
        }
    }

    /// An error with the exit TLC gives it, or a stop where that exit is unknown
    pub(super) fn error(code: Option<u8>, message: String) -> Self {
        match code {
            Some(code) => Self::answered(code, AnswerKind::Error, message),
            None => Self::Stopped(message),
        }
    }
}

fn outcome(
    v: &Verdict,
    mode: CheckMode,
    policy: Option<warpspec_abi::check_order::ContinueExitPolicy>,
) -> VerdictOutcome {
    use VerdictOutcome as O;
    match v {
        Verdict::NoNextAction => O::answered(
            75,
            AnswerKind::Error,
            "No next state actions defined to generate successor states from.",
        ),
        Verdict::Passed => O::answered(0, AnswerKind::Passed, "No error has been found."),
        Verdict::Violated { invariant } => O::answered(
            12,
            AnswerKind::Violation,
            format!("Invariant {invariant} is violated."),
        ),
        Verdict::Deadlock => O::answered(11, AnswerKind::Deadlock, "Deadlock reached."),
        Verdict::PropertyViolated { kind, property } => O::answered(
            if *kind == PropertyKind::SafetyTemporal {
                12
            } else {
                13
            },
            AnswerKind::Violation,
            property.clone(),
        ),
        Verdict::LivenessViolated { property, .. } => {
            O::answered(13, AnswerKind::Violation, property.clone())
        }
        Verdict::NextError {
            cause: warpspec_interp::NextCause::Incomplete,
            message,
            ..
        } => O::error(Some(75), message.to_string()),
        Verdict::NextError {
            cause,
            message,
            keep_call_stack,
            ..
        }
        | Verdict::ActionPropertyError {
            cause,
            message,
            keep_call_stack,
            ..
        } => {
            use warpspec_abi::check_order::DoNextError;
            let site = if matches!(v, Verdict::NextError { .. }) {
                DoNextError::Next
            } else {
                DoNextError::ActionProperty
            };
            O::error(
                site.repeated_exit(mode, *keep_call_stack, cause.raised()),
                message.to_string(),
            )
        }
        Verdict::Assumption { message, .. } => {
            O::answered(10, AnswerKind::Error, message.to_string())
        }
        Verdict::SpecError { message, .. } => {
            O::answered(255, AnswerKind::Error, message.to_string())
        }
        Verdict::InvariantError { at, message, .. } => {
            use warpspec_abi::check_order::later_invariant_error_exit;
            use warpspec_interp::InvariantErrorAt;
            let code = match at {
                InvariantErrorAt::Initial(_) => Some(75),
                InvariantErrorAt::Successor(replay) => {
                    later_invariant_error_exit(mode, None, *replay)
                }
            };
            O::error(code, message.to_string())
        }
        Verdict::InitError {
            at: warpspec_interp::InitStep::Incomplete | warpspec_interp::InitStep::Unprintable,
            message,
        } => O::answered(255, AnswerKind::Error, message.to_string()),
        Verdict::InitTemporalError { error, .. } => O::answered(
            if matches!(error, TlcError::Undefined(_)) {
                151
            } else {
                255
            },
            AnswerKind::Error,
            error.to_string(),
        ),
        Verdict::InitError { message, .. } | Verdict::InitPropertyError { message, .. } => {
            O::answered(75, AnswerKind::Error, message.to_string())
        }
        Verdict::TemporalError { failure, .. } => {
            O::answered(255, AnswerKind::Error, failure.to_string())
        }
        Verdict::LivenessError { error, .. } => O::answered(
            if matches!(error, TlcError::Assert(_)) {
                14
            } else {
                255
            },
            AnswerKind::Error,
            error.to_string(),
        ),
        Verdict::Continued(items) => match policy {
            Some(policy) => super::continued::outcome(items, policy),
            None => O::Stopped("unexpected continued search".into()),
        },
    }
}

pub(super) fn stats(s: &Stats) -> Value {
    let init = s.init.unwrap_or(warpspec_interp::InitCount {
        generated: s.generated,
        distinct: s.distinct,
    });
    let rate = |n: u64| (s.seconds > 0.).then_some(n as f64 / s.seconds);
    json!({"generated":s.generated,"distinct":s.distinct,"depth":s.depth,"queue":s.queue,
        "init":init.distinct,"init_generated":init.generated,"widest_level":s.widest_level,
        "seconds":s.seconds,"distinct_per_s":rate(s.distinct),"generated_per_s":rate(s.generated)})
}

fn error(v: &Verdict, message: &str) -> Value {
    use warpspec_interp::{CheckError, NextCause};
    use warpspec_trace::gen_meta::IntError;
    use warpspec_value::ArithmeticFault;
    let mut e = json!({"invariant":null,"message":message,"hint":null});
    let kind = match v {
        Verdict::NoNextAction => "no_next_action",
        Verdict::Assumption { .. } => "assumption",
        Verdict::SpecError { .. } => "spec_evaluation",
        Verdict::InitError { .. } => "init_evaluation",
        Verdict::InvariantError { invariant, .. } => {
            e["invariant"] = json!(invariant);
            "evaluation"
        }
        Verdict::LivenessError { atom, error, .. } => {
            e["atom"] = json!(atom);
            if matches!(error, TlcError::Assert(_)) {
                "liveness_assert"
            } else {
                "liveness_evaluation"
            }
        }
        Verdict::InitTemporalError { atom, .. } => {
            e["invariant"] = json!(atom);
            "temporal_evaluation"
        }
        Verdict::TemporalError { property, .. } => {
            e["property"] = json!(property);
            "temporal_evaluation"
        }
        Verdict::InitPropertyError { atom, .. } => {
            e["property"] = json!(atom);
            "property_evaluation"
        }
        Verdict::ActionPropertyError {
            cause, property, ..
        } => {
            e["property"] = json!(property);
            if cause.raised() == warpspec_abi::RaisedKind::Assert {
                "action_property_assert"
            } else {
                "action_property_evaluation"
            }
        }
        Verdict::NextError {
            action,
            cause,
            message,
            ..
        } => {
            e["action"] = json!(action);
            if let CheckError::Raised(TlcError::Overflow(detail)) = message {
                e["site"] = json!("next");
                if let Some(IntError::Overflow { computing }) = IntError::parse(detail) {
                    e["computing"] = json!(computing);
                }
            }
            match cause {
                NextCause::Assert | NextCause::ConstraintAssert(_) => "assert",
                NextCause::Composed => "composed_evaluation",
                NextCause::Incomplete => "incomplete_successor",
                NextCause::Overflow | NextCause::ConstraintOverflow(_) => "int_overflow",
                NextCause::Module | NextCause::ConstraintModule(_)
                    if matches!(
                        message,
                        CheckError::Raised(TlcError::Arithmetic(ArithmeticFault::InvalidPower, _))
                    ) =>
                {
                    e["site"] = json!("next");
                    "int_error"
                }
                NextCause::Eval
                | NextCause::Module
                | NextCause::ConstraintNotBoolean(_)
                | NextCause::ConstraintEval(_)
                | NextCause::ConstraintModule(_) => "next_evaluation",
            }
        }
        Verdict::Passed
        | Verdict::Violated { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::Continued(_) => unreachable!(),
    };
    e["kind"] = json!(kind);
    e
}

fn resolution(name: &str, failure: warpspec_abi::finalization::ResolutionFailure) -> String {
    let (before, after) = failure.message_parts(FinalizerField::Postcondition);
    format!("{before}{name}{after}")
}

fn check_name(kind: CheckKind) -> &'static str {
    match kind {
        CheckKind::TraceDump => "trace_dump",
        CheckKind::Possible => "possible",
        CheckKind::Postcondition => "postcondition",
    }
}

/// What a check that startup settled would report, for a run that has no answer of its own to give
pub(super) fn settled_message(verdict: &Verdict, mode: CheckMode) -> String {
    match verdict {
        Verdict::PropertyViolated { property, .. } | Verdict::LivenessViolated { property, .. } => {
            format!("property {property} is violated")
        }
        _ => match outcome(verdict, mode, None) {
            VerdictOutcome::Answered { message, .. } | VerdictOutcome::Stopped(message) => message,
        },
    }
}

impl Answer {
    fn resolve(&self, output: &Output) -> Result<Resolved<'_>, String> {
        let (mut code, mut result, message) =
            match outcome(self.verdict(), output.check_mode(), output.continued) {
                VerdictOutcome::Answered {
                    code,
                    result,
                    message,
                } => (code, result, message),
                VerdictOutcome::Stopped(why) => return Err(why),
            };
        if self.simulation().is_some() {
            code = super::simulate::exit(self.verdict(), code);
        }
        let mut disposition = Publication::Primary;
        match self.post() {
            Postconditions::NotRun | Postconditions::None => {}
            Postconditions::OverIncompleteInit => {
                return Err("postcondition over incomplete Init".into());
            }
            Postconditions::Unresolved {
                name,
                failure,
                disposition: action,
            } => match action {
                Disposition::Swallow => {}
                Disposition::Exit1 => return Err(resolution(name, *failure)),
                Disposition::Exit151 | Disposition::Exit255 => {
                    code = if *action == Disposition::Exit151 {
                        151
                    } else {
                        255
                    };
                    result = AnswerKind::Error;
                    disposition = Publication::Resolution(resolution(name, *failure));
                }
            },
            Postconditions::Ran { outcomes } => {
                if let Some(check) = outcomes.last() {
                    match &check.held {
                        PostconditionHeld::Refused(_)
                            if self.simulation().is_some() && code != 0 => {}
                        PostconditionHeld::Refused(why) => return Err(why.clone()),
                        PostconditionHeld::False | PostconditionHeld::Failed { .. }
                            if matches!(self.verdict(), Verdict::Passed) =>
                        {
                            code = 10;
                            result = AnswerKind::Violation;
                            disposition = Publication::Postcondition(check);
                        }
                        PostconditionHeld::True
                        | PostconditionHeld::False
                        | PostconditionHeld::Failed { .. } => {}
                    }
                }
            }
        }
        let (stats, messages) = match self {
            // a successful run without a behavior has TLC's zero totals
            Answer::Settled(r) => (
                matches!(r.verdict, Verdict::Passed).then(Stats::default),
                &r.messages,
            ),
            Answer::Finished(r) if r.simulation.is_some() => (None, &r.report.messages),
            Answer::Finished(r) => (
                closing_stats(
                    self.verdict(),
                    r.report.trace.as_ref().and_then(Trace::failure),
                    r.report.stats.clone(),
                ),
                &r.report.messages,
            ),
        };
        Ok(Resolved {
            answer: self,
            code,
            result,
            message,
            disposition,
            stats,
            warnings: warnings(messages),
            diff: None,
        })
    }

    fn post_json(&self) -> Option<Value> {
        let error = match self.post() {
            Postconditions::NotRun | Postconditions::None => return None,
            Postconditions::Unresolved { name, failure, .. } => Some(resolution(name, *failure)),
            Postconditions::OverIncompleteInit => {
                Some("postcondition over incomplete Init".to_owned())
            }
            Postconditions::Ran { .. } => self.post().refusal().map(str::to_owned),
        };
        let checked: Vec<_> = self.checks().iter().map(|p| {
            let (held, detail) = match &p.held {
                PostconditionHeld::True => ("true", None),
                PostconditionHeld::False => ("false", None),
                PostconditionHeld::Failed {message,..} => ("failed", Some(message.to_string())),
                PostconditionHeld::Refused(why) => ("refused", Some(why.clone())),
            };
            json!({"name":p.name,"location":p.at,"kind":check_name(p.kind),"outcome":held,"message":detail})
        }).collect();
        let prints = self
            .events()
            .iter()
            .skip_while(|e| !matches!(e, OutputEvent::Checking))
            .filter_map(printed);
        Some(json!({"checked":checked,"printed":lines(prints),"error":error}))
    }

    pub(super) fn settle(
        mut self,
        output: &Output,
        startup: Vec<Vec<String>>,
        effects: &super::CheckEffects,
        state_dump: Option<Staged>,
    ) -> ExitCode {
        if let Self::Finished(report) = &mut self
            && let Err(error) = prepare_trace(report, output.json && !output.no_trace)
        {
            return stop::show(output, error, startup, None);
        }
        let writes = match &mut self {
            Self::Settled(_) => None,
            Self::Finished(r) => Some((
                std::mem::take(&mut r.report.pending_writes),
                r.simulation
                    .as_mut()
                    .map(|s| std::mem::take(&mut s.files))
                    .unwrap_or_default(),
            )),
        };
        // TLC reports a counterexample file it cannot write as a failed POSTCONDITION, which
        // only its own message stream shows
        if output.tlc.is_none()
            && let Some(file) = self
                .checks()
                .iter()
                .find(|p| p.kind == CheckKind::TraceDump)
        {
            let why = match &file.held {
                PostconditionHeld::Failed { message } => message.to_string(),
                _ => "its TLA+ module could not be written".into(),
            };
            let why = why.lines().last().unwrap_or_default();
            return stop::fault(
                output,
                format!("cannot write the counterexample: {why}"),
                &startup,
            );
        }
        let mut resolved = match self.resolve(output) {
            Ok(a) => a,
            Err(why) => {
                return stop::show(
                    output,
                    Stop::Unsupported(why),
                    startup,
                    if output.json { self.post_json() } else { None },
                );
            }
        };
        if output.diff_trace {
            resolved.diff = Diff::of(self.verdict(), output.dfid.is_some());
        }
        let transcript = match output
            .tlc
            .as_ref()
            .map(|tlc| tlc.prepare(&resolved))
            .transpose()
        {
            Ok(transcript) => transcript,
            Err(error) => return stop::fault(output, error, &startup),
        };
        let display = output.trace_display(self.trace_states());
        let trace = if output.tlc.is_none()
            && !output.json
            && display == TraceDisplay::Shown
            && (self.alias().is_some()
                || has_counterexample(self.verdict())
                || self.simulation().is_some())
        {
            match crate::tlc::tool::check_trace(&resolved) {
                Ok(emit) => Some(emit),
                Err(error) => return stop::fault(output, error, &startup),
            }
        } else {
            None
        };
        let commit = || match writes {
            Some((writes, files)) => effects.commit(writes, files).map_err(|e| {
                std::io::Error::other(format!("cannot commit the check's writes: {e}"))
            }),
            None => Ok(()),
        };
        let finish = || match &transcript {
            Some(t) => t.commit_user(commit),
            None => commit(),
        };
        let dump = match self.commit_dump(state_dump, finish) {
            Ok(dump) => dump,
            Err(error) => return stop::fault(output, error.to_string(), &startup),
        };
        if let Some(transcript) = transcript {
            return transcript.emit();
        }
        if !output.json
            && let Some(sim) = self.simulation()
        {
            super::simulate::text(output, sim, resolved.code);
        }
        let diagnostics = Diagnostics {
            coverage: self.coverage(),
            dump,
            traces: match &self {
                Self::Settled(_) => &[],
                Self::Finished(r) => &r.finalized.trace_dumps,
            },
        };
        if let Some(emit) = trace {
            for warning in self.alias_warnings() {
                println!("Warning: {warning}");
            }
            emit();
            diagnostics.text();
        } else if output.json {
            let mut out = resolved.json(output);
            diagnostics.json(&mut out);
            println!("{out}");
        } else {
            resolved.text(output);
            diagnostics.text();
        }
        ExitCode::from(resolved.code)
    }

    /// Each action's counts, when the check was asked for them and searched
    pub(crate) fn coverage(&self) -> Option<&warpspec_interp::CoverageReport> {
        match self {
            Self::Settled(_) => None,
            Self::Finished(r) => r.report.coverage.as_ref(),
        }
    }

    /// Puts the finished state dump at its destination, empty where the check ended before
    /// its search
    fn commit_dump(
        &self,
        staged: Option<Staged>,
        finish: impl FnOnce() -> std::io::Result<()>,
    ) -> std::io::Result<Option<WrittenDump>> {
        use warpspec_interp::{DumpFormat, DumpReport};
        let Some(staged) = staged else {
            finish()?;
            return Ok(None);
        };
        let format = staged.dump.format;
        let holds = match self {
            Self::Finished(r) => r.report.dump.ok_or_else(|| {
                std::io::Error::other("the search that answered the check wrote none")
            })?,
            Self::Settled(_) => {
                staged.empty()?;
                match format {
                    DumpFormat::Dot { .. } => DumpReport::Dot { nodes: 0, edges: 0 },
                    DumpFormat::States => DumpReport::States { states: 0 },
                }
            }
        };
        let path = staged.dump.path.clone();
        staged.commit(finish)?;
        Ok(Some(WrittenDump {
            path,
            format,
            holds,
        }))
    }
}

impl Resolved<'_> {
    pub(crate) fn resolution_error(&self) -> Option<&str> {
        if let Publication::Resolution(why) = &self.disposition {
            Some(why)
        } else {
            None
        }
    }

    fn json(&self, output: &Output) -> Value {
        let a = self.answer;
        let mut out = output.envelope(self.result.as_wire(), self.code, a.prints());
        if let Answer::Finished(r) = a
            && let Some(sym) = &r.report.under_symmetry
        {
            out["symmetry_liveness"] =
                json!({"mode":"unreduced", "sound":true, "tableau_properties":sym.tableau});
        }
        out["cache"] = output.cache_entry();
        if let Some(sim) = a.simulation() {
            super::simulate::attach(&mut out, sim);
        }
        let setup = match a {
            Answer::Settled(r) => &r.notes,
            Answer::Finished(r) => &r.report.notes,
        };
        out["notes"].as_array_mut().unwrap().extend(
            setup
                .iter()
                .chain(&self.warnings)
                .cloned()
                .map(Value::String),
        );
        if let Some(post) = a.post_json() {
            out["postcondition"] = post;
        }
        if let Some(alias) = a.alias() {
            out["alias"] = json!({"name":alias.name,"error":null,"warnings":a.alias_warnings()});
        }
        let v = a.verdict();
        if let Some(s) = &self.stats {
            out["timings"]["search_s"] = json!(s.seconds);
        }
        match &self.disposition {
            Publication::Resolution(why) => {
                out["error"] =
                    json!({"kind":"spec_evaluation","message":why,"invariant":null,"hint":null});
            }
            Publication::Postcondition(check) => {
                out["violation"] = json!({"kind":check_name(check.kind),"property":check.name});
            }
            Publication::Primary => {}
        }
        if let Some(s) = &self.stats {
            totals::write(&mut out, output, v, s);
            if let Some(dfid) = output.dfid {
                out["stats"]["dfid"] = dfid.json(self, s);
            }
        }
        if let Verdict::Continued(items) = v {
            super::continued::json(&mut out, items, output, &self.message, Search::of(v));
            return out;
        }
        let display = output.trace_display(a.trace_states());
        if let Some(why) = display.omitted() {
            out["notes"]
                .as_array_mut()
                .unwrap()
                .push(json!(format!("no counterexample trace: {why}")));
        }
        if output.continued.is_some() && matches!(v, Verdict::Passed) {
            out["violations"] = json!([]);
        }
        if !matches!(self.disposition, Publication::Postcondition(_)) {
            if self.result == AnswerKind::Error && matches!(self.disposition, Publication::Primary)
            {
                out["error"] = error(v, &self.message);
            }
            if let Verdict::Violated { invariant } = v {
                out["violation"] = json!({"property":invariant});
            }
            if let Verdict::PropertyViolated { kind, property } = v {
                out["violation"] = json!({"kind":kind.name(),"property":property});
            }
            // TLC's second pass over Init reports a false check past the atom's error
            if let Verdict::InitTemporalError {
                reported: Some(check),
                ..
            } = v
            {
                out["violation"] = match check {
                    InitReported::Invariant(name) => json!({"property":name}),
                    InitReported::Property(name) => {
                        json!({"kind":PropertyKind::Initial.name(),"property":name})
                    }
                };
            }
            if let Verdict::LivenessViolated { property, lasso } = v {
                out["violation"] = json!({"kind":"temporal","property":property,"lasso":{"stem":lasso.stem,"cycle":lasso.cycle}});
                if display == TraceDisplay::Shown {
                    out["lasso_trace"] = lasso.json.clone();
                }
            }
        }
        if let Answer::Finished(r) = a
            && let Some(t) = &r.report.trace
        {
            if display == TraceDisplay::Shown {
                out["trace"] = t.json["trace"].clone();
            }
            // what TLC printed is part of the answer whether or not the trace is shown
            if let Some(met) = rebuild_error(t) {
                out["trace_rebuild"] = json!(met);
            }
        }
        out
    }

    fn text(&self, output: &Output) {
        let a = self.answer;
        for p in a.prints() {
            println!("{}", warpspec_interp::print_text(p));
        }
        if output.dfid.is_some() && !output.quiet {
            println!("Running depth-first search on the CPU (1 thread).");
        }
        if let Verdict::Continued(items) = a.verdict() {
            super::continued::text(items, output, Search::of(a.verdict()));
        } else if (output.dfid.is_none() && matches!(self.disposition, Publication::Primary))
            || !matches!(a.verdict(), Verdict::Passed)
        {
            println!("{}", self.message);
        }
        let display = output.trace_display(a.trace_states());
        if let Some(why) = display.omitted() {
            println!("No counterexample trace: {why}.");
        } else if display == TraceDisplay::Shown
            && let Answer::Finished(r) = a
        {
            if let Verdict::LivenessViolated { lasso, .. } = a.verdict() {
                println!("{}", lasso.text);
            }
            if let Some(t) = &r.report.trace {
                println!("{}", t.text);
            }
        }
        if let Some(why) = self.resolution_error() {
            println!("{why}");
        }
        for p in a.checks() {
            match &p.held {
                PostconditionHeld::True | PostconditionHeld::Refused(_) => {}
                PostconditionHeld::False => println!("{}", false_check(p)),
                PostconditionHeld::Failed { message, .. } => println!(
                    "Evaluating postcondition {} at {} failed.\n{message}",
                    p.name, p.at
                ),
            }
        }
        if let Some(s) = &self.stats {
            if let Some(dfid) = output.dfid {
                return dfid.totals(self, s);
            }
            println!(
                "{} states generated, {} distinct states found, {} states left on queue.",
                s.generated, s.distinct, s.queue
            );
            if output.continued.is_some() {
                println!(
                    "The depth of the complete state graph search is {}.",
                    s.depth
                );
            }
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_abi::check_order::KeepCallStack;
    use warpspec_interp::CheckError;
    use warpspec_interp::{InitStep, InitTotals, InvariantErrorAt, NextCause, TableauError};

    #[test]
    fn trace_and_alias_must_cover_the_same_schedule() {
        use warpspec_interp::{AliasedTrace, DisplayKind, DisplayRow, Lasso, ShownState};
        let row = |n: u32| DisplayRow {
            kind: DisplayKind::Record,
            shown: ShownState {
                text: format!("count = {n}"),
                vars: json!({"count":n}),
                tla: json!({"count":n.to_string()}),
            },
        };
        let alias = AliasedTrace {
            name: "Show".into(),
            rows: vec![row(3), row(4)],
        };
        let raw = json!({"vars":{"x":0},"tla":{"x":"0"}});
        for n in [1, 3] {
            let mut trace = Trace {
                recovery: None,
                text: "raw".into(),
                json: json!({"trace":vec![raw.clone();n]}),
            };
            let original = trace.clone();
            for display in [None, Some(&alias)] {
                assert!(matches!(
                    prepare_rows(&mut Verdict::Deadlock, Some(&mut trace), display, 2, true),
                    Err(Stop::Fault(_))
                ));
                assert_eq!(trace, original);
            }
            assert!(matches!(
                prepare_rows(
                    &mut Verdict::Deadlock,
                    Some(&mut trace),
                    Some(&alias),
                    n,
                    true
                ),
                Err(Stop::Fault(_))
            ));
            assert_eq!(trace, original);
        }
        let mut v = Verdict::LivenessViolated {
            property: "Live".into(),
            lasso: Lasso {
                stem: 1,
                cycle: 1,
                text: "raw".into(),
                json: json!({"stem":[raw],"cycle":[raw],"back_to":{"state":2,"action":"Stuttering"}}),
            },
        };
        prepare_rows(&mut v, None, Some(&alias), 2, true).unwrap();
        let Verdict::LivenessViolated { lasso, .. } = v else {
            panic!()
        };
        assert_eq!(lasso.json["stem"][0]["vars"], json!({"count":3}));
        assert_eq!(lasso.json["cycle"][0]["vars"], json!({"count":4}));
        assert_eq!(lasso.json["cycle"][0]["unaliased"], raw);
    }

    /// The recovery of a trace to a failing successor of an initial state, whose last step TLC
    /// rebuilds as `first` and its worker as `worker`
    fn rebuilt(
        first: RecoveryFailureKind,
        worker: warpspec_abi::trace_recovery::StepEvidence,
    ) -> warpspec_interp::RecoveredTrace {
        use warpspec_abi::trace_recovery::{
            EffectEvidence, ExpandedState, PassEvidence, PathEvidence, RecoveryContext,
            RecoveryObservation, SpecFeatures, StateSource, StepEvidence, StorageMode,
            TraceDisplayPolicy, decide_recovery, plan_trace_recovery,
        };
        let plan = plan_trace_recovery(&RecoveryContext {
            mode: CheckMode::Bfs,
            storage: StorageMode::Exact,
            engine_states: StateSource::HeldState,
            features: SpecFeatures::default(),
            failure: TraceFailure::Invariant(InvariantSite::Successor(ExpandedState::Initial)),
            display: TraceDisplayPolicy::Full,
        });
        let last = |final_step| PassEvidence {
            final_step,
            ..PassEvidence::NOT_REQUIRED
        };
        let seen = RecoveryObservation {
            path: PathEvidence::SearchStates,
            effects: EffectEvidence::ReplayedAsTlc,
            first: last(StepEvidence::FailsLikeTlc(first)),
            second: PassEvidence::NOT_REQUIRED,
        };
        let decided = decide_recovery(&plan, seen);
        warpspec_interp::RecoveredTrace {
            decided: decided.with_worker(last(worker)).unwrap_or(decided),
            rebuild_error: None,
        }
    }

    #[test]
    fn a_step_tlc_cannot_rebuild_stays_in_the_json_trace() {
        use warpspec_abi::RaisedKind;
        use warpspec_abi::trace_recovery::StepEvidence::{Clean, FailsLikeTlc};
        use warpspec_interp::{AliasedTrace, DisplayKind, DisplayRow, ShownState};
        let state = |x: u32| json!({"vars":{"x":x},"tla":{"x":x.to_string()}});
        let missed = RecoveryFailureKind::NullSuccessor;
        let raised = RecoveryFailureKind::EvalFault(RaisedKind::Module);
        for (first, worker, name, kept) in [
            (missed, FailsLikeTlc(missed), "null_successor", true),
            (missed, Clean, "recovered_null", true),
            (raised, Clean, RaisedKind::Module.as_wire(), false),
        ] {
            let mut trace = Trace {
                recovery: Some(rebuilt(first, worker)),
                text: "raw".into(),
                json: json!({"trace":[state(0), state(1)]}),
            };
            assert_eq!(rebuild_error(&trace), Some(name));
            let original = trace.clone();
            let mut rows = |alias, scheduled| {
                let done = prepare_rows(
                    &mut Verdict::Deadlock,
                    Some(&mut trace),
                    alias,
                    scheduled,
                    true,
                );
                (done.is_ok(), trace.json.clone())
            };
            assert_eq!(rows(None, 1), (kept, original.json.clone()), "{name}");
            assert_eq!(rows(None, 2), (true, original.json.clone()), "{name}");
            assert_eq!(rows(None, 3), (false, original.json.clone()), "{name}");
            // the state TLC does not print keeps its own variables
            let alias = AliasedTrace {
                name: "Show".into(),
                rows: vec![DisplayRow {
                    kind: DisplayKind::Record,
                    shown: ShownState {
                        text: "count = 3".into(),
                        vars: json!({"count":3}),
                        tla: json!({"count":"3"}),
                    },
                }],
            };
            let (done, shown) = rows(Some(&alias), 1);
            assert_eq!(done, kept, "{name}");
            if kept {
                assert_eq!(shown["trace"][0]["vars"], json!({"count":3}), "{name}");
                assert_eq!(shown["trace"][0]["unaliased"], state(0), "{name}");
                assert_eq!(shown["trace"][1], state(1), "{name}");
            } else {
                assert_eq!(shown, original.json, "{name}");
            }
        }
    }

    /// The exit a verdict answers with, which every verdict here has
    fn exit(v: &Verdict) -> u8 {
        match outcome(v, CheckMode::Bfs, None) {
            VerdictOutcome::Answered { code, .. } => code,
            VerdictOutcome::Stopped(why) => panic!("stopped: {why}"),
        }
    }

    #[test]
    fn error_exits_follow_the_replay_schedule() {
        for (stack, next, action) in [
            (KeepCallStack::Kept, 75, 75),
            (KeepCallStack::Cleared, 255, 13),
        ] {
            assert_eq!(
                exit(&Verdict::NextError {
                    action: None,
                    message: CheckError::Raised(TlcError::Eval("bad".into())),
                    cause: NextCause::Eval,
                    keep_call_stack: stack,
                    then_deadlocked: false
                }),
                next
            );
            assert_eq!(
                exit(&Verdict::ActionPropertyError {
                    property: "P".into(),
                    message: CheckError::Raised(TlcError::Eval("bad".into())),
                    cause: NextCause::Eval,
                    keep_call_stack: stack
                }),
                action
            );
        }
        assert_eq!(
            exit(&Verdict::SpecError {
                message: "bad".into()
            }),
            255
        );
        assert_eq!(
            exit(&Verdict::TemporalError {
                property: "P".into(),
                failure: TableauError::ActionForm
            }),
            255
        );
        for (error, code) in [
            (TlcError::Assert("assert".into()), 14),
            (TlcError::Eval("eval".into()), 255),
        ] {
            assert_eq!(
                exit(&Verdict::LivenessError {
                    atom: "P".into(),
                    error,
                    stacked: true
                }),
                code
            );
        }
        for (error, code) in [
            (TlcError::Undefined("bad".into()), 151),
            (TlcError::Eval("bad".into()), 255),
        ] {
            let v = Verdict::InitTemporalError {
                atom: "P".into(),
                error,
                reported: None,
                totals: InitTotals::Replayed(7),
            };
            assert_eq!(exit(&v), code);
            assert_eq!(
                closing_stats(&v, None, Stats::default()).unwrap().generated,
                7
            );
        }
    }

    #[test]
    fn a_verdict_without_a_known_exit_stops_with_no_answer() {
        use warpspec_abi::check_order::ReplayCheck;
        // an undefined name TLC's replay raised has no exit any run has shown
        let unknown = Verdict::InvariantError {
            at: InvariantErrorAt::Successor(warpspec_interp::Replay::Raised {
                check: ReplayCheck::Invariant,
                kind: None,
            }),
            invariant: "Inv".into(),
            message: CheckError::Raised(TlcError::Eval("bad".into())),
        };
        assert_eq!(
            outcome(&unknown, CheckMode::Bfs, None),
            VerdictOutcome::Stopped("bad".into())
        );
        assert!(matches!(
            outcome(&Verdict::Continued(Vec::new()), CheckMode::Bfs, None),
            VerdictOutcome::Stopped(_)
        ));
        assert_eq!(
            outcome(&Verdict::Deadlock, CheckMode::Bfs, None),
            VerdictOutcome::answered(11, AnswerKind::Deadlock, "Deadlock reached.")
        );
    }

    #[test]
    fn initial_totals_are_only_published_when_known() {
        let stats = Stats {
            generated: 2,
            distinct: 1,
            ..Default::default()
        };
        for at in [
            InitStep::Incomplete,
            InitStep::Unprintable,
            InitStep::State(InitTotals::Unknown),
        ] {
            assert_eq!(
                closing_stats(
                    &Verdict::InitError {
                        at,
                        message: CheckError::Raised(TlcError::Eval("bad".into()))
                    },
                    None,
                    stats.clone()
                ),
                None
            );
        }
        let totals = InitTotals::Replayed(5);
        for verdict in [
            Verdict::InitError {
                at: InitStep::State(totals),
                message: CheckError::Raised(TlcError::Eval("bad".into())),
            },
            Verdict::InvariantError {
                at: InvariantErrorAt::Initial(totals),
                invariant: "Inv".into(),
                message: CheckError::Raised(TlcError::Eval("bad".into())),
            },
            Verdict::InitPropertyError {
                totals,
                atom: "P".into(),
                message: CheckError::Raised(TlcError::Eval("bad".into())),
            },
        ] {
            let s = closing_stats(&verdict, None, stats.clone()).unwrap();
            assert_eq!((s.generated, s.distinct), (5, 1));
        }
    }

    #[test]
    fn initial_violation_omits_closing_totals() {
        let init_stats = Stats {
            generated: 4,
            distinct: 4,
            ..Default::default()
        };
        let inv = Verdict::Violated {
            invariant: "Inv".into(),
        };
        let initial = Some(TraceFailure::Invariant(InvariantSite::InitialState));
        assert_eq!(closing_stats(&inv, initial, init_stats.clone()), None);
        let property = Verdict::PropertyViolated {
            kind: PropertyKind::Initial,
            property: "P".into(),
        };
        assert_eq!(
            closing_stats(&property, Some(TraceFailure::InitialProperty), init_stats),
            None
        );
    }
}
