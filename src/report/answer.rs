//! What a finished check answers: its verdict, message, exit code and closing totals
use super::diagnostics::WrittenDump;
use super::stop::FinalChecks;
use super::totals::Search;
use super::{Hint, Output, Staged};
use crate::progress::Deepening;
use serde_json::Value;
use warpspec_abi::check_order::{CheckMode, ContinueExitPolicy};
use warpspec_abi::finalization::{Disposition, FinalizerField, OutputEvent};
use warpspec_abi::trace_recovery::{
    InvariantSite, RecoveryFailureKind, RecoveryPhase, TraceFailure, TraceRecoveryOutcome,
};
use warpspec_interp::{
    CheckMessages, FinalReport, HeldWrite, InitDiagnostic, InitTotals, InitialContext, Lasso,
    PendingWrites, PostconditionHeld, PostconditionOutcome, Postconditions, PrintAt, PrintLog,
    PropertyKind, ShownState, StartupReport, Stats, Stop, Trace, TraceDump, Verdict,
};
use warpspec_value::TlcError;

pub(crate) enum Answer {
    Settled(Box<StartupReport>),
    Finished(Box<FinalReport>),
}

/// A diagnostic state is part of the error, not a behavior recovered by the search
pub(super) enum CheckTrace<'a> {
    Initial(&'a ShownState),
    Behavior(&'a Trace),
}

/// The counterexample a verdict promises, whose states the report must hold
pub(super) enum Counterexample<'a> {
    /// A pass has none, an error's trace may be missing, and each continued failure has its own
    None,
    /// The states up to the failure
    Path,
    Lasso(&'a Lasso),
}

impl<'a> Counterexample<'a> {
    pub(super) fn of(verdict: &'a Verdict) -> Self {
        match verdict {
            Verdict::Violated { .. } | Verdict::PropertyViolated { .. } | Verdict::Deadlock => {
                Self::Path
            }
            Verdict::LivenessViolated { lasso, .. } => Self::Lasso(lasso),
            Verdict::Passed
            | Verdict::Continued(_)
            | Verdict::NoNextAction
            | Verdict::Assumption { .. }
            | Verdict::SpecError { .. }
            | Verdict::InitError { .. }
            | Verdict::InvariantError { .. }
            | Verdict::NextError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::InitPropertyError { .. }
            | Verdict::InitTemporalError { .. }
            | Verdict::ActionPropertyError { .. } => Self::None,
        }
    }
}

impl Answer {
    /// The finite trace shown by check, using TLC's state attachment on an Init error
    pub(super) fn check_trace(&self) -> Option<CheckTrace<'_>> {
        let Self::Finished(r) = self else { return None };
        if let Some(
            InitDiagnostic::Evaluation { context, .. } | InitDiagnostic::Unrepeated { context, .. },
        ) = &r.report.init_diagnostic
        {
            return match context.as_ref() {
                InitialContext::Predicate => None,
                InitialContext::AtState(state) => Some(CheckTrace::Initial(state)),
            };
        }
        r.report.trace.as_ref().map(CheckTrace::Behavior)
    }

    /// How many states the counterexample has, a lasso's stem and cycle each once
    pub(super) fn trace_states(&self) -> u64 {
        if let Counterexample::Lasso(lasso) = Counterexample::of(self.verdict()) {
            return lasso.stem + lasso.cycle;
        }
        match self.check_trace() {
            Some(CheckTrace::Initial(_)) => 1,
            Some(CheckTrace::Behavior(t)) => t.json["trace"]
                .as_array()
                .map_or(0, |rows| rows.len() as u64),
            None => 0,
        }
    }

    pub(crate) fn simulation(&self) -> Option<&warpspec_interp::Simulation> {
        match self {
            Self::Settled(_) => None,
            Self::Finished(r) => r.simulation.as_ref(),
        }
    }
    /// The rows of every trace the report shows: the answer's, or one for each failure a search
    /// went on from
    pub(crate) fn aliased(&self) -> Vec<&warpspec_interp::AliasedTrace> {
        let mut aliased: Vec<_> = self.alias().into_iter().collect();
        if let Verdict::Continued(failures) = self.verdict() {
            aliased.extend(failures.iter().filter_map(super::transcript::shown_by));
        }
        aliased
    }

    pub(crate) fn alias(&self) -> Option<&warpspec_interp::AliasedTrace> {
        match self {
            Self::Settled(_) => None,
            Self::Finished(r) => r.finalized.alias.as_ref(),
        }
    }

    pub(crate) fn verdict(&self) -> &Verdict {
        match self {
            Self::Settled(r) => &r.verdict,
            Self::Finished(r) => &r.report.verdict,
        }
    }

    pub(crate) fn stats(&self) -> Option<&Stats> {
        match self {
            Self::Settled(_) => None,
            Self::Finished(r) => Some(&r.report.stats),
        }
    }

    pub(crate) fn events(&self) -> &[OutputEvent<PrintAt>] {
        match self {
            Self::Settled(_) => &[],
            Self::Finished(r) => r.finalized.transcript.events(),
        }
    }

    /// The temporal property TLC reports as violated after the failure that stopped the search
    pub(super) fn also_violated(&self) -> Option<&str> {
        match self {
            Self::Settled(_) => None,
            Self::Finished(r) => r.report.messages.also_violated.as_deref(),
        }
    }

    /// Everything the check printed
    pub(super) fn prints(&self) -> &PrintLog {
        match self {
            Self::Settled(r) => &r.prints,
            Self::Finished(r) => &r.report.prints,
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
            Postconditions::NotRun
            | Postconditions::None
            | Postconditions::OverIncompleteInit
            | Postconditions::Unresolved { .. } => &[],
        }
    }

    /// What the checks after the search found, for a report of the one that stopped the check
    pub(super) fn final_checks(&self) -> FinalChecks<'_> {
        FinalChecks {
            post: self.post(),
            prints: self.prints(),
        }
    }

    /// Each action's counts, when the check was asked for them and searched
    pub(super) fn coverage(&self) -> Option<&warpspec_interp::CoverageReport> {
        match self {
            Self::Settled(_) => None,
            Self::Finished(r) => r.report.coverage.as_ref(),
        }
    }

    pub(super) fn trace_dumps(&self) -> &[TraceDump] {
        match self {
            Self::Settled(_) => &[],
            Self::Finished(r) => &r.finalized.trace_dumps,
        }
    }
}

/// The writes a finished check holds, which wait for its transcript: the spec's own and a
/// simulation's behavior files
pub(super) type Held = (PendingWrites, Vec<HeldWrite>);

pub(crate) struct Resolved<'a> {
    pub(crate) answer: &'a Answer,
    pub(crate) code: u8,
    pub(crate) message: String,
    pub(crate) stats: Option<Stats>,
    /// Why TLC's totals are missing where it prints some
    pub(super) unknown_totals: Option<&'static str>,
    pub(super) dfid: Option<super::Dfid>,
    /// The levels a depth-first search started
    pub(super) deepened: &'a [Deepening],
    pub(crate) warnings: Vec<String>,
    pub(super) rows: Rows,
    /// How a search that went on past its failures reports them, none for any other
    pub(super) continued: Option<ContinueExitPolicy>,
    pub(super) result: AnswerKind,
    pub(super) disposition: Publication<'a>,
}

/// How TLC labels trace rows and applies `-difftrace`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Rows {
    /// Whole states without action labels, even under `-difftrace`
    Bare,
    Full,
    /// Only changed variables after the first state
    DiffRest,
    /// The breadth-first checker also prints the last state whole
    DiffBetween,
}

impl Rows {
    fn of(answer: &Answer, output: &Output) -> Self {
        // TLC's simulator has one printer for every failure, which diffs the last state too
        if answer.simulation().is_some() {
            return if output.diff_trace {
                Self::DiffRest
            } else {
                Self::Full
            };
        }
        let verdict = answer.verdict();
        let dfid = output.dfid.is_some();
        // whether DFID shows the failure with its difference-aware state printer, and whether
        // TLC's liveness printer shows it
        let (aware, liveness) = match verdict {
            Verdict::Violated { .. } => (true, false),
            Verdict::LivenessViolated { .. }
            | Verdict::PropertyViolated {
                kind: PropertyKind::SafetyTemporal,
                ..
            } => (false, true),
            Verdict::PropertyViolated {
                kind: PropertyKind::Initial | PropertyKind::Action,
                ..
            }
            | Verdict::Passed
            | Verdict::Deadlock
            | Verdict::Continued(_)
            | Verdict::NoNextAction
            | Verdict::Assumption { .. }
            | Verdict::SpecError { .. }
            | Verdict::InitError { .. }
            | Verdict::InvariantError { .. }
            | Verdict::NextError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::InitPropertyError { .. }
            | Verdict::InitTemporalError { .. }
            | Verdict::ActionPropertyError { .. } => (false, false),
        };
        match (dfid, output.diff_trace) {
            (true, _) if !aware => Self::Bare,
            (_, false) => Self::Full,
            (true, true) => Self::DiffRest,
            (false, true) if liveness => Self::DiffRest,
            (false, true) => Self::DiffBetween,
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
    pub(super) fn as_wire(&self) -> &'static str {
        match self {
            Self::Passed => "ok",
            Self::Violation => "violation",
            Self::Deadlock => "deadlock",
            Self::Error => "error",
        }
    }
}

/// What decided the exit code
pub(super) enum Publication<'a> {
    Primary,
    Postcondition(&'a PostconditionOutcome),
    Resolution(Unresolved),
    /// The failures `check --continue` ranks, with a `POSTCONDITION` TLC could not resolve
    /// reported after them
    PrimaryThenResolution(Unresolved),
}

/// A `POSTCONDITION` TLC could not resolve
#[derive(Debug)]
pub(crate) struct Unresolved {
    pub(crate) message: String,
    /// TLC's code for the message
    pub(crate) code: u16,
    pub(crate) raised: ResolutionRaised,
}

/// Where TLC reports the exception resolving a cfg name raises
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ResolutionRaised {
    /// The simulator catches it and prints its message
    Caught,
    /// It ends the model checker, which prints it as an unexpected exception
    Uncaught,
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
    match closing_totals(verdict, failure)? {
        InitTotals::Unknown => return None,
        InitTotals::Replayed(n) => stats.generated = n,
        InitTotals::SoFar | InitTotals::Unrepeated => {}
    }
    Some(stats)
}

/// The totals TLC closes with, none where it prints none
fn closing_totals(verdict: &Verdict, failure: Option<TraceFailure>) -> Option<InitTotals> {
    use warpspec_interp::{InitStep, InvariantErrorAt};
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
            at: InitStep::State(_, t),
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
                | K::InitUnrepeated { .. }
                | K::NextError { .. }
                | K::Deadlock => InitTotals::SoFar,
            }
        }
        Verdict::Passed
        | Verdict::Violated { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. }
        | Verdict::InvariantError { .. }
        | Verdict::InitError {
            at: InitStep::Predicate | InitStep::Unrepeated,
            ..
        }
        | Verdict::NextError { .. }
        | Verdict::LivenessError { .. }
        | Verdict::Assumption { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::ActionPropertyError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::SpecError { .. } => InitTotals::SoFar,
    };
    Some(totals)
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

pub(super) fn has_counterexample(verdict: &Verdict) -> bool {
    match Counterexample::of(verdict) {
        Counterexample::None => false,
        Counterexample::Path | Counterexample::Lasso(_) => true,
    }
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

/// Whether `shown` rows are what TLC prints of a trace of `found` states: one for each, or fewer
/// where TLC could not rebuild the last step. The states without a row stay in the report as
/// the search found them
pub(super) fn covers_trace(trace: &Trace, shown: usize, found: usize) -> bool {
    shown == found || (shown < found && lacks_final_step(trace))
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
        let found = trace.json["trace"].as_array().ok_or_else(invalid)?.len();
        if !covers_trace(trace, scheduled, found) {
            return Err(invalid());
        }
        if json && let Some(rows) = rows {
            replace_rows(&mut trace.json["trace"], rows)?;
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

fn outcome(v: &Verdict, mode: CheckMode, policy: Option<ContinueExitPolicy>) -> VerdictOutcome {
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
                site.step_exit(mode, *keep_call_stack, cause.raised()),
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
                InvariantErrorAt::Initial(totals) => Some(totals.exit()),
                InvariantErrorAt::Successor(replay) => {
                    later_invariant_error_exit(mode, None, *replay)
                }
            };
            O::error(code, message.to_string())
        }
        Verdict::InitError {
            at:
                warpspec_interp::InitStep::Incomplete
                | warpspec_interp::InitStep::Unprintable
                | warpspec_interp::InitStep::Unrepeated,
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
        Verdict::InitError {
            at: warpspec_interp::InitStep::Predicate,
            message,
        } => O::answered(75, AnswerKind::Error, message.to_string()),
        Verdict::InitError {
            at: warpspec_interp::InitStep::State(_, totals),
            message,
        }
        | Verdict::InitPropertyError {
            totals, message, ..
        } => O::answered(totals.exit(), AnswerKind::Error, message.to_string()),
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

pub(super) fn resolution(
    name: &str,
    failure: warpspec_abi::finalization::ResolutionFailure,
) -> String {
    let (before, after) = failure.message_parts(FinalizerField::Postcondition);
    format!("{before}{name}{after}")
}

/// Whether TLC's `-continue` went past every failure, so that what follows the search decides its
/// exit as it does for one that found none
fn went_past_failures(verdict: &Verdict, policy: Option<ContinueExitPolicy>) -> bool {
    matches!(verdict, Verdict::Continued(_))
        && policy == Some(ContinueExitPolicy::TlcLastRaise)
        && Search::of(verdict) == Search::Finished
}

/// What a check that startup settled would report, for a run that has no answer of its own to give
pub(super) fn settled_message(verdict: &Verdict, mode: CheckMode) -> String {
    match verdict {
        Verdict::PropertyViolated { property, .. } | Verdict::LivenessViolated { property, .. } => {
            format!("property {property} is violated")
        }
        Verdict::Passed
        | Verdict::Violated { .. }
        | Verdict::Deadlock
        | Verdict::Continued(_)
        | Verdict::NoNextAction
        | Verdict::Assumption { .. }
        | Verdict::SpecError { .. }
        | Verdict::InitError { .. }
        | Verdict::InvariantError { .. }
        | Verdict::NextError { .. }
        | Verdict::LivenessError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::InitTemporalError { .. }
        | Verdict::ActionPropertyError { .. } => match outcome(verdict, mode, None) {
            VerdictOutcome::Answered { message, .. } | VerdictOutcome::Stopped(message) => message,
        },
    }
}

/// Why [`Answer::resolve`] stopped the check instead of publishing an answer
#[derive(Debug, PartialEq, Eq)]
pub(super) enum ResolveStop {
    /// The search verdict itself has no known TLC exit code
    Verdict(String),
    /// A `POSTCONDITION` or `_POSSIBLE` check stopped the check
    Checks {
        why: String,
        /// What leaves the check its answer, none where the search found an error
        hint: Option<Hint>,
    },
}

impl ResolveStop {
    fn checks(why: String) -> Self {
        Self::Checks { why, hint: None }
    }
}

impl Answer {
    /// Checks that the counterexample's states and rows agree, before any row is shown or any
    /// write is made, and gives up the writes the check holds. `aliased` gives the JSON states
    /// their ALIAS
    pub(super) fn prepare(&mut self, aliased: bool) -> Result<Option<Held>, Stop> {
        let Self::Finished(r) = self else {
            return Ok(None);
        };
        prepare_trace(r, aliased)?;
        let writes = std::mem::take(&mut r.report.pending_writes);
        let walks = r.simulation.as_mut();
        let files = walks.map(|s| std::mem::take(&mut s.files));
        Ok(Some((writes, files.unwrap_or_default())))
    }

    pub(super) fn resolve<'a>(&'a self, output: &'a Output) -> Result<Resolved<'a>, ResolveStop> {
        let (mut code, mut result, message) =
            match outcome(self.verdict(), output.check_mode(), output.continued) {
                VerdictOutcome::Answered {
                    code,
                    result,
                    message,
                } => (code, result, message),
                VerdictOutcome::Stopped(why) => return Err(ResolveStop::Verdict(why)),
            };
        if self.simulation().is_some() {
            code = super::simulate::exit(self.verdict(), code);
        }
        // `check --continue` ranks the failures of a finished search over the checks after it
        let ranked = matches!(self.verdict(), Verdict::Continued(_))
            && output.continued == Some(ContinueExitPolicy::RankedPrimary);
        let mut disposition = Publication::Primary;
        match self.post() {
            Postconditions::NotRun | Postconditions::None => {}
            Postconditions::OverIncompleteInit => {
                return Err(ResolveStop::checks(
                    "postcondition over incomplete Init".into(),
                ));
            }
            Postconditions::Unresolved {
                name,
                failure,
                disposition: action,
            } => match action {
                Disposition::Swallow => {}
                Disposition::Exit1 => {
                    return Err(ResolveStop::checks(resolution(name, *failure)));
                }
                Disposition::Exit151 | Disposition::Exit255 => {
                    let raised = match (action, self.simulation()) {
                        (Disposition::Exit255, _) => ResolutionRaised::Uncaught,
                        (_, Some(walks)) if walks.stats.initial.is_some() => {
                            ResolutionRaised::Caught
                        }
                        // the exception leaves `doInit`, which an initial state's failure ended
                        _ => {
                            return Err(ResolveStop::checks(format!(
                                "a POSTCONDITION {name} TLC cannot resolve after an initial \
                                 state fails, where TLC evaluates Init again before it stops"
                            )));
                        }
                    };
                    let unresolved = Unresolved {
                        message: resolution(name, *failure),
                        code: failure.code(),
                        raised,
                    };
                    disposition = if ranked {
                        Publication::PrimaryThenResolution(unresolved)
                    } else {
                        code = match raised {
                            ResolutionRaised::Caught => 151,
                            ResolutionRaised::Uncaught => 255,
                        };
                        result = AnswerKind::Error;
                        Publication::Resolution(unresolved)
                    };
                }
            },
            Postconditions::Ran { outcomes } => {
                if let Some(check) = outcomes.last() {
                    match &check.held {
                        PostconditionHeld::Refused(_)
                            if self.simulation().is_some() && code != 0 => {}
                        PostconditionHeld::Refused(_) => {
                            return Err(ResolveStop::Checks {
                                why: check.refusal().unwrap_or_default(),
                                hint: matches!(self.verdict(), Verdict::Passed)
                                    .then_some(Hint::DropCheck),
                            });
                        }
                        PostconditionHeld::False | PostconditionHeld::Failed { .. }
                            if matches!(self.verdict(), Verdict::Passed)
                                || went_past_failures(self.verdict(), output.continued) =>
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
        let unknown_totals = match self {
            Answer::Finished(r) if r.simulation.is_none() => {
                let failure = r.report.trace.as_ref().and_then(Trace::failure);
                (closing_totals(self.verdict(), failure) == Some(InitTotals::Unknown))
                    .then_some(InitTotals::UNKNOWN)
            }
            Answer::Finished(_) | Answer::Settled(_) => None,
        };
        Ok(Resolved {
            answer: self,
            code,
            result,
            message,
            disposition,
            stats,
            unknown_totals,
            dfid: output.dfid,
            deepened: &output.deepened,
            warnings: warnings(messages),
            continued: output.continued,
            rows: Rows::of(self, output),
        })
    }

    /// Puts the finished state dump at its destination, empty where the check ended before
    /// its search
    pub(super) fn commit_dump(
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
    pub(crate) fn unresolved(&self) -> Option<&Unresolved> {
        match &self.disposition {
            Publication::Resolution(unresolved)
            | Publication::PrimaryThenResolution(unresolved) => Some(unresolved),
            Publication::Primary | Publication::Postcondition(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use warpspec_abi::check_order::KeepCallStack;
    use warpspec_interp::CheckError;
    use warpspec_interp::{
        InitStep, InitTotals, InvariantErrorAt, NextCause, StateCheck, TableauError,
    };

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
            unshown: None,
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
            assert_eq!(
                crate::report::render::json::rebuild_error(&trace),
                Some(name)
            );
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
            (KeepCallStack::Unrepeated, 255, 13),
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
            InitStep::State(StateCheck::Constraint, InitTotals::Unknown),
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
                at: InitStep::State(StateCheck::Constraint, totals),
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
