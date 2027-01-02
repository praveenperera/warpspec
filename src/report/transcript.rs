//! The one order of everything a check shows
//!
//! [`OrderedTranscript::of`] places each `Print` and `PrintT` among the failure, its trace, the
//! finalizers' checks and the totals, as TLC does. Every renderer and the `-userFile` read that
//! order and none computes its own, so no two can disagree. A check that stops with no answer
//! has a [`StopTranscript`] instead, which can hold only what a stop may show
use super::answer::{Answer, Counterexample, Resolved, Rows, Unresolved, covers_trace};
use super::stop::{StopCause, StopNotice};
use crate::progress::Deepening;
use std::fmt::{self, Display, Formatter};
use std::ops::Range;
use warpspec_abi::check_order::{ContinueExitPolicy, CycleSearch, KeepCallStack};
use warpspec_abi::finalization::OutputEvent;
use warpspec_abi::trace_recovery::{
    InvariantSite, RecoveryFailureKind, TraceFailure, TraceRecoveryOutcome,
};
use warpspec_interp::{
    AliasedTrace, CheckError, CheckMessages, ContinueFailure, ContinueKind as K, ContinueRaise,
    CoverageReport, DiagnosticStack, DisplayRow, EvaluationDiagnostic, InitCount, InitDiagnostic,
    InitReported, InitStep, InvariantErrorAt, Lasso, PostconditionHeld, PostconditionOutcome,
    PrintAt, PrintLog, PrintPhase, PropertyKind, RepeatedDisplay, Replay, Report, RowFault,
    Simulation, SpecLoc, Stats, TableauError, Trace, Verdict,
};
use warpspec_value::TlcError;

/// One thing a finished check shows
#[derive(Debug)]
pub(crate) enum Item<'a> {
    Print {
        phase: PrintPhase,
        values: &'a Vec<String>,
    },
    Message(Message<'a>),
    /// The start of a trace
    Behavior(Behavior),
    Row(TraceRow<'a>),
    /// The states the search found where TLC's printer shows none
    Unprinted(Vec<TraceRow<'a>>),
    Ending(TraceEnding<'a>),
    /// The initial states are done
    InitDone(InitCount),
    /// A depth-first search starts a level
    Deepening(Deepening),
    Check(&'a PostconditionOutcome),
    Coverage(&'a CoverageReport),
    /// The closing totals
    Summary(&'a Stats),
    /// What TLC leaves out because Java threw as its trace printer wrote a state
    PastThrow(Box<Item<'a>>),
}

impl<'a> Item<'a> {
    /// The item itself, whether or not TLC leaves it out
    pub(crate) fn told(&self) -> &Item<'a> {
        match self {
            Item::PastThrow(item) => item.told(),
            item => item,
        }
    }
}

/// What a trace is of
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Behavior {
    /// The states up to a failure
    Prefix,
    /// A behavior that violates a temporal property
    Counterexample,
    /// The failing state alone, as `-generate` shows it
    ErrorState,
}

/// What a verdict decides of the messages around its failure. [`Phrasing::of`] chooses each
/// for every [`Verdict`], so a new one cannot take another's by default
#[derive(Clone, Copy)]
struct Phrasing {
    init: InitPhrasing,
    final_liveness: FinalLiveness,
    header: Header,
    behavior: Behavior,
    walk_stopped_in_init: WalkStoppedInInit,
}

/// How far Init got
#[derive(Clone, Copy)]
enum InitPhrasing {
    /// A simulation says how many initial states it generated
    Done,
    /// The predicate raised, so TLC evaluated it again and printed again what it prints
    PredicateRaised,
    /// Checking a state the predicate gave raised
    StateRaised,
}

/// What TLC says of the temporal properties once the search is done
#[derive(Clone, Copy)]
enum FinalLiveness {
    NotReached,
    /// It says it checks them, and the lasso's own report closes that
    Violated,
    Passed,
}

/// What opens a recorded failure
#[derive(Clone, Copy)]
enum Header {
    Failure,
    /// Each failure of a continued search opens its own trace
    EachItem,
}

/// What a simulation that stopped on an initial state closes with
#[derive(Clone, Copy)]
enum WalkStoppedInInit {
    Totals,
    Silent,
}

impl Phrasing {
    fn of(verdict: &Verdict) -> Self {
        let plain = Self {
            init: InitPhrasing::Done,
            final_liveness: FinalLiveness::NotReached,
            header: Header::Failure,
            behavior: Behavior::Prefix,
            walk_stopped_in_init: WalkStoppedInInit::Totals,
        };
        match verdict {
            Verdict::Passed => Self {
                final_liveness: FinalLiveness::Passed,
                ..plain
            },
            Verdict::LivenessViolated { .. } => Self {
                final_liveness: FinalLiveness::Violated,
                ..plain
            },
            Verdict::Continued(_) => Self {
                header: Header::EachItem,
                ..plain
            },
            Verdict::Violated { .. } => Self {
                walk_stopped_in_init: WalkStoppedInInit::Silent,
                ..plain
            },
            Verdict::InitError { at, .. } => Self {
                init: match at {
                    InitStep::Predicate => InitPhrasing::PredicateRaised,
                    InitStep::Incomplete | InitStep::Unprintable | InitStep::State(_) => {
                        InitPhrasing::StateRaised
                    }
                },
                ..plain
            },
            Verdict::PropertyViolated { kind, .. } => Self {
                behavior: match kind {
                    PropertyKind::SafetyTemporal => Behavior::Counterexample,
                    PropertyKind::Initial | PropertyKind::Action => Behavior::Prefix,
                },
                ..plain
            },
            Verdict::NoNextAction
            | Verdict::InvariantError { .. }
            | Verdict::Deadlock
            | Verdict::NextError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::Assumption { .. }
            | Verdict::InitPropertyError { .. }
            | Verdict::InitTemporalError { .. }
            | Verdict::ActionPropertyError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::SpecError { .. } => plain,
        }
    }
}

/// One state of a trace as it is shown
#[derive(Clone, Debug)]
pub(crate) struct TraceRow<'a> {
    pub(crate) number: u64,
    pub(crate) action: &'a str,
    /// The action as TLC's own caption names it, where the spec's source is known
    pub(crate) source: Option<ActionSource<'a>>,
    pub(crate) variables: String,
    /// Whether the failure's own message already shows this state, so no list repeats it
    pub(crate) in_header: bool,
    /// Whether it follows [`Behavior::ErrorState`]
    pub(crate) alone: bool,
    /// Why it is shown by its variables in place of what TLC's printer came to
    pub(crate) fault: Option<&'a RowFault>,
}

/// An action as TLC captions it: its name and where the spec writes it
#[derive(Clone, Copy, Debug)]
pub(crate) struct ActionSource<'a> {
    pub(crate) name: &'a str,
    pub(crate) at: &'a str,
}

/// How a counterexample's cycle closes
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum TraceEnding<'a> {
    /// The last state stutters, as the state `number`
    Stutters {
        number: u64,
        /// Whether a missing fairness condition may explain it
        warn: bool,
    },
    BackTo {
        state: u64,
        action: &'a str,
        /// Where the spec writes the action
        source: Option<&'a str>,
    },
}

/// What stopped TLC's trace printer before the next state
#[derive(Clone, Copy, Debug)]
pub(crate) enum Interruption<'a> {
    Raised(&'a TlcError),
    TooManyNextStates,
    MissingState,
    /// Init did not give the counterexample's initial state again
    MissingInitialState,
}

/// What a check says besides its prints, its trace and its counts
#[derive(Debug)]
pub(crate) enum Message<'a> {
    /// How the cfg's checks were read, between the constants and the ASSUMEs
    Startup(&'a CheckMessages),
    /// A search is about to compute the initial states
    ComputingInit,
    /// A simulation computed this many initial states
    SimulationInit(u64),
    /// The search of a spec with temporal properties is done
    SearchedLiveness(&'a Stats),
    /// The finished graph is searched for cycles that violate the temporal properties
    CheckingLiveness(&'a Stats),
    LivenessChecked,
    Failed(Failure<'a>),
    /// Every kind of failure `check --continue` went on past
    Found(&'a [ContinueFailure]),
    /// The trace ends early, with the error that kept its next state from being rebuilt or
    /// fingerprinted
    Unrecovered(Interruption<'a>),
    /// The next state is shown by its variables, for a reason that may also end TLC's trace
    Unwritten {
        number: u64,
        fault: &'a RowFault,
    },
    /// A POSTCONDITION that could not be called
    Unresolved(&'a Unresolved),
    /// The temporal property TLC reports as violated after the failure that stopped the search
    AlsoViolated(&'a str),
    Walked(Walked<'a>),
    Completed,
    /// Where the spec raised the error
    Stack(Stack<'a>),
    /// New successors per expanded state: mean, minimum, maximum and 95th percentile
    Outdegree(u128, usize, usize, usize),
}

/// How a check explores the states, which decides whether TLC announces Init before it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Explores {
    Graph,
    Walks,
}

/// The end of a simulation
#[derive(Debug)]
pub(crate) struct Walked<'a> {
    pub(crate) simulation: &'a Simulation,
    pub(crate) code: u8,
    /// Whether a behavior violated a temporal property
    pub(crate) lasso: bool,
    /// Whether a POSTCONDITION TLC could not resolve ended the run before its last progress
    pub(crate) unresolved: bool,
}

/// Why a check failed
#[derive(Debug)]
pub(crate) enum Failure<'a> {
    AssumptionFalse(&'a str),
    AssumptionRaised {
        expression: &'a str,
        error: &'a CheckError,
    },
    Spec(&'a str),
    Tableau(&'a TableauError),
    NoNextAction(&'a str),
    Invariant(&'a str),
    Deadlock,
    /// An initial state fails an invariant or a state predicate given as a PROPERTY
    Initial {
        check: InitCheck<'a>,
        state: String,
    },
    ActionProperty(&'a str),
    TemporalProperty(&'a str),
    TemporalProperties(&'a warpspec_interp::ViolatedProperties),
    InvariantRaised {
        name: &'a str,
        error: &'a CheckError,
    },
    /// An invariant raised on a simulation's initial state
    WalkedInitRaised {
        name: &'a str,
        error: &'a CheckError,
        state: String,
    },
    ActionPropertyRaised {
        name: &'a str,
        error: &'a CheckError,
    },
    NextRaised(&'a CheckError),
    /// Next raised in a simulation
    WalkRaised(&'a CheckError),
    /// An atom of a temporal property raised on a simulated behavior
    WalkedAtomRaised(&'a TlcError),
    /// Init left a variable without a value
    InitIncomplete {
        message: String,
        /// The state, which a simulation does not record
        state: Option<String>,
    },
    InitRaised {
        during: Raising<'a>,
        error: &'a CheckError,
        diagnostic: Option<&'a InitDiagnostic>,
    },
    /// A temporal property raised on an initial state
    InitTemporalRaised {
        error: &'a TlcError,
        /// The state it was raised on, unknown once the second pass reports another
        state: Option<String>,
    },
    LivenessRaised {
        error: &'a TlcError,
        /// Whether TLC knows where in the spec it was raised
        stacked: bool,
    },
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum InitCheck<'a> {
    Invariant(&'a str),
    Property(&'a str),
}

/// What a continued search says it was evaluating on an initial state that raised
#[derive(Clone, Copy, Debug)]
pub(crate) enum Raising<'a> {
    Unsaid,
    Init,
    Invariant(&'a str),
}

#[derive(Debug)]
pub(crate) enum Stack<'a> {
    Unknown,
    Caught(&'a EvaluationDiagnostic),
    /// DFID reports the replay's locations, not its exception
    Dfid(&'a DiagnosticStack),
    Frames(&'a [SpecLoc]),
}

/// Evidence that disagrees with itself, which no renderer can show as an answer
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TranscriptError {
    MissingPrint,
    UnplacedPrint,
    InvalidRow,
    MissingRow,
    InvalidHeader,
    MissingCheck,
    RefusedCheck,
    MissingLoopTarget,
}

impl Display for TranscriptError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "Cannot order what the check found: {self:?}")
    }
}

/// Everything a finished check shows, in TLC's order
#[derive(Debug, Default)]
pub(crate) struct OrderedTranscript<'a> {
    items: Vec<Item<'a>>,
}

impl<'a> OrderedTranscript<'a> {
    /// The transcript of a finished check, or why its evidence gives none
    pub(crate) fn of(resolved: &'a Resolved<'_>) -> Result<Self, TranscriptError> {
        let report = match resolved.answer {
            Answer::Settled(r) => {
                let mut out = Builder::new(&r.prints, None);
                out.opening(&r.messages)?;
                match &resolved.stats {
                    Some(stats) => {
                        out.message(Message::ComputingInit);
                        out.items.push(Item::InitDone(InitCount::default()));
                        out.message(Message::Completed);
                        out.items.push(Item::Summary(stats));
                    }
                    None => out.failure(&r.verdict, &resolved.message, None, None, None)?,
                }
                return Ok(out.finish());
            }
            Answer::Finished(r) => &r.report,
        };
        let mut out = Builder::new(&report.prints, resolved.answer.simulation());
        out.rows = resolved.rows;
        out.finished(resolved, report)?;
        // TLC's liveness checker and its simulator end the run on the exception, while a worker
        // catches it and goes on to what follows its trace
        if let Some(at) = out.threw
            && (resolved.answer.simulation().is_some()
                || matches!(
                    Counterexample::of(&report.verdict),
                    Counterexample::Lasso(_)
                ))
        {
            for item in &mut out.items[at..] {
                if !matches!(item, Item::Print { .. } | Item::PastThrow(_)) {
                    let past = std::mem::replace(item, Item::Message(Message::Completed));
                    *item = Item::PastThrow(Box::new(past));
                }
            }
        }
        Ok(out.finish())
    }

    /// What a check shows before its search, which the transcript of its answer starts with
    pub(crate) fn before_search(
        prints: &'a PrintLog,
        messages: &'a CheckMessages,
        explores: Explores,
    ) -> Result<Self, TranscriptError> {
        let mut out = Builder::new(prints, None);
        out.opening(messages)?;
        match explores {
            Explores::Graph => out.message(Message::ComputingInit),
            Explores::Walks => {}
        }
        Ok(out.finish())
    }

    pub(crate) fn items(&self) -> &[Item<'a>] {
        &self.items
    }

    /// What the spec printed, in order
    pub(crate) fn prints(&self) -> impl Iterator<Item = &'a Vec<String>> {
        printed(&self.items)
    }

    /// What the spec printed during `phase`, in order
    pub(crate) fn prints_in(&self, phase: PrintPhase) -> impl Iterator<Item = &'a Vec<String>> {
        self.items.iter().filter_map(move |item| match item {
            Item::Print { phase: at, values } if *at == phase => Some(*values),
            _ => None,
        })
    }
}

fn printed<'t, 'a: 't>(
    items: impl IntoIterator<Item = &'t Item<'a>>,
) -> impl Iterator<Item = &'a Vec<String>> {
    items.into_iter().filter_map(|item| match item {
        Item::Print { values, .. } => Some(*values),
        _ => None,
    })
}

/// How much of a transcript a check showed while its search ran
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct LiveTranscript {
    /// How many items, from the first, and how many of them are prints
    shown: Option<(usize, usize)>,
    /// Whether it showed the count of initial states, which it can give ahead of the prints
    /// before it
    init: bool,
}

impl LiveTranscript {
    pub(crate) fn started(self) -> bool {
        self.shown.is_some()
    }

    /// Records that every item of `opening` was shown
    pub(crate) fn show(&mut self, opening: &OrderedTranscript<'_>) {
        self.shown = Some((opening.items.len(), opening.prints().count()));
    }

    /// Records that the initial states were counted, once
    pub(crate) fn count_init(&mut self) -> bool {
        !std::mem::replace(&mut self.init, true)
    }

    /// The items of `transcript` still to show
    pub(crate) fn rest<'t, 'a>(
        self,
        transcript: &'t OrderedTranscript<'a>,
    ) -> impl Iterator<Item = &'t Item<'a>> {
        let shown = self.shown.map_or(0, |(items, _)| items);
        let items = transcript.items.iter().skip(shown);
        let init = |item: &Item<'_>| {
            matches!(
                item,
                Item::InitDone(_) | Item::Message(Message::SimulationInit(_))
            )
        };
        items.filter(move |item| !(self.init && init(item)))
    }

    /// The prints of `transcript` still to show
    pub(crate) fn rest_prints<'t, 'a: 't>(
        self,
        transcript: &'t OrderedTranscript<'a>,
    ) -> impl Iterator<Item = &'a Vec<String>> {
        printed(self.rest(transcript))
    }

<<<<<<< HEAD
    /// What startup printed that has not been shown yet
    pub(crate) fn rest_of_startup(self, startup: &[Vec<String>]) -> &[Vec<String>] {
        let shown = self.shown.map_or(0, |(_, prints)| prints);
        &startup[shown.min(startup.len())..]
||||||| 3e86a7b80
=======
    /// How many prints it showed, which are the ones startup made
    pub(crate) fn prints(self) -> usize {
        self.shown.map_or(0, |(_, prints)| prints)
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    }

    /// The prints of a stop still to show, whose first are the ones startup made
    pub(crate) fn rest_of_stop<'a>(self, stop: &StopTranscript<'a>) -> Vec<&'a Vec<String>> {
        stop.prints().skip(self.prints()).collect()
    }
}

/// Everything a check that stopped with no answer may show: what startup printed, and why it
/// stopped with the evidence that reason holds. It has nowhere to put a verdict, totals or an
/// answer's trace
pub(crate) struct StopTranscript<'a> {
    startup: &'a [Vec<String>],
    pub(crate) stop: StopNotice<'a>,
}

impl<'a> StopTranscript<'a> {
    pub(super) fn new(startup: &'a [Vec<String>], stop: StopNotice<'a>) -> Self {
        Self { startup, stop }
    }

    /// What the spec printed up to the stop
    pub(crate) fn prints(&self) -> impl Iterator<Item = &'a Vec<String>> + use<'a> {
        let (startup, search) = match &self.stop.cause {
            // startup's come first among these
            StopCause::FullTable(printed) => (&[][..], printed.entries()),
            StopCause::Other
            | StopCause::NoEngine
            | StopCause::Recovery(_)
            | StopCause::GeneratedModule
            | StopCause::InvariantLevel(_)
            | StopCause::Tautology { .. }
            | StopCause::Config { .. }
            | StopCause::RunnerEncoding(_)
            | StopCause::Checks(_)
            | StopCause::Overflow(_) => (self.startup, &[][..]),
        };
        startup
            .iter()
            .chain(search.iter().map(|entry| &entry.values))
    }
}

struct Builder<'a> {
    items: Vec<Item<'a>>,
    log: &'a PrintLog,
    /// Whether each print of the log has its place among the items
    placed: Vec<bool>,
    simulation: Option<&'a Simulation>,
    /// How much of each state a trace shows
    rows: Rows,
    /// Where what follows a failure's trace begins, which a simulation closes before
    checks_at: Option<usize>,
    /// Whether the checks after the search have their place among the items
    checked: bool,
    /// Where the items begin that follow an exception of TLC's trace printer
    threw: Option<usize>,
}

/// One failure's place in the finalizers' events
struct Recorded<'a> {
    verdict: &'a Verdict,
    message: &'a str,
    trace: Option<&'a Trace>,
    /// Where the spec writes the action that closes the trace's cycle
    loop_source: Option<&'a str>,
    init: Option<&'a InitDiagnostic>,
    warn_stuttering: bool,
    checks: &'a [PostconditionOutcome],
    events: &'a [OutputEvent<PrintAt>],
    /// Whether the events must hold the failure's header
    headed: bool,
}

impl<'a> Builder<'a> {
    fn new(log: &'a PrintLog, simulation: Option<&'a Simulation>) -> Self {
        Self {
            items: Vec::new(),
            log,
            placed: vec![false; log.len()],
            simulation,
            rows: Rows::Full,
            checks_at: None,
            checked: false,
            threw: None,
        }
    }

    fn finish(self) -> OrderedTranscript<'a> {
        OrderedTranscript { items: self.items }
    }

    fn message(&mut self, message: Message<'a>) {
        self.items.push(Item::Message(message));
    }

    fn failed(&mut self, failure: Failure<'a>) {
        self.message(Message::Failed(failure));
    }

    /// Places the print that stands at `at`, once: TLC's stream lists what the checks after
    /// the search printed with the trace the search stopped at
    fn place(&mut self, at: PrintAt) -> Result<(), TranscriptError> {
        let entry = self.log.get(at).ok_or(TranscriptError::MissingPrint)?;
        let placed = self.placed.get_mut(at.index());
        if !std::mem::replace(placed.ok_or(TranscriptError::MissingPrint)?, true) {
            self.items.push(Item::Print {
                phase: entry.phase,
                values: &entry.values,
            });
        }
        Ok(())
    }

    /// Emits the print that stands at `at` for a recorded event and marks it placed, so later
    /// phase sweeps never duplicate it while repeated trace walks still emit it each time
    fn emit_print(&mut self, at: PrintAt) -> Result<(), TranscriptError> {
        let entry = self.log.get(at).ok_or(TranscriptError::MissingPrint)?;
        let placed = self
            .placed
            .get_mut(at.index())
            .ok_or(TranscriptError::MissingPrint)?;
        *placed = true;
        self.items.push(Item::Print {
            phase: entry.phase,
            values: &entry.values,
        });
        Ok(())
    }

    /// Places the prints of the phases `among` that stand in `range`, in the order they ran
    fn print(&mut self, range: Range<usize>, among: &[PrintPhase]) -> Result<(), TranscriptError> {
        if range.start > range.end || range.end > self.log.len() {
            return Err(TranscriptError::MissingPrint);
        }
        let log = self.log;
        let shown = log.within(range);
        let mut shown = shown.filter(|(_, entry)| among.contains(&entry.phase));
        shown.try_for_each(|(at, _)| self.place(at))
    }

    /// Places the prints of the phases `among` in `range` that no event already schedules, in
    /// the order they ran
    fn print_unscheduled(
        &mut self,
        range: Range<usize>,
        among: &[PrintPhase],
        scheduled: &[bool],
    ) -> Result<(), TranscriptError> {
        if range.start > range.end || range.end > self.log.len() {
            return Err(TranscriptError::MissingPrint);
        }
        let log = self.log;
        let mut shown = log.within(range).filter(|(at, entry)| {
            among.contains(&entry.phase) && !scheduled.get(at.index()).copied().unwrap_or(false)
        });
        shown.try_for_each(|(at, _)| self.place(at))
    }

    /// Places every print of `phase`
    fn phase(&mut self, phase: PrintPhase) -> Result<(), TranscriptError> {
        self.print(0..self.log.len(), &[phase])
    }

    /// TLC computes the constants, warns of the cfg's checks, then checks the ASSUMEs
    fn opening(&mut self, messages: &'a CheckMessages) -> Result<(), TranscriptError> {
        self.phase(PrintPhase::Constants)?;
        self.message(Message::Startup(messages));
        self.phase(PrintPhase::Assumptions)
    }

    fn finished(
        &mut self,
        resolved: &'a Resolved<'_>,
        report: &'a Report,
    ) -> Result<(), TranscriptError> {
        let a = resolved.answer;
        let verdict = a.verdict();
        let messages = &report.messages;
        let init = report.init_diagnostic.as_ref();
        let states = States::shown(resolved).ok_or(TranscriptError::InvalidRow)?;
        self.opening(messages)?;
        if self.simulation.is_none() {
            self.message(Message::ComputingInit);
        }
        let recorded = Recorded {
            verdict,
            message: &resolved.message,
            trace: report.trace.as_ref(),
            loop_source: loop_source(messages, verdict),
            init,
            warn_stuttering: messages.warn_stuttering && self.simulation.is_none(),
            checks: a.checks(),
            events: a.events(),
            headed: names_failure(verdict),
        };
        // `check --continue` finalizes only what the cfg names, so a failure that is not one to
        // go on from has no display schedule there, and its report shows the trace whole
        let unscheduled = recorded.headed
            && recorded.events.is_empty()
            && recorded.checks.is_empty()
            && resolved.continued == Some(ContinueExitPolicy::RankedPrimary);
        match (verdict, resolved.continued) {
            // TLC reports each failure where it met it, with the search's prints around it
            (Verdict::Continued(items), Some(ContinueExitPolicy::TlcLastRaise)) => {
                self.streamed(a, report, items)?;
            }
            // `check` reports each kind of failure once, when the search is done, after what
            // recovering every failure printed where the search met it
            (Verdict::Continued(items), Some(ContinueExitPolicy::RankedPrimary) | None) => {
                let initial = self.log.initial_end().index();
                self.print(0..initial, &[PrintPhase::Initial, PrintPhase::Recovery])?;
                if let Some(init) = report.stats.init {
                    self.items.push(Item::InitDone(init));
                }
                let search = [
                    PrintPhase::Search,
                    PrintPhase::Recovery,
                    PrintPhase::Liveness,
                    PrintPhase::Replay,
                ];
                self.print(initial..self.log.len(), &search)?;
                self.message(Message::Found(items));
                self.recorded(recorded, states)?;
            }
            (
                Verdict::Passed
                | Verdict::NoNextAction
                | Verdict::Violated { .. }
                | Verdict::InvariantError { .. }
                | Verdict::Deadlock
                | Verdict::PropertyViolated { .. }
                | Verdict::NextError { .. }
                | Verdict::LivenessError { .. }
                | Verdict::InitError { .. }
                | Verdict::Assumption { .. }
                | Verdict::LivenessViolated { .. }
                | Verdict::InitPropertyError { .. }
                | Verdict::InitTemporalError { .. }
                | Verdict::ActionPropertyError { .. }
                | Verdict::TemporalError { .. }
                | Verdict::SpecError { .. },
                _,
            ) => {
                let phrasing = Phrasing::of(verdict);
                let initial = self.log.initial_end().index();
                let mut scheduled = vec![false; self.log.len()];
                for event in recorded.events {
                    if let OutputEvent::Print(at) = event {
                        let _ = self.log.get(*at).ok_or(TranscriptError::MissingPrint)?;
                        scheduled[at.index()] = true;
                    }
                }
                let init_phases: &[PrintPhase] = if unscheduled {
                    &[PrintPhase::Initial]
                } else {
                    &[PrintPhase::Initial, PrintPhase::Recovery]
                };
                self.print_unscheduled(0..initial, init_phases, &scheduled)?;
                if let Some(sim) = self.simulation
                    && let InitPhrasing::Done = phrasing.init
                {
                    let initial = sim.stats.initial;
                    let generated = initial.map_or(sim.stats.states_generated, |i| i.0);
                    self.message(Message::SimulationInit(generated));
                }
                if let Some(init) = report.stats.init {
                    self.items.push(Item::InitDone(init));
                }
                let search_phases: &[PrintPhase] = if unscheduled {
                    &[PrintPhase::Search]
                } else {
                    &[PrintPhase::Search, PrintPhase::Recovery]
                };
                let mut cursor = initial;
                for &level in resolved.deepened {
                    let start = self.log.level_start(level.depth);
                    let start = start.map_or(cursor, |at| at.index().max(cursor));
                    self.print_unscheduled(cursor..start, search_phases, &scheduled)?;
                    self.items.push(Item::Deepening(level));
                    cursor = start;
                }
                self.print_unscheduled(cursor..self.log.len(), search_phases, &scheduled)?;
                if self.simulation.is_none() && messages.temporal.is_some() {
                    let passed = match phrasing.final_liveness {
                        FinalLiveness::NotReached => None,
                        FinalLiveness::Violated => Some(false),
                        FinalLiveness::Passed => Some(true),
                    };
                    if let Some(passed) = passed {
                        self.message(Message::SearchedLiveness(&report.stats));
                        match messages.cycle_search {
                            CycleSearch::Run => {
                                self.message(Message::CheckingLiveness(&report.stats));
                                if passed {
                                    self.message(Message::LivenessChecked);
                                }
                            }
                            CycleSearch::Skip => {}
                        }
                    }
                }
                if unscheduled {
                    let row = states.0.first();
                    self.failure(verdict, recorded.message, row, recorded.trace, init)?;
                    self.print(0..self.log.len(), &[PrintPhase::Recovery])?;
                } else {
                    self.recorded(recorded, states)?;
                }
            }
        }
        self.phase(PrintPhase::Liveness)?;
        if let Some(property) = &messages.also_violated {
            self.message(Message::AlsoViolated(property));
        }
        if let Some(unresolved) = resolved.unresolved() {
            self.message(Message::Unresolved(unresolved));
        }
        if let Some(sim) = self.simulation {
            self.walked(sim, verdict, resolved);
            return Ok(());
        }
        if let Counterexample::Lasso(_) = Counterexample::of(verdict) {
            self.message(Message::LivenessChecked);
        }
        if resolved.code == 0
            && resolved
                .dfid
                .is_none_or(|dfid| dfid.tlc_completed(&report.stats))
        {
            self.message(Message::Completed);
        }
        self.phase(PrintPhase::Replay)?;
        self.placed(resolved, init, report);
        if !self.placed.iter().all(|placed| *placed) {
            return Err(TranscriptError::UnplacedPrint);
        }
        if let Some(stats) = &resolved.stats {
            // TLC prints no coverage of a search that ended with no totals
            if let Some(coverage) = a.coverage() {
                self.items.push(Item::Coverage(coverage));
            }
            self.items.push(Item::Summary(stats));
            if (resolved.code == 0 || quiet_replay(verdict))
                && let Some((mean, min, max, p95)) =
                    messages.outdegree.as_ref().and_then(|o| o.summary())
            {
                self.message(Message::Outdegree(mean, min, max, p95));
            }
        }
        Ok(())
    }

    /// Closes a simulation, which TLC does before the checks where a behavior failed
    fn walked(&mut self, simulation: &'a Simulation, verdict: &Verdict, resolved: &Resolved<'_>) {
        let stats = &simulation.stats;
        if stats.initial.is_none()
            && let WalkStoppedInInit::Silent = Phrasing::of(verdict).walk_stopped_in_init
        {
            return;
        }
        let checks = self
            .checks_at
            .filter(|_| stats.failing_trace.is_some())
            .map(|at| self.items.split_off(at));
        self.message(Message::Walked(Walked {
            simulation,
            code: resolved.code,
            lasso: matches!(Counterexample::of(verdict), Counterexample::Lasso(_)),
            unresolved: resolved.unresolved().is_some(),
        }));
        self.items.extend(checks.into_iter().flatten());
    }

    /// The failures of TLC's `-continue`, each after the prints before it
    fn streamed(
        &mut self,
        answer: &'a Answer,
        report: &'a Report,
        failures: &'a [ContinueFailure],
    ) -> Result<(), TranscriptError> {
        let (initial, later) = failures.split_at(failures.partition_point(|f| f.initial()));
        let init_end = self.log.initial_end().index();
        let mut cursor = 0;
        for (phase, failures, end, count) in [
            (PrintPhase::Initial, initial, init_end, report.stats.init),
            (PrintPhase::Search, later, self.log.len(), None),
        ] {
            for f in failures {
                let before = f.display.as_ref().map_or(end, |d| d.before.index());
                self.print(cursor..before.max(cursor), &[phase])?;
                cursor = before.max(cursor);
                self.continued(
                    answer,
                    f,
                    report.init_diagnostic.as_ref(),
                    report.messages.evaluation.as_deref(),
                )?;
            }
            self.print(cursor..end.max(cursor), &[phase])?;
            cursor = end.max(cursor);
            if let Some(count) = count {
                self.items.push(Item::InitDone(count));
            }
        }
        // those after a failure the search stopped at came with its trace
        if self.checked {
            return Ok(());
        }
        self.recorded(
            Recorded {
                verdict: answer.verdict(),
                message: "",
                trace: None,
                loop_source: None,
                init: None,
                warn_stuttering: false,
                checks: answer.checks(),
                events: answer.events(),
                headed: false,
            },
            States(Vec::new()),
        )
    }

    fn continued(
        &mut self,
        answer: &'a Answer,
        f: &'a ContinueFailure,
        init: Option<&'a InitDiagnostic>,
        replay: Option<&'a EvaluationDiagnostic>,
    ) -> Result<(), TranscriptError> {
        let rows = States::of_failure(answer, f.trace.as_ref(), shown_by(f), self.rows)?;
        if f.initial()
            && let Some(display) = &f.display
        {
            // TLC evaluates an initial state's ALIAS before the error that shows the state
            display.first.prints().try_for_each(|at| self.place(at))?;
        }
        match &f.kind {
            K::Invariant(name) if f.depth == 1 => {
                return self.initial(InitCheck::Invariant(name), rows.0.first());
            }
            K::Invariant(name) => self.failed(Failure::Invariant(name)),
            K::Deadlock => self.failed(Failure::Deadlock),
            K::InvariantError {
                name,
                message: error,
                at: ContinueRaise::Initial(_),
            } => self.failed(Failure::InitRaised {
                during: Raising::Invariant(name),
                error,
                diagnostic: init,
            }),
            K::InitError { message: error, .. } => self.failed(Failure::InitRaised {
                during: Raising::Init,
                error,
                diagnostic: init,
            }),
            K::InvariantError {
                name,
                message: error,
                at: ContinueRaise::Kept { .. } | ContinueRaise::Pruned { .. },
            } => self.failed(Failure::InvariantRaised { name, error }),
            K::NextError { message, .. } => self.failed(Failure::NextRaised(message)),
            K::InitIncomplete { message } => {
                let row = rows.0.first().ok_or(TranscriptError::MissingRow)?;
                self.failed(Failure::InitIncomplete {
                    message: message.clone(),
                    state: Some(row.variables.clone()),
                });
            }
        }
        if !f.initial() {
            if let Some(display) = &f.display {
                self.walk_again(answer, f, init, display.first.events(), rows)?;
            } else if !rows.0.is_empty() {
                self.behavior(rows, f.trace.as_ref());
            }
        }
        if let K::InvariantError {
            message,
            at: ContinueRaise::Kept { .. } | ContinueRaise::Pruned { .. },
            ..
        } = &f.kind
        {
            self.failed(Failure::NextRaised(message));
            self.repeated_behavior(answer, f)?;
        }
        for again in &f.diagnostics {
            let name = &again.name;
            let alias = again.display.as_ref().and_then(RepeatedDisplay::alias);
            let rows = States::of_failure(answer, Some(&again.trace), alias, self.rows)?;
            if let Some(RepeatedDisplay::Initial { prints, .. }) = &again.display {
                self.items.extend(prints.iter().map(|values| Item::Print {
                    phase: PrintPhase::Replay,
                    values,
                }));
            }
            if f.initial() {
                self.initial(InitCheck::Invariant(name), rows.0.first())?;
                continue;
            }
            self.failed(Failure::Invariant(name));
            match &again.display {
                Some(RepeatedDisplay::Trace(d)) => {
                    self.walk_again(answer, f, None, d.first.events(), rows)?;
                }
                Some(RepeatedDisplay::Initial { .. }) | None => {
                    self.behavior(rows, Some(&again.trace));
                }
            }
        }
        if let Some(diagnostic) = replay
            && raised_in_search(&f.kind)
        {
            // TLC evaluates the liveness step and replays the raising step, printing as it goes,
            // before it reports the error again
            self.print(
                0..self.log.len(),
                &[PrintPhase::Liveness, PrintPhase::Replay],
            )?;
            let error = &diagnostic.fault;
            if let K::InvariantError { name, .. } = &f.kind {
                self.failed(Failure::InvariantRaised { name, error });
                self.repeated_behavior(answer, f)?;
            }
            if matches!(diagnostic.stack, DiagnosticStack::Nested(_)) {
                self.failed(Failure::NextRaised(error));
            }
            self.repeated_behavior(answer, f)?;
            self.message(Message::Stack(Stack::Caught(diagnostic)));
        }
        Ok(())
    }

    fn behavior(&mut self, rows: States<'a>, trace: Option<&'a Trace>) {
        self.items.push(Item::Behavior(Behavior::Prefix));
        self.items.extend(rows.0.into_iter().map(Item::Row));
        if let Some(met) = trace.and_then(|t| t.recovery.as_ref()?.unshown.as_ref())
            && met.printed
        {
            self.message(Message::Unrecovered(Interruption::Raised(&met.error)));
        }
    }

    /// One trace TLC printed for a failure `-continue` went on from
    fn walk_again(
        &mut self,
        answer: &'a Answer,
        f: &'a ContinueFailure,
        init: Option<&'a InitDiagnostic>,
        events: &'a [OutputEvent<PrintAt>],
        rows: States<'a>,
    ) -> Result<(), TranscriptError> {
        // only the trace the search stopped at has the checks after it
        let checking = |e: &OutputEvent<_>| matches!(e, OutputEvent::Checking);
        let checks = match events.iter().any(checking) {
            true => answer.checks(),
            false => &[],
        };
        self.recorded(
            Recorded {
                verdict: answer.verdict(),
                message: "",
                trace: f.trace.as_ref(),
                loop_source: None,
                init,
                warn_stuttering: false,
                checks,
                events,
                headed: true,
            },
            rows,
        )
    }

    fn repeated_behavior(
        &mut self,
        answer: &'a Answer,
        f: &'a ContinueFailure,
    ) -> Result<(), TranscriptError> {
        let rows = States::of_failure(answer, f.trace.as_ref(), shown_by(f), self.rows)?;
        match f.display.as_ref().and_then(|d| d.repeated.as_ref()) {
            Some(again) => self.walk_again(answer, f, None, again.events(), rows)?,
            None => self.behavior(rows, f.trace.as_ref()),
        }
        Ok(())
    }

    /// Places a failure, its trace and the checks after it by the finalizers' events
    fn recorded(&mut self, input: Recorded<'a>, states: States<'a>) -> Result<(), TranscriptError> {
        let Recorded {
            verdict,
            message,
            trace,
            loop_source,
            init,
            warn_stuttering,
            checks,
            events,
            headed,
        } = input;
        let phrasing = Phrasing::of(verdict);
        let alone = self.simulation.is_some_and(|w| w.depth == i32::MAX as u64)
            && !matches!(Counterexample::of(verdict), Counterexample::Lasso(_));
        let in_header = self.simulation.is_some_and(|w| w.stats.initial.is_none())
            || matches!(
                trace.and_then(Trace::failure),
                Some(
                    TraceFailure::Invariant(InvariantSite::InitialState)
                        | TraceFailure::InitialProperty
                )
            );
        let mut rows = states.0.into_iter().peekable();
        let mut pending = None;
        let mut header = false;
        let mut threw = false;
        for event in events {
            match event {
                OutputEvent::Header => {
                    if header {
                        return Err(TranscriptError::InvalidHeader);
                    }
                    header = true;
                    match phrasing.header {
                        Header::Failure => {
                            self.failure(verdict, message, rows.peek(), trace, init)?;
                        }
                        Header::EachItem => {}
                    }
                }
                OutputEvent::Behavior => {
                    self.items.push(Item::Behavior(match alone {
                        true => Behavior::ErrorState,
                        false => phrasing.behavior,
                    }));
                }
                OutputEvent::Print(at) => self.emit_print(*at)?,
                OutputEvent::Row => {
                    let row = rows.next().ok_or(TranscriptError::MissingRow)?;
                    let last = rows.peek().is_none();
                    let from = self.items.len();
                    if last || !alone {
                        if let (Some(fault), false) = (row.fault, threw) {
                            self.message(Message::Unwritten {
                                number: row.number,
                                fault,
                            });
                        }
                        self.items.push(Item::Row(TraceRow {
                            in_header,
                            alone,
                            ..row
                        }));
                    }
                    if last && let Counterexample::Lasso(lasso) = Counterexample::of(verdict) {
                        self.close_loop(lasso, loop_source, warn_stuttering)?;
                    }
                    if threw {
                        let past = self.items.split_off(from).into_iter();
                        self.items
                            .extend(past.map(|item| Item::PastThrow(Box::new(item))));
                    }
                    if last {
                        self.checks_at = Some(self.items.len());
                    }
                }
                OutputEvent::Interrupted => {
                    let recovery = trace.and_then(|t| t.recovery.as_ref());
                    let met = match recovery {
                        Some(r)
                            if let Some(error) = (r.unshown.as_ref().map(|u| &u.error))
                                .or(r.rebuild_error.as_ref()) =>
                        {
                            Interruption::Raised(error)
                        }
                        Some(r)
                            if let TraceRecoveryOutcome::FailedLikeTlc(f) = r.decided.outcome()
                                && f.kind() == RecoveryFailureKind::TooManyNextStates =>
                        {
                            Interruption::TooManyNextStates
                        }
                        Some(r)
                            if let TraceRecoveryOutcome::FailedLikeTlc(f) = r.decided.outcome()
                                && f.kind() == RecoveryFailureKind::NoMatchingInitialState =>
                        {
                            Interruption::MissingInitialState
                        }
                        _ => Interruption::MissingState,
                    };
                    self.message(Message::Unrecovered(met));
                    // TLC prints no state past the one it could not rebuild, though the trace the
                    // search found may hold more
                    let unprinted = rows.by_ref();
                    match met {
                        Interruption::MissingInitialState => {
                            self.items.push(Item::Unprinted(unprinted.collect()));
                        }
                        Interruption::Raised(_)
                        | Interruption::TooManyNextStates
                        | Interruption::MissingState => unprinted.for_each(drop),
                    }
                }
                OutputEvent::Threw => {
                    let row = rows.peek().ok_or(TranscriptError::MissingRow)?;
                    let fault = row.fault.filter(|f| f.throws());
                    let fault = fault.ok_or(TranscriptError::InvalidRow)?;
                    let number = row.number;
                    self.message(Message::Unwritten { number, fault });
                    self.threw = Some(self.items.len());
                    threw = true;
                }
                OutputEvent::Checking => {
                    self.checked = true;
                    self.checks_at.get_or_insert(self.items.len());
                    if pending.replace(checks.iter()).is_some() {
                        return Err(TranscriptError::MissingCheck);
                    }
                }
                OutputEvent::Checked => {
                    let check = pending.as_mut().and_then(Iterator::next);
                    self.items
                        .push(Item::Check(check.ok_or(TranscriptError::MissingCheck)?));
                }
            }
        }
        let refused = |p: &PostconditionOutcome| matches!(p.held, PostconditionHeld::Refused(_));
        if self.simulation.is_none() && checks.iter().any(refused) {
            return Err(TranscriptError::RefusedCheck);
        }
        if pending.map_or(checks.len(), |left| left.len()) != 0 {
            return Err(TranscriptError::MissingCheck);
        }
        if headed && !header {
            return Err(TranscriptError::InvalidHeader);
        }
        if rows.peek().is_some() && !state_in_message(verdict) {
            return Err(TranscriptError::MissingRow);
        }
        Ok(())
    }

    fn close_loop(
        &mut self,
        lasso: &'a Lasso,
        source: Option<&'a str>,
        warn: bool,
    ) -> Result<(), TranscriptError> {
        let invalid = TranscriptError::MissingLoopTarget;
        let state = lasso.stem.checked_add(1).ok_or(invalid)?;
        if lasso.cycle == 0 || lasso.json["back_to"]["state"].as_u64() != Some(state) {
            return Err(invalid);
        }
        let action = lasso.back_action().ok_or(invalid)?;
        self.items.push(Item::Ending(if lasso.cycle == 1 {
            TraceEnding::Stutters {
                number: state.checked_add(1).ok_or(invalid)?,
                warn,
            }
        } else {
            TraceEnding::BackTo {
                state,
                action,
                source,
            }
        }));
        Ok(())
    }

    fn initial(
        &mut self,
        check: InitCheck<'a>,
        row: Option<&TraceRow<'_>>,
    ) -> Result<(), TranscriptError> {
        let row = row.ok_or(TranscriptError::MissingRow)?;
        self.failed(Failure::Initial {
            check,
            state: row.variables.clone(),
        });
        Ok(())
    }

    /// Why the check failed, with the initial state `row` where that is what failed
    fn failure(
        &mut self,
        verdict: &'a Verdict,
        message: &'a str,
        row: Option<&TraceRow<'a>>,
        trace: Option<&Trace>,
        init: Option<&'a InitDiagnostic>,
    ) -> Result<(), TranscriptError> {
        let state = || {
            let row = row.ok_or(TranscriptError::MissingRow)?;
            Ok(row.variables.clone())
        };
        let failure = match verdict {
            Verdict::Assumption {
                error: Some((expression, error)),
                ..
            } => Failure::AssumptionRaised { expression, error },
            Verdict::Assumption { error: None, .. } => Failure::AssumptionFalse(message),
            Verdict::SpecError { .. } => Failure::Spec(message),
            Verdict::TemporalError { failure, .. } => Failure::Tableau(failure),
            Verdict::NoNextAction => Failure::NoNextAction(message),
            Verdict::Violated { invariant }
                if self.simulation.is_some_and(|w| w.stats.initial.is_none())
                    || trace.and_then(Trace::failure)
                        == Some(TraceFailure::Invariant(InvariantSite::InitialState)) =>
            {
                return self.initial(InitCheck::Invariant(invariant), row);
            }
            Verdict::Violated { invariant } => Failure::Invariant(invariant),
            Verdict::Deadlock => Failure::Deadlock,
            Verdict::PropertyViolated { kind, property } => match kind {
                PropertyKind::Initial => return self.initial(InitCheck::Property(property), row),
                PropertyKind::Action => Failure::ActionProperty(property),
                PropertyKind::SafetyTemporal => Failure::TemporalProperty(property),
            },
            Verdict::LivenessViolated { properties, .. } => {
                self.failed(Failure::TemporalProperties(properties));
                self.items.push(Item::Behavior(Behavior::Counterexample));
                return Ok(());
            }
            Verdict::InvariantError {
                invariant: name,
                at: InvariantErrorAt::Successor(_),
                message: error,
            } => Failure::InvariantRaised { name, error },
            Verdict::ActionPropertyError {
                property: name,
                message: error,
                ..
            } => Failure::ActionPropertyRaised { name, error },
            Verdict::NextError { message, .. } if self.simulation.is_some() => {
                Failure::WalkRaised(message)
            }
            Verdict::NextError { message, .. } => Failure::NextRaised(message),
            Verdict::InvariantError {
                invariant: name,
                at: InvariantErrorAt::Initial(_),
                message: error,
            } if self.simulation.is_some() => Failure::WalkedInitRaised {
                name,
                error,
                state: state()?,
            },
            Verdict::InitError {
                at: InitStep::Incomplete,
                ..
            } => Failure::InitIncomplete {
                message: message.to_owned(),
                state: match self.simulation {
                    Some(_) => row.map(|row| row.variables.clone()),
                    None => Some(state()?),
                },
            },
            Verdict::InitError { message: error, .. }
            | Verdict::InvariantError {
                at: InvariantErrorAt::Initial(_),
                message: error,
                ..
            }
            | Verdict::InitPropertyError { message: error, .. } => Failure::InitRaised {
                during: Raising::Unsaid,
                error,
                diagnostic: init,
            },
            Verdict::InitTemporalError {
                error, reported, ..
            } => {
                self.failed(Failure::InitTemporalRaised {
                    error,
                    state: match reported {
                        None => row.map(|row| row.variables.clone()),
                        Some(_) => None,
                    },
                });
                // TLC's second pass over Init prints again, then goes on to a check that is
                // false there
                self.phase(PrintPhase::Replay)?;
                return match reported {
                    Some(InitReported::Invariant(name)) => {
                        self.initial(InitCheck::Invariant(name), row)
                    }
                    Some(InitReported::Property(name)) => {
                        self.initial(InitCheck::Property(name), row)
                    }
                    None => Ok(()),
                };
            }
            Verdict::LivenessError { error, .. } if self.simulation.is_some() => {
                Failure::WalkedAtomRaised(error)
            }
            Verdict::LivenessError { error, stacked, .. } => Failure::LivenessRaised {
                error,
                stacked: *stacked,
            },
            Verdict::Passed | Verdict::Continued(_) => return Err(TranscriptError::InvalidHeader),
        };
        self.failed(failure);
        Ok(())
    }

    /// Where TLC says the error was raised, after what evaluating Init again to place it printed
    fn placed(
        &mut self,
        resolved: &Resolved<'_>,
        init: Option<&'a InitDiagnostic>,
        report: &'a Report,
    ) {
        let verdict = resolved.answer.verdict();
        let replay = || match report.messages.evaluation.as_deref() {
            Some(diagnostic) if resolved.dfid.is_some() => Stack::Dfid(&diagnostic.stack),
            Some(diagnostic) => Stack::Caught(diagnostic),
            None => Stack::Unknown,
        };
        let phase = PrintPhase::Replay;
        let replayed = init_replay(verdict, init).iter();
        self.items
            .extend(replayed.map(|values| Item::Print { phase, values }));
        let of_init = || match init {
            Some(InitDiagnostic::Evaluation { diagnostic, .. }) => Stack::Caught(diagnostic),
            Some(InitDiagnostic::Predicate { stack, .. }) => Stack::Frames(stack),
            None => Stack::Unknown,
        };
        let stack = match verdict {
            Verdict::InvariantError {
                at: InvariantErrorAt::Successor(outcome),
                ..
            }
            | Verdict::NextError {
                keep_call_stack: KeepCallStack::Recorded(outcome),
                ..
            }
            | Verdict::ActionPropertyError {
                keep_call_stack: KeepCallStack::Recorded(outcome),
                ..
            } => match outcome {
                Replay::Raised { .. } => replay(),
                Replay::Deadlock => Stack::Frames(&[]),
                Replay::Quiet | Replay::Skipped | Replay::Violated(_) => return,
            },
            Verdict::NextError {
                message,
                keep_call_stack: KeepCallStack::Kept,
                ..
            }
            | Verdict::ActionPropertyError {
                message,
                keep_call_stack: KeepCallStack::Kept,
                ..
            } if message.exception().is_some() => replay(),
            Verdict::InitError {
                at: InitStep::Predicate | InitStep::State(..),
                ..
            }
            | Verdict::InvariantError {
                at: InvariantErrorAt::Initial(_),
                ..
            }
            | Verdict::InitPropertyError { .. } => of_init(),
            Verdict::Continued(_) => match of_init() {
                Stack::Unknown => return,
                stack => stack,
            },
            Verdict::Passed
            | Verdict::NoNextAction
            | Verdict::Deadlock
            | Verdict::Violated { .. }
            | Verdict::PropertyViolated { .. }
            | Verdict::LivenessViolated { .. }
            | Verdict::Assumption { .. }
            | Verdict::SpecError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::InitError { .. }
            | Verdict::NextError { .. }
            | Verdict::ActionPropertyError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::InitTemporalError { .. } => return,
        };
        self.message(Message::Stack(stack));
    }
}

/// Whether the transcript reports `verdict` as one failure with its own header. A pass has none,
/// and a continued search heads each of its failures apart
fn names_failure(verdict: &Verdict) -> bool {
    match verdict {
        Verdict::Passed | Verdict::Continued(_) => false,
        Verdict::NoNextAction
        | Verdict::Violated { .. }
        | Verdict::InvariantError { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. }
        | Verdict::NextError { .. }
        | Verdict::LivenessError { .. }
        | Verdict::InitError { .. }
        | Verdict::Assumption { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::InitTemporalError { .. }
        | Verdict::ActionPropertyError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::SpecError { .. } => true,
    }
}

/// Whether the message of an error on an initial state shows that state, which is then never
/// a listed row
fn state_in_message(verdict: &Verdict) -> bool {
    match verdict {
        Verdict::InitError { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::InitTemporalError { .. }
        | Verdict::InvariantError {
            at: InvariantErrorAt::Initial(_),
            ..
        } => true,
        Verdict::Passed
        | Verdict::Continued(_)
        | Verdict::NoNextAction
        | Verdict::Violated { .. }
        | Verdict::InvariantError {
            at: InvariantErrorAt::Successor(_),
            ..
        }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. }
        | Verdict::NextError { .. }
        | Verdict::LivenessError { .. }
        | Verdict::Assumption { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::ActionPropertyError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::SpecError { .. } => false,
    }
}

/// What Init printed again after it raised, as TLC evaluates it a second time before it reports
/// where. A pass that only places a failing check on an initial state repeats prints the
/// answer has, so those are published once
fn init_replay<'a>(verdict: &Verdict, diagnostic: Option<&'a InitDiagnostic>) -> &'a [Vec<String>] {
    match Phrasing::of(verdict).init {
        InitPhrasing::PredicateRaised => match diagnostic {
            Some(
                InitDiagnostic::Predicate { prints, .. }
                | InitDiagnostic::Evaluation { prints, .. },
            ) => prints,
            None => &[],
        },
        InitPhrasing::StateRaised | InitPhrasing::Done => &[],
    }
}

/// Whether a continued failure is an error the search raised, which TLC replays and reports
/// again
fn raised_in_search(kind: &K) -> bool {
    match kind {
        K::NextError { .. } | K::InvariantError { .. } => true,
        K::Invariant(_) | K::InitError { .. } | K::InitIncomplete { .. } | K::Deadlock => false,
    }
}

/// Whether the search failed on an error that TLC's replay did not raise again, after which it
/// closes as a finished search does
fn quiet_replay(verdict: &Verdict) -> bool {
    match verdict {
        Verdict::LivenessError { .. } => true,
        Verdict::InvariantError { at, .. } => match at {
            InvariantErrorAt::Successor(replay) => *replay == Replay::Quiet,
            InvariantErrorAt::Initial(_) => false,
        },
        Verdict::Continued(failures) => failures.iter().any(|f| match f.kind {
            K::InvariantError {
                at: ContinueRaise::Kept { replay, .. },
                ..
            } => replay == Replay::Quiet,
            K::InvariantError {
                at: ContinueRaise::Initial(_) | ContinueRaise::Pruned(_),
                ..
            }
            | K::Invariant(_)
            | K::InitError { .. }
            | K::InitIncomplete { .. }
            | K::Deadlock
            | K::NextError { .. } => false,
        }),
        Verdict::Passed
        | Verdict::NoNextAction
        | Verdict::Deadlock
        | Verdict::Violated { .. }
        | Verdict::PropertyViolated { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::Assumption { .. }
        | Verdict::SpecError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::InitError { .. }
        | Verdict::NextError { .. }
        | Verdict::ActionPropertyError { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::InitTemporalError { .. } => false,
    }
}

/// Where the spec writes the action that closes a violated liveness property's cycle
fn loop_source<'a>(messages: &'a CheckMessages, verdict: &'a Verdict) -> Option<&'a str> {
    let Verdict::LivenessViolated { lasso, .. } = verdict else {
        return None;
    };
    let action = lasso.json["back_to"]["action"].as_str()?;
    messages.diagnostic_actions.get(action)?.as_deref()
}

/// The action a trace row shows: the call with its arguments where the row has one, as TLC
/// names a parameterized action
fn shown_action(row: &serde_json::Value) -> Option<&str> {
    row.get("call").unwrap_or(&row["action"]).as_str()
}

/// Each variable of a state's text by name, with its lines. A value runs on over indented
/// lines, while an ALIAS's `_format` writes each variable on lines of its own, which TLC
/// diffs one by one
fn fields(variables: &str) -> Vec<(String, String)> {
    let name = |line: &str| {
        let name = line.split_once(" = ").map_or(line, |(name, _)| name);
        name.trim().to_owned()
    };
    let mut out: Vec<(String, String)> = Vec::new();
    for line in variables.split_inclusive('\n') {
        match (line.strip_prefix("/\\ "), out.last_mut()) {
            (Some(rest), _) => out.push((name(rest), line.into())),
            (None, Some((_, text))) if line.starts_with(char::is_whitespace) => text.push_str(line),
            (None, _) => out.push((name(line), line.into())),
        }
    }
    out
}

/// The rows TLC shows the trace of `f` by, where the cfg has an ALIAS or `-view`
pub(super) fn shown_by(f: &ContinueFailure) -> Option<&AliasedTrace> {
    f.display.as_ref().and_then(|d| d.first.alias())
}

/// The states of a failure `check --continue` went on past, where `-difftrace` keeps only what
/// changed in some of them. No other trace is told apart from its text
pub(super) fn diffed_failure<'a>(
    resolved: &Resolved<'a>,
    f: &'a ContinueFailure,
) -> Option<Vec<TraceRow<'a>>> {
    match resolved.rows {
        Rows::Bare | Rows::Full => return None,
        Rows::DiffBetween | Rows::DiffRest => {}
    }
    let trace = f.trace.as_ref().filter(|_| f.depth > 1);
    let states = States::of_failure(resolved.answer, trace, shown_by(f), resolved.rows).ok()?;
    Some(states.0).filter(|rows| !rows.is_empty())
}

struct States<'a>(Vec<TraceRow<'a>>);

impl<'a> States<'a> {
    /// The states of the answer's trace as the check prints them, with only what changed
    /// where `-difftrace` asks for that
    fn shown(resolved: &'a Resolved<'_>) -> Option<Self> {
        let trace = match resolved.answer {
            Answer::Finished(r) => r.report.trace.as_ref(),
            Answer::Settled(_) => None,
        };
        let states = Self::with_trace(resolved.answer, trace, resolved.answer.alias())?;
        Some(states.diffed(resolved.rows))
    }

    /// These states with only what changed in the ones `rows` diffs
    fn diffed(mut self, rows: Rows) -> Self {
        let whole_last = match rows {
            Rows::Bare | Rows::Full => return self,
            Rows::DiffBetween => true,
            Rows::DiffRest => false,
        };
        let last = self.0.len().saturating_sub(1);
        let lines: Vec<_> = self.0.iter().map(|s| fields(&s.variables)).collect();
        for (i, state) in self.0.iter_mut().enumerate().skip(1) {
            if i < last || !whole_last {
                let changed = lines[i].iter().filter(|f| !lines[i - 1].contains(f));
                state.variables = changed.map(|(_, text)| text.as_str()).collect();
            }
        }
        self
    }

    /// The states of a continued failure's `trace` by the rows of `alias`, as `shown`
    fn of_failure(
        answer: &'a Answer,
        trace: Option<&'a Trace>,
        alias: Option<&'a AliasedTrace>,
        shown: Rows,
    ) -> Result<Self, TranscriptError> {
        let alias = alias.filter(|_| trace.is_some());
        Self::with_trace(answer, trace, alias)
            .map(|states| states.diffed(shown))
            .ok_or(TranscriptError::InvalidRow)
    }

    // read structured rows, never state boundaries inferred from user text. A state TLC could
    // not rebuild has no ALIAS row: it keeps its variables, and the schedule never shows it
    fn with_trace(
        answer: &'a Answer,
        trace: Option<&'a Trace>,
        alias: Option<&'a AliasedTrace>,
    ) -> Option<Self> {
        let mut rows = Self(Vec::new());
        let alias = alias.map(|alias: &AliasedTrace| &alias.rows);
        let mut displayed = alias.into_iter().flatten();
        let mut extend = |value: &'a serde_json::Value| {
            for row in value.as_array()? {
                let number = row["state"].as_u64()?;
                let action = shown_action(row)?;
                let source = match answer {
                    Answer::Finished(r) => {
                        let messages = &r.report.messages;
                        let initial = messages.initial_action.as_ref().filter(|_| number == 1);
                        match initial {
                            Some(init) => Some(ActionSource {
                                name: &init.name,
                                at: &init.at,
                            }),
                            None => (messages.diagnostic_actions)
                                .get(row["action"].as_str()?)
                                .and_then(Option::as_deref)
                                .map(|at| ActionSource { name: action, at }),
                        }
                    }
                    Answer::Settled(_) => None,
                };
                if number != rows.0.len() as u64 + 1 {
                    return None;
                }
                let displayed = displayed.next();
                let variables = if let Some(row) = displayed {
                    let mut text = row.shown.text.clone();
                    if !matches!(row.kind, warpspec_interp::DisplayKind::Formatted)
                        && !text.is_empty()
                    {
                        text.push('\n');
                    }
                    text
                } else {
                    let vars = row["tla"].as_object()?;
                    let prefix = if vars.len() > 1 { "/\\ " } else { "" };
                    let mut text = String::new();
                    for (k, v) in vars {
                        text.push_str(&format!("{prefix}{k} = {}\n", v.as_str()?));
                    }
                    text
                };
                rows.0.push(TraceRow {
                    number,
                    action,
                    source,
                    variables,
                    in_header: false,
                    alone: false,
                    fault: displayed.and_then(DisplayRow::fault),
                });
            }
            Some(())
        };
        if let Verdict::LivenessViolated { lasso, .. } = answer.verdict() {
            if lasso.json["stem"].as_array()?.len() as u64 != lasso.stem
                || lasso.json["cycle"].as_array()?.len() as u64 != lasso.cycle
            {
                return None;
            }
            extend(&lasso.json["stem"])?;
            extend(&lasso.json["cycle"])?;
            if alias.is_some_and(|shown| shown.len() != rows.0.len()) {
                return None;
            }
        } else if let Some(t) = trace {
            extend(&t.json["trace"])?;
            if alias.is_some_and(|shown| !covers_trace(t, shown.len(), rows.0.len())) {
                return None;
            }
        } else if alias.is_some_and(|shown| !shown.is_empty()) {
            return None;
        }
        let needs_state = match answer.verdict() {
            Verdict::Violated { .. }
            | Verdict::PropertyViolated { .. }
            | Verdict::Deadlock
            | Verdict::LivenessViolated { .. } => true,
            Verdict::InitError {
                at: InitStep::Incomplete,
                ..
            } => answer.simulation().is_none(),
            Verdict::Passed
            | Verdict::NoNextAction
            | Verdict::Assumption { .. }
            | Verdict::SpecError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::InvariantError { .. }
            | Verdict::InitError { .. }
            | Verdict::NextError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::ActionPropertyError { .. }
            | Verdict::InitPropertyError { .. }
            | Verdict::InitTemporalError { .. }
            | Verdict::Continued(_) => false,
        };
        // an ALIAS whose first record TLC fails to print leaves no row
        let unshown = trace
            .and_then(|t| t.recovery.as_ref())
            .is_some_and(|r| r.unshown.is_some());
        (!rows.0.is_empty() || !needs_state || unshown).then_some(rows)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::report::Output;
    use crate::report::render::json::rebuild_error;
    use warpspec_abi::finalization::CheckKind;
    use warpspec_interp::{FinalReport, PrintEntry};

    fn prepare<'a>(
        log: &'a PrintLog,
        verdict: &'a Verdict,
        events: &'a [OutputEvent<PrintAt>],
        checks: &'a [PostconditionOutcome],
    ) -> Result<OrderedTranscript<'a>, TranscriptError> {
        let mut out = Builder::new(log, None);
        out.recorded(
            Recorded {
                verdict,
                message: "",
                trace: None,
                loop_source: None,
                init: None,
                warn_stuttering: false,
                checks,
                events,
                headed: !matches!(verdict, Verdict::Passed),
            },
            States(vec![]),
        )?;
        Ok(out.finish())
    }

    fn check(held: PostconditionHeld) -> PostconditionOutcome {
        PostconditionOutcome {
            kind: CheckKind::Postcondition,
            name: "Done".into(),
            at: "Order".into(),
            held,
        }
    }

    /// A log of one print of each value, in the phase beside it
    fn log(prints: &[(PrintPhase, &str)]) -> PrintLog {
        let entry = |&(phase, value): &(PrintPhase, &str)| PrintEntry {
            phase,
            values: vec![value.to_owned()],
        };
        prints.iter().map(entry).collect()
    }

    fn places(log: &PrintLog) -> Vec<PrintAt> {
        log.within(0..log.len()).map(|(at, _)| at).collect()
    }

    #[test]
    fn a_print_stands_among_the_events_that_name_it() {
        let log = log(&[
            (PrintPhase::Recovery, "recovered"),
            (PrintPhase::Checks, "checked"),
        ]);
        let [recovered, checked] = places(&log)[..] else {
            panic!("two prints")
        };
        let events = [
            OutputEvent::Header,
            OutputEvent::Print(recovered),
            OutputEvent::Checking,
            OutputEvent::Print(checked),
            OutputEvent::Checked,
        ];
        let checks = [check(PostconditionHeld::True)];
        let verdict = Verdict::NoNextAction;
        let transcript = prepare(&log, &verdict, &events, &checks).unwrap();
        let in_phase = |phase| transcript.prints_in(phase).flatten().collect::<Vec<_>>();
        assert_eq!(in_phase(PrintPhase::Recovery), ["recovered"]);
        assert_eq!(in_phase(PrintPhase::Checks), ["checked"]);
        assert_eq!(
            transcript.prints().flatten().collect::<Vec<_>>(),
            ["recovered", "checked"]
        );
        // a place past the log is evidence that disagrees with itself
        let short = PrintLog::default();
        assert_eq!(
            prepare(&short, &verdict, &events, &checks).err(),
            Some(TranscriptError::MissingPrint)
        );
    }

    #[test]
    fn an_unplaced_print_returns_an_error() {
        let mut answer = unrebuilt("TRUE");
        answer.prepare(false).unwrap();
        let Answer::Finished(result) = &mut answer else {
            unreachable!()
        };
        result.report.prints = log(&[(PrintPhase::Checks, "stray")]);
        let output = Output::default();
        let resolved = answer.resolve(&output).unwrap();
        assert_eq!(
            OrderedTranscript::of(&resolved).err(),
            Some(TranscriptError::UnplacedPrint)
        );
    }

    #[test]
    fn a_live_opening_is_left_out_of_the_answer_and_of_a_stop() {
        let startup = log(&[
            (PrintPhase::Constants, "constant"),
            (PrintPhase::Assumptions, "assume"),
        ]);
        let later = vec!["init".to_owned()];
        let messages = CheckMessages::default();
        let opening =
            OrderedTranscript::before_search(&startup, &messages, Explores::Graph).unwrap();
        assert!(
            matches!(
                opening.items(),
                [
                    Item::Print {
                        phase: PrintPhase::Constants,
                        ..
                    },
                    Item::Message(Message::Startup(_)),
                    Item::Print {
                        phase: PrintPhase::Assumptions,
                        ..
                    },
                    Item::Message(Message::ComputingInit),
                ]
            ),
            "{:?}",
            opening.items()
        );
        let mut live = LiveTranscript::default();
        let mut answer =
            OrderedTranscript::before_search(&startup, &messages, Explores::Graph).unwrap();
        answer.items.push(Item::Print {
            phase: PrintPhase::Initial,
            values: &later,
        });
        answer.items.push(Item::Message(Message::SimulationInit(1)));
        answer.items.push(Item::InitDone(InitCount::default()));
        assert_eq!(live.rest_prints(&answer).count(), 3);
        live.show(&opening);
        assert!(live.count_init() && !live.count_init());
        assert_eq!(live.rest_prints(&answer).collect::<Vec<_>>(), [&later]);
        assert_eq!(live.rest(&answer).count(), 1);
    }

    /// The answer to a search that finds `x = 1` and whose register then stops the printer from
    /// rebuilding that step: `next` decides whether the worker's own walk rebuilds it. The
    /// ALIAS is on the one state the printer shows
    fn unrebuilt(next: &str) -> Answer {
        let dir = tempfile::tempdir().unwrap();
        let [spec, cfg] = ["Unrebuilt.tla", "Unrebuilt.cfg"].map(|name| dir.path().join(name));
        let module = format!(
            "---- MODULE Unrebuilt ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
             ASSUME TLCSet(1, 0)\nInit == x = 0\nNext == x = 0 /\\ {next} /\\ x' = 1\n\
             Inv == x = 0\nShown == [shown |-> x]\n====\n"
        );
        std::fs::write(&spec, module).unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Shown\n").unwrap();
        let mut report =
            warpspec_interp::check(&spec, &cfg, &Default::default(), Default::default()).unwrap();
        Answer::Finished(Box::new(FinalReport {
            finalized: report.finalized.take().unwrap(),
            report,
            simulation: None,
        }))
    }

    #[test]
    fn a_state_tlc_could_not_rebuild_has_no_alias_and_is_not_shown() {
        for (next, rebuild) in [
            ("TLCGet(1) = 0 /\\ TLCSet(1, 1)", "null_successor"),
            (
                "TLCSet(1, TLCGet(1) + 1) /\\ TLCGet(1) # 2",
                "recovered_null",
            ),
        ] {
            for json in [false, true] {
                let mut answer = unrebuilt(next);
                answer.prepare(json).unwrap();
                let Answer::Finished(result) = &answer else {
                    unreachable!()
                };
                let trace = result.report.trace.as_ref().unwrap();
                let states = trace.json["trace"].as_array().unwrap();
                assert_eq!(rebuild_error(trace), Some(rebuild));
                assert_eq!((answer.alias().unwrap().rows.len(), states.len()), (1, 2));
                let output = Output::default();
                let resolved = answer.resolve(&output).unwrap();
                assert_eq!(resolved.code, 12);
                let transcript = OrderedTranscript::of(&resolved).expect(rebuild);
                let after_failure: Vec<_> = (transcript.items().iter())
                    .skip_while(|i| !matches!(i, Item::Message(Message::Failed(_))))
                    .collect();
                assert!(
                    matches!(
                        &after_failure[..],
                        [
                            Item::Message(Message::Failed(Failure::Invariant("Inv"))),
                            Item::Behavior(Behavior::Prefix),
                            Item::Row(TraceRow { number: 1, variables, .. }),
                            Item::Message(Message::Unrecovered(Interruption::MissingState)),
                            Item::Summary(_),
                        ] if variables == "shown = 0\n"
                    ),
                    "{rebuild}: {after_failure:?}"
                );
            }
        }
    }

    /// Only a step TLC could not rebuild may leave a state without its ALIAS
    #[test]
    fn a_missing_or_extra_alias_row_is_no_transcript() {
        let of = |edit: fn(&mut FinalReport)| {
            let mut answer = unrebuilt("TLCGet(1) = 0 /\\ TLCSet(1, 1)");
            answer.prepare(false).unwrap();
            let Answer::Finished(result) = &mut answer else {
                unreachable!()
            };
            edit(result);
            let output = Output::default();
            let resolved = answer.resolve(&output).unwrap();
            OrderedTranscript::of(&resolved).err()
        };
        assert_eq!(of(|_| {}), None);
        // without a failed recovery, every state was rebuilt
        assert_eq!(
            of(|r| r.report.trace.as_mut().unwrap().recovery = None),
            Some(TranscriptError::InvalidRow)
        );
        assert_eq!(
            of(|r| {
                let rows = &mut r.finalized.alias.as_mut().unwrap().rows;
                rows.resize(3, rows[0].clone());
            }),
            Some(TranscriptError::InvalidRow)
        );
    }

    #[test]
    fn missing_display_row() {
        assert_eq!(
            prepare(
                &PrintLog::default(),
                &Verdict::Deadlock,
                &[OutputEvent::Header, OutputEvent::Behavior, OutputEvent::Row],
                &[]
            )
            .err(),
            Some(TranscriptError::MissingRow)
        );
    }

    #[test]
    fn excess_checked_event() {
        assert_eq!(
            prepare(
                &PrintLog::default(),
                &Verdict::Passed,
                &[OutputEvent::Checking, OutputEvent::Checked],
                &[]
            )
            .err(),
            Some(TranscriptError::MissingCheck)
        );
    }

    #[test]
    fn header_on_pass() {
        assert_eq!(
            prepare(
                &PrintLog::default(),
                &Verdict::Passed,
                &[OutputEvent::Header],
                &[]
            )
            .err(),
            Some(TranscriptError::InvalidHeader)
        );
    }

    #[test]
    fn refused_outcome() {
        assert_eq!(
            prepare(
                &PrintLog::default(),
                &Verdict::Passed,
                &[OutputEvent::Checking, OutputEvent::Checked],
                &[check(PostconditionHeld::Refused("unsupported".into()))]
            )
            .err(),
            Some(TranscriptError::RefusedCheck)
        );
    }

    #[test]
    fn missing_loop_target() {
        let lasso = Lasso {
            stem: 0,
            cycle: 2,
            json: serde_json::json!({"back_to":{"state":1}}),
        };
        assert_eq!(
            Builder::new(&PrintLog::default(), None).close_loop(&lasso, None, false),
            Err(TranscriptError::MissingLoopTarget)
        );
    }

    #[test]
    fn continue_policies_order_the_same_print_log_identically_without_splicing() {
        let dir = tempfile::tempdir().unwrap();
        let [spec, cfg] = ["Cont.tla", "Cont.cfg"].map(|name| dir.path().join(name));
        let module = r#"---- MODULE Cont ----
EXTENDS Naturals, TLC
CONSTANT C
VARIABLE x
P(s) == PrintT(s)
Named == IF P("const") THEN 1 ELSE 2
ASSUME P("assume")
Init == P("init") /\ x = 0
Step == x < 2 /\ P(<<"next", x>>) /\ x' = x + 1
StepRaise == P(<<"next", x>>) /\ x' = IF x = 1 THEN 1 \div 0 ELSE x + 1
InvOne == P(<<"inv", x>>) /\ x # 1
Shown == [x |-> x, seen |-> P(<<"alias", x>>)]
Done == P("post") /\ TLCGet("diameter") > 0
====
"#;
        std::fs::write(&spec, module).unwrap();

        let run = |cfg_text: &str, policy: ContinueExitPolicy| -> (PrintLog, Vec<Vec<String>>) {
            std::fs::write(&cfg, cfg_text).unwrap();
            let opts = warpspec_interp::Options {
                continue_search: true,
                continue_policy: policy,
                ..Default::default()
            };
            let report = warpspec_interp::startup(
                &spec,
                &cfg,
                warpspec_interp::RunConfig::recorded(opts, Default::default()),
                |outcome| match outcome {
                    warpspec_interp::StartupOutcome::Ready(ready) => {
                        let (searched, exit) = ready.search()?;
                        searched.finish(exit)
                    }
                    warpspec_interp::StartupOutcome::Settled(_) => panic!("settled at startup"),
                },
            )
            .unwrap();
            let log = report.report.prints.clone();
            let mut answer = Answer::Finished(Box::new(report));
            answer.prepare(false).unwrap();
            let output = Output {
                continued: Some(policy),
                ..Output::default()
            };
            let resolved = answer.resolve(&output).unwrap();
            let transcript = OrderedTranscript::of(&resolved).unwrap();
            (log, transcript.prints().cloned().collect())
        };

        // continued violation with ALIAS and POSTCONDITION: every phase stays in order across
        // both policies without splicing
        let alias_cfg = "CONSTANT C <- Named\nCHECK_DEADLOCK FALSE\nINIT Init\nNEXT Step\n\
                         INVARIANT InvOne\nALIAS Shown\nPOSTCONDITION Done\n";
        let (log, check_prints) = run(alias_cfg, ContinueExitPolicy::RankedPrimary);
        let (_, tlc_prints) = run(alias_cfg, ContinueExitPolicy::TlcLastRaise);
        assert_eq!(check_prints, tlc_prints);
        assert_eq!(log.in_phase(PrintPhase::Constants), vec![vec!["\"const\""]]);
        assert_eq!(
            log.in_phase(PrintPhase::Assumptions),
            vec![vec!["\"assume\""]]
        );
        assert_eq!(log.in_phase(PrintPhase::Checks), vec![vec!["\"post\""]]);
        assert!(!log.in_phase(PrintPhase::Recovery).is_empty());

        // continued step error: replay prints follow the recovered trace identically in both
        // policies without splicing
        let raise_cfg = "CONSTANT C <- Named\nCHECK_DEADLOCK FALSE\nINIT Init\nNEXT StepRaise\n\
                         INVARIANT InvOne\nPOSTCONDITION Done\n";
        let (log, check_prints) = run(raise_cfg, ContinueExitPolicy::RankedPrimary);
        let (_, tlc_prints) = run(raise_cfg, ContinueExitPolicy::TlcLastRaise);
        assert_eq!(check_prints, tlc_prints);
        assert!(!log.in_phase(PrintPhase::Replay).is_empty());
    }

    #[test]
    fn non_finalizing_recovery_prints_are_placed_after_stopping_failure() {
        let dir = tempfile::tempdir().unwrap();
        let [spec, cfg] = ["NonFin.tla", "NonFin.cfg"].map(|name| dir.path().join(name));
        let module = r#"---- MODULE NonFin ----
EXTENDS Naturals, TLC
VARIABLE x
Init == PrintT("init") /\ x = 0
Next == PrintT(<<"next", x>>) /\ x < 2 /\ x' = x + 1
NextDeadlock == PrintT(<<"next", x>>) /\ x < 1 /\ x' = x + 1
Inv == x < 2
ActProp == [][x' <= x]_x
ActErr == [][IF x = 0 THEN 1 \div 0 = 0 ELSE TRUE]_x
SafetyProp == ~<>(x = 1)
LassoProp == <>[](x = 0)
====
"#;
        std::fs::write(&spec, module).unwrap();

        let cases = [
            (
                "violated",
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
                false,
                false,
                vec![
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["<<\"next\", 1>>".to_owned()],
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["<<\"next\", 1>>".to_owned()],
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["<<\"next\", 1>>".to_owned()],
                ],
            ),
            (
                "action_property",
                "INIT Init\nNEXT Next\nPROPERTY ActProp\n",
                false,
                false,
                vec![
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                ],
            ),
            (
                "action_property_error",
                "INIT Init\nNEXT Next\nPROPERTY ActErr\n",
                true,
                false,
                vec![
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                ],
            ),
            (
                "deadlock",
                "INIT Init\nNEXT NextDeadlock\n",
                false,
                false,
                vec![
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["<<\"next\", 1>>".to_owned()],
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                ],
            ),
            (
                "safety_temporal",
                "CHECK_DEADLOCK FALSE\nINIT Init\nNEXT Next\nPROPERTY SafetyProp\n",
                false,
                false,
                vec![
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["<<\"next\", 1>>".to_owned()],
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                ],
            ),
            (
                "liveness_lasso",
                "CHECK_DEADLOCK FALSE\nINIT Init\nNEXT Next\nPROPERTY LassoProp\n",
                false,
                true,
                vec![
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["<<\"next\", 1>>".to_owned()],
                    vec!["<<\"next\", 2>>".to_owned()],
                    vec!["\"init\"".to_owned()],
                    vec!["<<\"next\", 0>>".to_owned()],
                    vec!["<<\"next\", 1>>".to_owned()],
                ],
            ),
        ];

        for (label, cfg_text, prepare_unscheduled, checks_liveness, expected_prints) in cases {
            std::fs::write(&cfg, cfg_text).unwrap();
            let opts = warpspec_interp::Options {
                finalizers: warpspec_interp::FinalizerOwner::Caller,
                ..Default::default()
            };
            let report = warpspec_interp::check(&spec, &cfg, &opts, Default::default()).unwrap();
            assert!(
                !report.prints.in_phase(PrintPhase::Recovery).is_empty(),
                "{label}: non-finalizing recovery should tag prints as PrintPhase::Recovery"
            );

            // unscheduled non-finalizing report under RankedPrimary (empty events)
            let empty_finalized = warpspec_interp::Finalized {
                alias: None,
                witness: warpspec_interp::WitnessOutcome::NotScheduled,
                postconditions: warpspec_interp::Postconditions::None,
                transcript: warpspec_interp::Transcript::default(),
                trace_dumps: Vec::new(),
            };
            let mut answer = Answer::Finished(Box::new(FinalReport {
                report,
                finalized: empty_finalized,
                simulation: None,
            }));
            if prepare_unscheduled {
                answer.prepare(false).unwrap();
            }
            let output = Output {
                continued: Some(ContinueExitPolicy::RankedPrimary),
                ..Output::default()
            };
            let resolved = answer.resolve(&output).unwrap();
            let transcript = OrderedTranscript::of(&resolved).expect(label);
            assert_eq!(
                transcript.prints().cloned().collect::<Vec<_>>(),
                expected_prints,
                "{label}: unscheduled print order"
            );
            let fail_at = transcript
                .items()
                .iter()
                .position(|i| matches!(i, Item::Message(Message::Failed(_))))
                .expect("failure header");
            let first_rec = transcript
                .items()
                .iter()
                .position(|i| {
                    matches!(
                        i,
                        Item::Print {
                            phase: PrintPhase::Recovery,
                            ..
                        }
                    )
                })
                .expect("recovery print");
            if checks_liveness {
                let liveness_at = transcript
                    .items()
                    .iter()
                    .position(|i| matches!(i, Item::Message(Message::CheckingLiveness(_))))
                    .expect("CheckingLiveness");
                assert!(
                    liveness_at < fail_at,
                    "{label}: CheckingLiveness must precede the liveness failure header"
                );
            }
            assert!(
                first_rec > fail_at,
                "{label}: unscheduled recovery prints must follow the failure header"
            );
        }
    }

    #[test]
    fn non_finalizing_continued_recovery_stays_in_current_phase_before_stopping_failure() {
        let dir = tempfile::tempdir().unwrap();
        let [spec, cfg] = ["ContNonFin.tla", "ContNonFin.cfg"].map(|n| dir.path().join(n));
        let module = r#"---- MODULE ContNonFin ----
EXTENDS Naturals, TLC
VARIABLE x
Init == PrintT("init") /\ x = 0
Next == PrintT(<<"next", x>>) /\ x < 1 /\ x' = x + 1
StepRaise == PrintT(<<"next", x>>) /\ x' = IF x = 1 THEN 1 \div 0 ELSE x + 1
InvInit == x # 0
InvOne == x # 1
ActErr == [][1 \div 0 = 0]_x
====
"#;
        std::fs::write(&spec, module).unwrap();

        let run_non_fin_continue = |cfg_text: &str| {
            std::fs::write(&cfg, cfg_text).unwrap();
            let opts = warpspec_interp::Options {
                continue_search: true,
                continue_policy: ContinueExitPolicy::RankedPrimary,
                ..Default::default()
            };
            warpspec_interp::startup(
                &spec,
                &cfg,
                warpspec_interp::RunConfig::recorded(opts, Default::default()),
                |outcome| match outcome {
                    warpspec_interp::StartupOutcome::Ready(ready) => {
                        let (searched, exit) = ready.search()?;
                        searched.finish(exit)
                    }
                    warpspec_interp::StartupOutcome::Settled(_) => panic!("settled at startup"),
                },
            )
            .unwrap()
        };

        // non-finalizing continued initial invariant violation keeps its recovery in Initial
        let init_cont =
            run_non_fin_continue("CHECK_DEADLOCK FALSE\nINIT Init\nNEXT Next\nINVARIANT InvInit\n");
        assert!(
            init_cont
                .report
                .prints
                .in_phase(PrintPhase::Recovery)
                .is_empty(),
            "non-finalizing continued Init recovery must stay in Initial: {:?}",
            init_cont.report.prints.entries()
        );

        // non-finalizing continued Search invariant violation keeps its recovery in Search,
        // while the stopping StepRaise recovery tags its prints as Recovery
        let step_cont = run_non_fin_continue(
            "CHECK_DEADLOCK FALSE\nINIT Init\nNEXT StepRaise\nINVARIANT InvOne\n",
        );
        assert_eq!(
            step_cont.report.prints.in_phase(PrintPhase::Search),
            vec![
                vec!["<<\"next\", 0>>"],
                vec!["<<\"next\", 0>>"],
                vec!["<<\"next\", 1>>"],
            ],
            "continued Search recovery print must stay in Search: {:?}",
            step_cont.report.prints.entries()
        );
        assert_eq!(
            step_cont.report.prints.in_phase(PrintPhase::Recovery),
            vec![vec!["\"init\""], vec!["<<\"next\", 0>>"]],
            "only stopping failure recovery may enter Recovery: {:?}",
            step_cont.report.prints.entries()
        );

        // unscheduled stopping ActionPropertyError after continued-in-Search recovery prints:
        // continued prints precede Message::Failed, stopping Recovery prints follow it
        std::fs::write(
            &cfg,
            "CHECK_DEADLOCK FALSE\nINIT Init\nNEXT Next\nPROPERTY ActErr\n",
        )
        .unwrap();
        let opts = warpspec_interp::Options {
            finalizers: warpspec_interp::FinalizerOwner::Caller,
            ..Default::default()
        };
        let mut report = warpspec_interp::check(&spec, &cfg, &opts, Default::default()).unwrap();
        let mut entries = report.prints.entries().to_vec();
        let first_rec = entries
            .iter()
            .position(|e| e.phase == PrintPhase::Recovery)
            .expect("ActErr recovery print");
        entries.insert(
            first_rec,
            PrintEntry {
                phase: PrintPhase::Search,
                values: vec!["\"continued_recovery\"".to_owned()],
            },
        );
        report.prints = entries.into_iter().collect();

        let empty_finalized = warpspec_interp::Finalized {
            alias: None,
            witness: warpspec_interp::WitnessOutcome::NotScheduled,
            postconditions: warpspec_interp::Postconditions::None,
            transcript: warpspec_interp::Transcript::default(),
            trace_dumps: Vec::new(),
        };
        let mut answer = Answer::Finished(Box::new(FinalReport {
            report,
            finalized: empty_finalized,
            simulation: None,
        }));
        answer.prepare(false).unwrap();
        let output = Output {
            continued: Some(ContinueExitPolicy::RankedPrimary),
            ..Output::default()
        };
        let resolved = answer.resolve(&output).unwrap();
        let transcript = OrderedTranscript::of(&resolved).unwrap();
        let cont_at = transcript
            .items()
            .iter()
            .position(|i| {
                matches!(
                    i,
                    Item::Print {
                        phase: PrintPhase::Search,
                        values,
                    } if values.as_slice() == ["\"continued_recovery\""]
                )
            })
            .expect("continued recovery print");
        let failed_at = transcript
            .items()
            .iter()
            .position(|i| {
                matches!(
                    i,
                    Item::Message(Message::Failed(Failure::ActionPropertyRaised { .. }))
                )
            })
            .expect("ActionPropertyRaised header");
        let stop_rec_at = transcript
            .items()
            .iter()
            .position(|i| {
                matches!(
                    i,
                    Item::Print {
                        phase: PrintPhase::Recovery,
                        ..
                    }
                )
            })
            .expect("ActErr recovery print");
        assert!(
            cont_at < failed_at,
            "continued recovery prints must appear before Message::Failed"
        );
        assert!(
            failed_at < stop_rec_at,
            "stopping failure recovery prints must appear after Message::Failed"
        );
    }

    #[test]
    fn continued_liveness_prints_precede_replay_under_both_policies() {
        let dir = tempfile::tempdir().unwrap();
        let [spec, cfg] = ["ContLive.tla", "ContLive.cfg"].map(|n| dir.path().join(n));
        let module = r#"---- MODULE ContLive ----
EXTENDS Naturals, TLC
VARIABLE x
Init == PrintT("init") /\ x = 0
StepRaise == PrintT(<<"slot", x>>) /\ PrintT(<<"next", x>>) /\ x' = IF x = 1 THEN 1 \div 0 ELSE x + 1
InvOne == PrintT(<<"inv", x>>) /\ x # 1
====
"#;
        std::fs::write(&spec, module).unwrap();
        std::fs::write(
            &cfg,
            "CHECK_DEADLOCK FALSE\nINIT Init\nNEXT StepRaise\nINVARIANT InvOne\n",
        )
        .unwrap();

        for policy in [
            ContinueExitPolicy::TlcLastRaise,
            ContinueExitPolicy::RankedPrimary,
        ] {
            let opts = warpspec_interp::Options {
                continue_search: true,
                continue_policy: policy,
                ..Default::default()
            };
            let mut result = warpspec_interp::startup(
                &spec,
                &cfg,
                warpspec_interp::RunConfig::recorded(opts, Default::default()),
                |outcome| match outcome {
                    warpspec_interp::StartupOutcome::Ready(ready) => {
                        let (searched, exit) = ready.search()?;
                        searched.finish(exit)
                    }
                    warpspec_interp::StartupOutcome::Settled(_) => panic!("settled at startup"),
                },
            )
            .unwrap();
            let mut entries = result.report.prints.entries().to_vec();
            let slot_idx = entries
                .iter()
                .position(|e| {
                    e.phase == PrintPhase::Replay && e.values.as_slice() == ["<<\"slot\", 1>>"]
                })
                .expect("first replay print");
            // relabel the first replay slot in place so every PrintAt index stays valid while
            // reproducing Liveness before Replay (expand.rs: recover -> liveness_replay -> replay)
            entries[slot_idx] = PrintEntry {
                phase: PrintPhase::Liveness,
                values: vec!["<<\"live\", 1>>".to_owned()],
            };
            result.report.prints = entries.into_iter().collect();

            let mut answer = Answer::Finished(Box::new(result));
            answer.prepare(false).unwrap();
            let output = Output {
                continued: Some(policy),
                ..Output::default()
            };
            let resolved = answer.resolve(&output).unwrap();
            let transcript = OrderedTranscript::of(&resolved).unwrap();
            let live_at = transcript
                .items()
                .iter()
                .position(|i| {
                    matches!(
                        i,
                        Item::Print {
                            phase: PrintPhase::Liveness,
                            values,
                        } if values.as_slice() == ["<<\"live\", 1>>"]
                    )
                })
                .expect("liveness print");
            let replay_at = transcript
                .items()
                .iter()
                .position(|i| {
                    matches!(
                        i,
                        Item::Print {
                            phase: PrintPhase::Replay,
                            values,
                        } if values.as_slice() == ["<<\"next\", 1>>"]
                    )
                })
                .expect("replay print");
            assert!(
                live_at < replay_at,
                "{policy:?}: PrintPhase::Liveness must precede PrintPhase::Replay"
            );
            match policy {
                ContinueExitPolicy::TlcLastRaise => {
                    let stack_at = transcript
                        .items()
                        .iter()
                        .position(|i| matches!(i, Item::Message(Message::Stack(_))))
                        .expect("Message::Stack");
                    assert!(
                        replay_at < stack_at,
                        "TlcLastRaise: Liveness and Replay must precede Message::Stack"
                    );
                }
                ContinueExitPolicy::RankedPrimary => {
                    let found_at = transcript
                        .items()
                        .iter()
                        .position(|i| matches!(i, Item::Message(Message::Found(_))))
                        .expect("Message::Found");
                    assert!(
                        replay_at < found_at,
                        "RankedPrimary: Liveness and Replay must precede Message::Found"
                    );
                }
            }
        }
    }

    #[test]
    fn out_of_bounds_continue_display_before_returns_missing_print() {
        let dir = tempfile::tempdir().unwrap();
        let [spec, cfg] = ["Oob.tla", "Oob.cfg"].map(|n| dir.path().join(n));
        let module = r#"---- MODULE Oob ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == PrintT(<<"inv", x>>) /\ x # 2
====
"#;
        std::fs::write(&spec, module).unwrap();
        std::fs::write(
            &cfg,
            "CHECK_DEADLOCK FALSE\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .unwrap();
        let opts = warpspec_interp::Options {
            continue_search: true,
            continue_policy: ContinueExitPolicy::TlcLastRaise,
            ..Default::default()
        };
        let mut result = warpspec_interp::startup(
            &spec,
            &cfg,
            warpspec_interp::RunConfig::recorded(opts, Default::default()),
            |outcome| match outcome {
                warpspec_interp::StartupOutcome::Ready(ready) => {
                    let (searched, exit) = ready.search()?;
                    searched.finish(exit)
                }
                warpspec_interp::StartupOutcome::Settled(_) => panic!("settled at startup"),
            },
        )
        .unwrap();
        let Verdict::Continued(failures) = &result.report.verdict else {
            panic!("expected Verdict::Continued");
        };
        let display = failures[0].display.as_ref().expect("display");
        assert!(
            display.first.prints().next().is_none(),
            "recovery must have no Print events so only display.before is out of bounds"
        );
        let before = display.before.index();
        assert!(before > 2, "expected display.before > 2, got {before}");
        // shrink the log below display.before while keeping an Initial and a Search print
        result.report.prints = result.report.prints.entries()[..2]
            .iter()
            .cloned()
            .collect();

        let mut answer = Answer::Finished(Box::new(result));
        answer.prepare(false).unwrap();
        let output = Output {
            continued: Some(ContinueExitPolicy::TlcLastRaise),
            ..Output::default()
        };
        let resolved = answer.resolve(&output).unwrap();
        assert_eq!(
            OrderedTranscript::of(&resolved).err(),
            Some(TranscriptError::MissingPrint)
        );
    }

    #[test]
    fn earlier_continued_recovery_prints_are_placed_before_stopping_failure() {
        let dir = tempfile::tempdir().unwrap();
        let [spec, cfg] = ["StopAfterCont.tla", "StopAfterCont.cfg"].map(|n| dir.path().join(n));
        let module = r#"---- MODULE StopAfterCont ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == PrintT("init") /\ PrintT("alias_init") /\ x = 0
InitPost == IF TLCGet(1) = 0 THEN TLCSet(1, 1) /\ PrintT("init") /\ x = 0 ELSE x = 0
Next == PrintT("next_0") /\ PrintT("alias_1") /\ PrintT("next_1") /\ x < 1 /\ x' = x + 1
NextPost == (IF TLCGet(1) = 1 THEN TLCSet(1, 2) /\ PrintT("next_0") /\ PrintT("alias_1") ELSE TRUE) /\ x < 1 /\ x' = x + 1
ActProp == [][x' <= x]_x
ActErr == [][1 \div 0 = 0]_x
Shown == [x |-> x, seen |-> PrintT(<<"stop", x>>)]
Done == PrintT("post") /\ TLCGet("diameter") > 0
====
"#;
        std::fs::write(&spec, module).unwrap();

        let run_cfg = |cfg_text: &str| {
            std::fs::write(&cfg, cfg_text).unwrap();
            warpspec_interp::startup(
                &spec,
                &cfg,
                warpspec_interp::RunConfig::recorded(Default::default(), Default::default()),
                |outcome| match outcome {
                    warpspec_interp::StartupOutcome::Ready(ready) => {
                        let (searched, exit) = ready.search()?;
                        searched.finish(exit)
                    }
                    warpspec_interp::StartupOutcome::Settled(_) => panic!("settled at startup"),
                },
            )
            .unwrap()
        };

        for policy in [
            ContinueExitPolicy::RankedPrimary,
            ContinueExitPolicy::TlcLastRaise,
        ] {
            let output = Output {
                continued: Some(policy),
                ..Output::default()
            };

            // Case 1: stopping PropertyViolated and ActionPropertyError schedule their own
            // recovery prints, while earlier continued violations left initial-phase and
            // search-phase Recovery prints unscheduled
            for prop_cfg in [
                "INIT Init\nNEXT Next\nPROPERTY ActProp\nALIAS Shown\n",
                "INIT Init\nNEXT Next\nPROPERTY ActErr\nALIAS Shown\n",
            ] {
                let mut result = run_cfg(prop_cfg);
                let mut entries: Vec<_> = result.report.prints.entries().to_vec();
                assert_eq!(entries[0].values, ["\"init\""]);
                assert_eq!(entries[1].values, ["\"alias_init\""]);
                assert_eq!(entries[2].values, ["\"next_0\""]);
                assert_eq!(entries[3].values, ["\"alias_1\""]);
                assert_eq!(entries[4].values, ["\"next_1\""]);
                entries[1].phase = PrintPhase::Recovery;
                entries[3].phase = PrintPhase::Recovery;
                let expected: Vec<_> = entries.iter().map(|e| e.values.clone()).collect();
                result.report.prints = entries.into_iter().collect();

                let mut answer = Answer::Finished(Box::new(result));
                answer.prepare(false).unwrap();
                let resolved = answer.resolve(&output).unwrap();
                let transcript = OrderedTranscript::of(&resolved).unwrap();
                assert_eq!(
                    transcript.prints().cloned().collect::<Vec<_>>(),
                    expected,
                    "{policy:?} ({prop_cfg})"
                );
                let pos = |pred: &dyn Fn(&Item<'_>) -> bool| {
                    transcript.items().iter().position(pred).unwrap()
                };
                let alias_init_at = pos(
                    &|i| matches!(i, Item::Print { phase: PrintPhase::Recovery, values } if values.as_slice() == ["\"alias_init\""]),
                );
                let init_done_at = pos(&|i| matches!(i, Item::InitDone(_)));
                let alias_1_at = pos(
                    &|i| matches!(i, Item::Print { phase: PrintPhase::Recovery, values } if values.as_slice() == ["\"alias_1\""]),
                );
                let failed_at = pos(&|i| matches!(i, Item::Message(Message::Failed(_))));
                let stop_0_at = pos(
                    &|i| matches!(i, Item::Print { phase: PrintPhase::Recovery, values } if values.as_slice() == ["<<\"stop\", 0>>"]),
                );
                assert!(
                    alias_init_at < init_done_at,
                    "{policy:?}: init recovery before InitDone"
                );
                assert!(
                    init_done_at < alias_1_at,
                    "{policy:?}: search recovery after InitDone"
                );
                assert!(
                    alias_1_at < failed_at,
                    "{policy:?}: earlier recovery before stopping failure"
                );
                assert!(
                    failed_at < stop_0_at,
                    "{policy:?}: stopping recovery after failure header"
                );
            }

            // Case 2: stopping failure has no recovery prints of its own (only POSTCONDITION),
            // and occurred on the same step as the earlier continued violation with no Search
            // print in between
            let mut result =
                run_cfg("INIT InitPost\nNEXT NextPost\nPROPERTY ActProp\nPOSTCONDITION Done\n");
            let mut entries: Vec<_> = result.report.prints.entries().to_vec();
            assert_eq!(entries[0].values, ["\"init\""]);
            assert_eq!(entries[1].values, ["\"next_0\""]);
            assert_eq!(entries[2].values, ["\"alias_1\""]);
            assert_eq!(entries[3].values, ["\"post\""]);
            assert_eq!(entries[3].phase, PrintPhase::Checks);
            entries[2].phase = PrintPhase::Recovery;
            result.report.prints = entries.into_iter().collect();

            let mut answer = Answer::Finished(Box::new(result));
            answer.prepare(false).unwrap();
            let resolved = answer.resolve(&output).unwrap();
            let transcript = OrderedTranscript::of(&resolved).unwrap();
            assert_eq!(
                transcript.prints().flatten().collect::<Vec<_>>(),
                ["\"init\"", "\"next_0\"", "\"alias_1\"", "\"post\""]
            );
            let alias_1_at = transcript
                .items()
                .iter()
                .position(|i| matches!(i, Item::Print { phase: PrintPhase::Recovery, values } if values.as_slice() == ["\"alias_1\""]))
                .unwrap();
            let failed_at = transcript
                .items()
                .iter()
                .position(|i| matches!(i, Item::Message(Message::Failed(_))))
                .unwrap();
            assert!(
                alias_1_at < failed_at,
                "{policy:?}: earlier recovery must precede stopping failure even without later Search prints"
            );
        }
    }

    #[test]
    fn initial_phase_alias_prints_precede_init_done_under_ranked_primary() {
        let dir = tempfile::tempdir().unwrap();
        let [spec, cfg] = ["InitAlias.tla", "InitAlias.cfg"].map(|n| dir.path().join(n));
        let module = r#"---- MODULE InitAlias ----
EXTENDS Naturals, TLC
VARIABLE x
Init == PrintT("init") /\ x = 0
Next == PrintT(<<"next", x>>) /\ x < 1 /\ x' = x + 1
Inv == PrintT(<<"inv", x>>) /\ x # 0
Shown == [x |-> x, seen |-> PrintT(<<"alias", x>>)]
====
"#;
        std::fs::write(&spec, module).unwrap();
        std::fs::write(
            &cfg,
            "CHECK_DEADLOCK FALSE\nINIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Shown\n",
        )
        .unwrap();

        let expected = vec![
            vec!["\"init\"".to_owned()],
            vec!["<<\"inv\", 0>>".to_owned()],
            vec!["<<\"alias\", 0>>".to_owned()],
            vec!["<<\"next\", 0>>".to_owned()],
            vec!["<<\"inv\", 1>>".to_owned()],
            vec!["<<\"next\", 1>>".to_owned()],
        ];

        for policy in [
            ContinueExitPolicy::RankedPrimary,
            ContinueExitPolicy::TlcLastRaise,
        ] {
            let opts = warpspec_interp::Options {
                continue_search: true,
                continue_policy: policy,
                ..Default::default()
            };
            let report = warpspec_interp::startup(
                &spec,
                &cfg,
                warpspec_interp::RunConfig::recorded(opts, Default::default()),
                |outcome| match outcome {
                    warpspec_interp::StartupOutcome::Ready(ready) => {
                        let (searched, exit) = ready.search()?;
                        searched.finish(exit)
                    }
                    warpspec_interp::StartupOutcome::Settled(_) => panic!("settled at startup"),
                },
            )
            .unwrap();
            assert_eq!(report.report.prints.initial_end().index(), 3, "{policy:?}");
            let mut answer = Answer::Finished(Box::new(report));
            answer.prepare(false).unwrap();
            let output = Output {
                continued: Some(policy),
                ..Output::default()
            };
            let resolved = answer.resolve(&output).unwrap();
            let transcript = OrderedTranscript::of(&resolved).unwrap();
            assert_eq!(
                transcript.prints().cloned().collect::<Vec<_>>(),
                expected,
                "{policy:?}: exact TLC print order"
            );
            let alias_at = transcript
                .items()
                .iter()
                .position(|i| {
                    matches!(
                        i,
                        Item::Print {
                            phase: PrintPhase::Recovery,
                            values,
                        } if values.as_slice() == ["<<\"alias\", 0>>"]
                    )
                })
                .expect("initial ALIAS print");
            let init_done_at = transcript
                .items()
                .iter()
                .position(|i| matches!(i, Item::InitDone(_)))
                .expect("InitDone");
            assert!(
                alias_at < init_done_at,
                "{policy:?}: initial ALIAS print must appear before InitDone"
            );
        }
    }
}
