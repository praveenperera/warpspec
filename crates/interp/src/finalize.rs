//! The interpreter's side of TLC's schedule once its search ends
//! ([`warpspec_abi::finalization`]): the schedule decides which state is recovered, shown,
//! looked up or evaluated, and in what order, and this module evaluates each request on the
//! run's own machine, in the [`Context`] the request describes, so the run-state operators
//! read that request's frame and refuse where it gives them nothing
//!
//! Trace recovery itself stays the search's ([`crate::check`]): it reports each state it
//! recovers to the printer's cursor, which then asks for the rows due at that point

// a new variant of a schedule enum must choose its arm in every match here
#![deny(clippy::wildcard_enum_match_arm)]

use std::cell::{Cell, RefCell};
use std::num::NonZeroU32;

use warpspec_abi::finalization::{
    self as fin, AliasNext, AliasRow, Check, CheckEnd, CheckKind, CounterexampleKind, Display,
    DisplayEnd, DisplayNext, Disposition, FinalizerField, FiniteEnd, Held, InitialFailure, Lasso,
    LassoClose, LassoNext, Lookup, NoValues, OutputEvent, PendingRecovery, PostNext,
    ResolutionFailure, RowSink, SearchCounts, ShowRequest, StopCounts, Totals, TraceSource,
    WitnessAliases, WitnessEnd, reporting_diameter,
};
use warpspec_abi::trace_recovery::RecoveryFailureKind;
use warpspec_sema::hir::{Expr, OpId};
use warpspec_sema::plan::CfgOp;
use warpspec_tlc_value::formats::FormatException;
use warpspec_tlc_value::order::fields_in_tlc_order;
use warpspec_value::TlcException;

use warpspec_abi::check_order::CheckMode;

use crate::action::Label;
use crate::check::{
    CheckError, Ending, InitStep, Permutations, PrintAt, PrintPhase, Stats, Stop, Trace, Unshown,
    Verdict, stop,
};
use crate::diag::{
    ContinueFailure, ContinueKind, DumpFormat, RepeatedDisplay, RepeatedViolation, TraceDump,
    TraceFormat,
};
use crate::error::{Fault, R, TlcError};
use crate::eval::{Ctx, Machine, St};
use crate::execution::{Behavior, Context, Counterexample, Final, Frame, NodeLabel, TraceBinding};
use crate::fingerprint::{state_error, text_error, view_uses, view_value};
use crate::level::{Level, LevelSemantics, Outer, expr_level};
use crate::list::List;
use crate::load::view::ViewLabels;
use crate::load::{Program, ProgramCheck};
use crate::render::{FORMAT, ShownState, show_record, show_state};
use crate::simulate::Walked;
use crate::uses::{Analysis, Uses};
use crate::value::{Atom, Dom, Items, Value};

/// One state of a printed trace as TLC shows it
#[derive(Clone, Debug, PartialEq)]
pub struct DisplayRow {
    /// Why this row has its displayed fields
    pub kind: DisplayKind,
    /// The ALIAS's record printed in place of the state, or the state itself where TLC
    /// prints it raw
    pub shown: ShownState,
}

/// How TLC obtained a displayed row
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DisplayKind {
    /// A state the printer shows without evaluating ALIAS
    Raw,
    /// The ALIAS returned a value that does not convert to a record
    NonRecord,
    /// The ALIAS raised an evaluation error caught by TLC
    EvalError,
    /// A record with the default field layout
    Record,
    /// A record whose format controls line endings
    Formatted,
    /// The state itself, in place of a row that has no text
    Unwritten(RowFault),
}

/// Why a row TLC's printer came to has no text, which changes nothing of the verdict the trace
/// is for
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RowFault {
    /// Java threw as it formatted a record by its `_format`, written here as a TLA+ value
    Format {
        format: String,
        thrown: FormatException,
    },
    /// The VIEW that `-view` shows the state by raised
    View(TlcError),
    /// TLC prints the record by its `_format`, in a text that is not reproduced
    Unreproduced { format: String, why: String },
    /// The ALIAS recursed past the interpreter's depth, where Java's stack overflowed before
    Recursion { why: String },
}

impl RowFault {
    /// Whether TLC's printer throws on the row and so ends the trace there
    pub fn throws(&self) -> bool {
        match self {
            Self::Format { .. } | Self::View(_) | Self::Recursion { .. } => true,
            Self::Unreproduced { .. } => false,
        }
    }

    /// What a text that cannot go without the row stops with
    fn refused(&self) -> String {
        match self {
            Self::Format { format, thrown } => {
                format!("whose _format {format} Java rejects: {}", thrown.message)
            }
            Self::View(error) => format!("whose VIEW raised: {error}"),
            Self::Unreproduced { format, why } => format!("whose _format {format} {why}"),
            Self::Recursion { why } => format!("whose {why}"),
        }
    }
}

impl DisplayRow {
    /// Why the row shows the state's variables in place of what TLC's printer came to
    pub fn fault(&self) -> Option<&RowFault> {
        match &self.kind {
            DisplayKind::Unwritten(fault) => Some(fault),
            DisplayKind::Raw
            | DisplayKind::NonRecord
            | DisplayKind::EvalError
            | DisplayKind::Record
            | DisplayKind::Formatted => None,
        }
    }

    /// Whether TLC's printer throws on the row
    fn throws(&self) -> bool {
        self.fault().is_some_and(RowFault::throws)
    }
}

/// Whether TLC's printer shows a trace's last state whole under `-difftrace`, as its
/// breadth-first checker does and its liveness printer does not
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WholeLast {
    Yes,
    No,
}

/// The cfg's ALIAS, or its VIEW under `-view`, and the row it gave each state of the printed
/// trace
#[derive(Clone, Debug, PartialEq)]
pub struct AliasedTrace {
    /// The operator the cfg's ALIAS or VIEW names
    pub name: String,
    /// One row per printed state, in the trace's order
    pub rows: Vec<DisplayRow>,
}

impl AliasedTrace {
    /// Match every displayed row to its original state before publishing any of them
    pub fn checked_rows(&self, states: usize) -> Result<&[DisplayRow], Stop> {
        if self.rows.len() != states {
            return Err(Stop::Fault(format!(
                "ALIAS supplied {} rows for {states} states",
                self.rows.len()
            )));
        }
        Ok(&self.rows)
    }
}

/// The rows of a printed trace, which only the printer's schedule pushes
#[derive(Default)]
pub(crate) struct Rows(pub(crate) Vec<DisplayRow>);

impl RowSink for Rows {
    type Row = DisplayRow;
    fn push(&mut self, row: DisplayRow) {
        self.0.push(row);
    }
}

/// The witness ALIAS on one state of the counterexample
pub(crate) enum WitnessValue {
    Row(AliasRow<Items<(Atom, Value)>, String>),
    /// TLC's toState returned null, so both passes use the original state
    NonRecord,
    /// TLC's own lookup of `Trace` raised an error it catches, whose message the interpreter
    /// does not know, so neither is the `_ALIASEvalError` record TLC keeps
    LookupRaised,
}

/// The witness ALIAS's values, which only the witness schedule pushes
#[derive(Default)]
pub(crate) struct Values(Vec<WitnessValue>);

impl RowSink for Values {
    type Row = WitnessValue;
    fn push(&mut self, value: WitnessValue) {
        self.0.push(value);
    }
}

/// How one POSTCONDITION, or one `_POSSIBLE` check, ended
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PostconditionOutcome {
    /// Which list of the cfg names it
    pub kind: CheckKind,
    /// The name the cfg gives
    pub name: String,
    /// Where its definition is written, as TLC names it: `line a, col b to line c, col d of
    /// module M`
    pub at: String,
    pub held: PostconditionHeld,
}

impl PostconditionOutcome {
    /// Why it has no answer, naming it
    pub fn refusal(&self) -> Option<String> {
        match &self.held {
            PostconditionHeld::Refused(why) => {
                Some(format!("{} {}: {why}", self.kind.section(), self.name))
            }
            PostconditionHeld::True
            | PostconditionHeld::False
            | PostconditionHeld::Failed { .. } => None,
        }
    }
}

/// What one POSTCONDITION came to
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PostconditionHeld {
    True,
    /// TLC's `Postcondition P at ... is false.`
    False,
    /// Evaluating it raised an error TLC raises too: TLC's `Evaluating postcondition P at ...
    /// failed.`, then the message
    Failed {
        message: CheckError,
    },
    /// The interpreter cannot evaluate it as TLC does, for this reason, so the check has no
    /// answer and evaluates none after it
    Refused(String),
}

/// Whether and how TLC ran the POSTCONDITIONs
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Postconditions {
    /// The cfg names none
    None,
    /// TLC does not run them after a check that ended so
    NotRun,
    /// TLC runs them over the incomplete initial state Init left, whose unassigned variables
    /// it holds as `null`, which no engine reproduces
    OverIncompleteInit,
    /// Those TLC evaluated, in its order, up to the first that did not hold
    Ran { outcomes: Vec<PostconditionOutcome> },
    /// TLC could not resolve the one named `name` before evaluating any, which the thread
    /// running them handles as `disposition` says
    Unresolved {
        name: String,
        failure: ResolutionFailure,
        disposition: Disposition,
    },
}

impl Postconditions {
    /// Why the interpreter could not evaluate one as TLC does, naming it, which leaves the check
    /// with no answer
    pub fn refusal(&self) -> Option<String> {
        match self {
            Postconditions::Ran { outcomes } => {
                outcomes.iter().find_map(PostconditionOutcome::refusal)
            }
            Postconditions::None
            | Postconditions::NotRun
            | Postconditions::OverIncompleteInit
            | Postconditions::Unresolved { .. } => None,
        }
    }
}

/// How TLC's worker walk of the counterexample ended
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessOutcome {
    /// The check printed no failure whose worker walks a counterexample, or nothing reads it
    NotScheduled,
    /// The walk recovered the counterexample
    Ready,
    /// The walk failed as TLC's does, so no POSTCONDITION ran
    Failed(warpspec_abi::RecoveryFailureKind),
}

/// What TLC's finalizers did once the search was done
#[derive(Clone, Debug, PartialEq)]
pub struct Finalized {
    /// The ALIAS on each state of the printed trace TLC printed; none without an ALIAS or a
    /// trace
    pub alias: Option<AliasedTrace>,
    pub witness: WitnessOutcome,
    pub postconditions: Postconditions,
    /// What they printed, among the trace's states and the checks, in TLC's order
    pub transcript: Transcript,
    /// The counterexample files among the check's held writes, in the order TLC writes them
    pub trace_dumps: Vec<TraceDump>,
}

impl Finalized {
    /// A failure before a display walk, with the partial behavior for an incomplete successor.
    /// `interrupted` is whether TLC ends those rows with an error printing the next one
    pub(crate) fn failure(
        postconditions: Postconditions,
        partial_rows: Option<usize>,
        interrupted: bool,
    ) -> Self {
        let mut events = vec![OutputEvent::Header];
        if let Some(rows) = partial_rows {
            events.push(OutputEvent::Behavior);
            events.extend(std::iter::repeat_n(OutputEvent::Row, rows));
            if interrupted {
                events.push(OutputEvent::Interrupted);
            }
        }
        Self {
            transcript: Transcript {
                events,
                alias: None,
            },
            ..Self::nothing(postconditions)
        }
    }

    /// Nothing finalized: no trace shown and no POSTCONDITION run
    pub(crate) fn nothing(postconditions: Postconditions) -> Self {
        Finalized {
            alias: None,
            witness: WitnessOutcome::NotScheduled,
            postconditions,
            transcript: Transcript::default(),
            trace_dumps: Vec::new(),
        }
    }

    /// Splits what TLC did at one failure of a search that continues past its failures, whose
    /// recovery printed from `before` on: that trace, and what it checked there where the
    /// failure stopped the search. TLC's stream lists those checks with the trace
    pub(crate) fn continued(self, before: PrintAt) -> (crate::ContinueDisplay, Option<Self>) {
        let Finalized {
            alias,
            witness: _,
            postconditions,
            transcript: Transcript { events, .. },
            trace_dumps,
        } = self;
        let checking = |e: &OutputEvent<_>| matches!(e, OutputEvent::Checking);
        let start = events.iter().position(checking).unwrap_or(events.len());
        let checks = events[start..].to_vec();
        let mut first = Transcript { events, alias };
        let repeated = first.split_repeat();
        let stopped = match &postconditions {
            Postconditions::None | Postconditions::NotRun => !trace_dumps.is_empty(),
            Postconditions::OverIncompleteInit
            | Postconditions::Ran { .. }
            | Postconditions::Unresolved { .. } => true,
        };
        let stopped = stopped.then(|| Finalized {
            transcript: Transcript {
                events: checks,
                alias: None,
            },
            trace_dumps,
            ..Self::nothing(postconditions)
        });
        let display = crate::ContinueDisplay {
            before,
            first,
            repeated,
        };
        (display, stopped)
    }
}

/// What TLC wrote as it finalized, in its order: each print by its place in the check's
/// [`PrintLog`](crate::PrintLog)
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Transcript {
    events: Vec<OutputEvent<PrintAt>>,
    /// The rows of a continued failure's trace under the cfg's ALIAS
    alias: Option<AliasedTrace>,
}

impl Transcript {
    /// Separate the trace TLC prints under a second error header
    pub(crate) fn split_repeat(&mut self) -> Option<Self> {
        let second = self
            .events
            .iter()
            .enumerate()
            .filter(|(_, e)| matches!(e, OutputEvent::Header))
            .nth(1)?
            .0;
        Some(Self {
            events: self.events.split_off(second),
            alias: self.alias.clone(),
        })
    }

    pub(crate) fn append(&mut self, other: Self) {
        self.events.extend(other.events);
    }

    /// The events, in TLC's order
    pub fn events(&self) -> &[OutputEvent<PrintAt>] {
        &self.events
    }

    /// Where each print among them stands in the check's log
    pub fn prints(&self) -> impl Iterator<Item = PrintAt> {
        self.events.iter().filter_map(|event| match event {
            OutputEvent::Print(at) => Some(*at),
            OutputEvent::Header
            | OutputEvent::Behavior
            | OutputEvent::Row
            | OutputEvent::Interrupted
            | OutputEvent::Threw
            | OutputEvent::Checking
            | OutputEvent::Checked => None,
        })
    }

    /// The rows the cfg's ALIAS gave the trace of a continued failure
    pub fn alias(&self) -> Option<&AliasedTrace> {
        self.alias.as_ref()
    }
}

/// The transcript as the finalizers write it, which names the prints made since the event
/// before each event
#[derive(Default)]
struct Recorder {
    /// None until finalizing begins
    began: Option<Began>,
    events: Vec<OutputEvent<PrintAt>>,
}

struct Began {
    /// The phase finalizing began in, where the check goes on once it is done
    outer: PrintPhase,
    /// Where the prints the events do not name yet begin
    unnamed: PrintAt,
}

impl Recorder {
    /// Names the prints made since the last event, and begins finalizing where it had not yet
    fn sync(&mut self, m: &Machine<'_>) {
        let prints = &m.output.prints;
        let began = self.began.get_or_insert_with(|| Began {
            outer: prints.enter(PrintPhase::Recovery),
            unnamed: prints.next(),
        });
        let made = prints.since(began.unnamed);
        self.events.extend(made.map(OutputEvent::Print));
        began.unnamed = prints.next();
    }
}

mod fold {
    use warpspec_abi::finalization::ResolutionFailure;
    use warpspec_sema::hir::OpId;
    use warpspec_sema::plan::{CfgOp, CfgTarget};

    use crate::eval::Machine;

    /// Proof that TLC's startup replaced a definition by the value it folded to, which only
    /// a fold that succeeded gives. No caller makes one, so no name is refused as a constant
    /// on any other ground:
    ///
    /// ```compile_fail,E0603
    /// let _ = warpspec_interp::FinalizerDef::Folded(warpspec_interp::FoldEvidence(()));
    /// ```
    ///
    /// while a resolution failure needs no evidence:
    ///
    /// ```
    /// use warpspec_abi::finalization::ResolutionFailure;
    /// let def = warpspec_interp::FinalizerDef::Failure(ResolutionFailure::Undefined);
    /// assert_eq!(def.failure(), Some(ResolutionFailure::Undefined));
    /// ```
    pub struct FoldEvidence(());

    /// What a cfg finalizer name stands for once TLC looks it up
    pub enum FinalizerDef {
        /// A definition TLC evaluates
        Definition(OpId),
        /// A definition startup replaced by its value
        Folded(FoldEvidence),
        Failure(ResolutionFailure),
    }

    impl FinalizerDef {
        /// Why TLC refuses the name, none where it evaluates it
        pub fn failure(&self) -> Option<ResolutionFailure> {
            match self {
                FinalizerDef::Definition(_) => None,
                FinalizerDef::Folded(FoldEvidence(())) => Some(ResolutionFailure::Constant),
                FinalizerDef::Failure(f) => Some(*f),
            }
        }
    }

    /// Read the committed root entry, never a memo made while evaluating another name
    pub(crate) fn resolve(m: &Machine<'_>, cfg: &CfgOp) -> FinalizerDef {
        match cfg.target {
            CfgTarget::Definition(id) if m.root_written(id) => {
                FinalizerDef::Folded(FoldEvidence(()))
            }
            CfgTarget::Definition(id) => FinalizerDef::Definition(id),
            CfgTarget::Undefined => FinalizerDef::Failure(ResolutionFailure::Undefined),
            CfgTarget::Parameterized => FinalizerDef::Failure(ResolutionFailure::Arity),
            CfgTarget::Constant => FinalizerDef::Failure(ResolutionFailure::Constant),
        }
    }
}

pub use fold::{FinalizerDef, FoldEvidence};

/// The cfg's ALIAS and POSTCONDITIONs by name, none looked up before TLC uses it, and the
/// `_POSSIBLE` checks startup resolved
pub(crate) struct Finalizers {
    alias: Option<CfgOp>,
    /// Whether `-view` prints the states by the cfg's VIEW ([`Program::view_trace`])
    view: bool,
    /// Whether the cfg names a `_POSSIBLE` predicate ([`Program::possible_checks`])
    possible: bool,
    /// Whether the command names a trace dump ([`Program::command_checks`])
    dumps: bool,
    /// Whether the command names a postcondition ([`Program::command_checks`])
    named: bool,
    postconditions: Vec<CfgOp>,
    output: RefCell<Recorder>,
}

impl Finalizers {
    /// Begins the transcript where the machine's prints stand, unless it began already
    fn begin(&self, m: &Machine<'_>) {
        self.output.borrow_mut().sync(m);
    }

    /// Records `event` after whatever was printed before it
    fn emit(&self, m: &Machine<'_>, event: OutputEvent<PrintAt>) {
        let mut output = self.output.borrow_mut();
        output.sync(m);
        if matches!(event, OutputEvent::Checking) {
            m.output.prints.enter(PrintPhase::Checks);
        }
        output.events.push(event);
    }

    /// The transcript once finalizing is done, after which the check goes on where it was
    pub(crate) fn transcript(&self, m: &Machine<'_>) -> Transcript {
        let mut output = self.output.borrow_mut();
        if output.began.is_none() {
            return Transcript::default();
        }
        output.sync(m);
        if let Some(began) = output.began.take() {
            m.output.prints.enter(began.outer);
        }
        Transcript {
            events: std::mem::take(&mut output.events),
            alias: None,
        }
    }

    /// The cfg's finalizers, where the check runs them itself ([`Program::finalizes`])
    pub(crate) fn of(prog: &Program) -> Option<Self> {
        prog.finalizes.then(|| Self::configured(prog))
    }

    pub(crate) fn has_user_finalizers(prog: &Program) -> bool {
        let configured = Self::configured(prog);
        configured.has_alias() || configured.has_checks()
    }

    fn configured(prog: &Program) -> Self {
        let commands = |named| {
            (prog.command_checks.iter()).any(move |c: &ProgramCheck| c.op().is_some() == named)
        };
        Finalizers {
            alias: prog.plan.alias.clone(),
            view: prog.view_trace.is_some(),
            possible: prog.possible_checks.is_some(),
            dumps: commands(false),
            named: commands(true),
            postconditions: prog.plan.postconditions.clone(),
            output: RefCell::default(),
        }
    }

    /// All configured ALIAS, POSTCONDITION and possible-check bodies when all resolve,
    /// used only to prove a lookup unused across the whole finalization phase
    pub(crate) fn resolved_roots(prog: &Program) -> Option<Vec<&Expr>> {
        let mut roots = Vec::new();
        for root in prog.plan.alias.iter().chain(&prog.plan.postconditions) {
            // a name the cfg gives that defines nothing proves nothing
            roots.push(&prog.hir.ops[root.op()?].body);
        }
        roots.extend(
            prog.possible_checks
                .iter()
                .map(|p| &prog.hir.ops[p.check].body),
        );
        roots.extend(
            prog.command_checks
                .iter()
                .filter_map(ProgramCheck::op)
                .map(|op| &prog.hir.ops[op].body),
        );
        Some(roots)
    }

    /// Whether TLC checks anything once its search ended: a `_POSSIBLE` predicate, a
    /// POSTCONDITION, or the one that writes a trace dump
    pub(crate) fn has_checks(&self) -> bool {
        self.dumps || self.has_cfg_checks()
    }

    /// Whether the cfg, or a `-postCondition`, names any of them
    pub(crate) fn has_cfg_checks(&self) -> bool {
        self.possible || self.named || !self.postconditions.is_empty()
    }

    /// Refuses a violation TLC shows again in its diagnostic pass through an ALIAS that reads what
    /// that pass changes, such as the counters it restarts, or changes it itself
    pub(crate) fn admit_repeated(&self, m: &Machine<'_>) -> R<()> {
        let Some(op) = self.alias.as_ref().and_then(CfgOp::op) else {
            return Ok(());
        };
        let steady = Uses::PRINTS
            .with(Uses::TRACE)
            .with(Uses::LEVEL)
            .with(Uses::ACTION);
        if Analysis::after_startup(m.prog)
            .op(op)
            .without(steady)
            .is_pure()
        {
            return Ok(());
        }
        Err(Fault::unsupported(
            "an ALIAS that reads or changes the run's state, on a violation TLC prints again \
             once an invariant raised",
        ))
    }

    /// The ALIAS on `request` over `states`, resolved as TLC resolves it at each use
    fn alias_row(
        &self,
        m: &Machine<'_>,
        request: ShowRequest<'_>,
        states: &[List<Value>],
        counts: SearchCounts,
    ) -> R<WitnessValue> {
        let Some(cfg) = &self.alias else {
            // the VIEW changes what TLC prints, not the state its counterexample holds
            return Ok(WitnessValue::NonRecord);
        };
        alias_row(m, cfg, |op| alias_on(m, op, request, states, counts))
    }

    /// The state whose fingerprint TLC reads before it prints the row of the state at `k`, and
    /// its TLC level, where that is not one the search kept. An ALIAS's record gives one only
    /// where it assigns every variable (`TLCState.allAssigned`), and any other ALIAS shows the
    /// state itself
    fn unkept(
        m: &Machine<'_>,
        (state, k): (&List<Value>, usize),
        value: Option<&WitnessValue>,
        pruned: bool,
    ) -> Option<(List<Value>, u64)> {
        match value {
            Some(WitnessValue::Row(AliasRow::Shown(fields))) => {
                let field = |name: &String| {
                    let (_, v) = fields.iter().find(|(f, _)| f.as_str() == name.as_str())?;
                    Some(v.clone())
                };
                let assigned = m
                    .prog
                    .hir
                    .vars
                    .iter()
                    .map(field)
                    .collect::<Option<Vec<_>>>()?;
                // `RecordValue.toState` makes it a state of its own, at the first level
                Some((List::from(assigned), 1))
            }
            Some(
                WitnessValue::Row(AliasRow::EvalError(_))
                | WitnessValue::NonRecord
                | WitnessValue::LookupRaised,
            )
            | None => pruned.then(|| (state.clone(), k as u64 + 1)),
        }
    }

    fn shown_alias(m: &Machine<'_>, state: &List<Value>, value: &WitnessValue) -> R<DisplayRow> {
        match value {
            WitnessValue::Row(row) => aliased_row(m, state, row),
            WitnessValue::NonRecord => {
                let row = state_row(m, state)?;
                Ok(match row.kind {
                    DisplayKind::Unwritten(_) => row,
                    DisplayKind::Raw
                    | DisplayKind::NonRecord
                    | DisplayKind::EvalError
                    | DisplayKind::Record
                    | DisplayKind::Formatted => DisplayRow {
                        kind: DisplayKind::NonRecord,
                        ..row
                    },
                })
            }
            WitnessValue::LookupRaised => Err(Fault::unsupported(
                "an ALIAS whose Trace TLC's own lookup fails on a shown state, with a \
                 message the interpreter does not know",
            )),
        }
    }

    /// TLC's `Tool.checkPostCondition` over `post`: every POSTCONDITION resolved, then each
    /// in the cfg's order, on no state, up to the first that does not hold
    pub(crate) fn postconditions<C>(
        &self,
        m: &Machine<'_>,
        post: fin::Postconditions<'_, C>,
        counterexample: Counterexample,
        dumped: DumpedTrace,
    ) -> R<(Postconditions, Vec<TraceDump>)> {
        let count = self.postconditions.len();
        let command = &m.prog.command_checks;
        let totals = post.totals();
        let slots = post.executor().register_slots();
        self.emit(m, OutputEvent::Checking);
        // TLC looks each name up as it collects them, refusing one startup replaced by its
        // value (one that failed to fold stays a definition)
        let mut ops = Vec::with_capacity(count);
        let resolve = |k: usize| -> R<Option<ResolutionFailure>> {
            let cfg = &self.postconditions[k];
            let def = fold::resolve(m, cfg);
            if let FinalizerDef::Definition(op) = def {
                let at = m.prog.postcondition_locations[k].clone().ok_or_else(|| {
                    Fault::unsupported(format!(
                        "a POSTCONDITION {} whose definition has no source location",
                        cfg.name
                    ))
                })?;
                ops.push((cfg.name.clone(), op, at));
            }
            Ok(def.failure())
        };
        let checks = m.prog.possible_checks.as_ref();
        let possible = checks.map_or(&[][..], |p| &p.preds[..]);
        let mut evaluating = match post.resolve(command.len(), possible.len(), count, resolve)? {
            fin::Resolved::Evaluating(e) => e,
            fin::Resolved::Unresolved(unresolved) => {
                let unresolved = Postconditions::Unresolved {
                    name: self.postconditions[unresolved.index()].name.clone(),
                    failure: unresolved.failure(),
                    disposition: unresolved.disposition(),
                };
                return Ok((unresolved, Vec::new()));
            }
        };
        let mut written = Vec::new();
        let last = Final::new(counterexample, totals, slots);
        let mut out = Vec::with_capacity(command.len() + possible.len() + count);
        while let Some(check) = evaluating.current() {
            // `_CheckName("P")` for a `_POSSIBLE` P, the definition for a POSTCONDITION
            let (kind, name, op, args, at) = match (check, checks) {
                (Check::Command(i), _) => match &command[i] {
                    ProgramCheck::Postcondition(c) => (
                        CheckKind::Postcondition,
                        &c.name,
                        c.op,
                        &c.args[..],
                        c.at.clone(),
                    ),
                    ProgramCheck::TraceDump(dump) => {
                        let context = Context::Postcondition(last.clone());
                        let held = m.in_context(context, || dumped.write(m, dump));
                        let held = match held {
                            Ok(DumpWrite::Nothing) => None,
                            Ok(DumpWrite::Written) => {
                                written.push(dump.clone());
                                None
                            }
                            Ok(DumpWrite::Conversion(message)) => {
                                // JsonSerialize raises, but IOUtils!Serialize catches
                                // argument errors and returns a nonzero exitValue
                                let (outcome, end) = match dump.format {
                                    TraceFormat::Json => {
                                        (PostconditionHeld::Failed { message }, Held::Raised)
                                    }
                                    TraceFormat::Tla { .. } => {
                                        (PostconditionHeld::False, Held::False)
                                    }
                                };
                                Some((CheckKind::Postcondition, outcome, end))
                            }
                            Ok(DumpWrite::False) => {
                                Some((CheckKind::TraceDump, PostconditionHeld::False, Held::False))
                            }
                            Err(f @ Fault::Internal(_)) => return Err(f),
                            Err(f) if f.is_refusal() => return Err(f),
                            Err(f) => {
                                let message = CheckError::raised(f)?;
                                Some((
                                    CheckKind::TraceDump,
                                    PostconditionHeld::Failed { message },
                                    Held::Raised,
                                ))
                            }
                        };
                        let held = match held {
                            None => Held::True,
                            Some((kind, held, end)) => {
                                let (name, at) = dump.format.postcondition();
                                out.push(PostconditionOutcome {
                                    kind,
                                    name: name.into(),
                                    at: at.into(),
                                    held,
                                });
                                self.emit(m, OutputEvent::Checked);
                                end
                            }
                        };
                        match evaluating.evaluated(held) {
                            PostNext::Evaluate(e) => evaluating = e,
                            PostNext::Done(_) => break,
                        }
                        continue;
                    }
                },
                (Check::Possible(i), Some(p)) => {
                    let pred = &p.preds[i];
                    let at = pred.at.clone().ok_or_else(|| {
                        Fault::unsupported(format!(
                            "a _POSSIBLE {} whose definition has no source location",
                            pred.name
                        ))
                    })?;
                    (
                        CheckKind::Possible,
                        &pred.name,
                        p.check,
                        std::slice::from_ref(&pred.literal),
                        at,
                    )
                }
                (Check::Possible(_), None) => {
                    return Err(Fault::unsupported(
                        "a _POSSIBLE check the cfg names none of",
                    ));
                }
                (Check::Postcondition(k), _) => {
                    let (name, op, at) = &ops[k];
                    (CheckKind::Postcondition, name, *op, &[][..], at.clone())
                }
            };
            let outcome = |held| PostconditionOutcome {
                kind,
                name: name.clone(),
                at: at.clone(),
                held,
            };
            let context = Context::Postcondition(last.clone());
            let r = m.in_context(context, || m.call_written_global(op, args, &Ctx::CONSTANT));
            let held = match r {
                Ok(Value::Bool(true)) => {
                    out.push(outcome(PostconditionHeld::True));
                    Held::True
                }
                Ok(Value::Bool(false)) => {
                    out.push(outcome(PostconditionHeld::False));
                    Held::False
                }
                Ok(_) => match kind {
                    CheckKind::Postcondition => {
                        out.push(outcome(PostconditionHeld::Failed {
                            message: CheckError::non_boolean(&at),
                        }));
                        Held::Raised
                    }
                    CheckKind::TraceDump | CheckKind::Possible => {
                        return Err(Fault::unsupported(format!(
                            "a _POSSIBLE check {name} whose value is not a Boolean"
                        )));
                    }
                },
                // what follows is TLC's only if this one held, which is not known; a deadline
                // that passed stops the check for its limit instead
                Err(f @ Fault::Internal(_)) => return Err(f),
                Err(f) if f.is_refusal() && !m.expired() => {
                    out.push(outcome(PostconditionHeld::Refused(f.message().to_string())));
                    if m.search.walk.get().is_some_and(|w| w.completed.is_none()) {
                        self.emit(m, OutputEvent::Checked);
                    }
                    break;
                }
                Err(f) => {
                    out.push(outcome(PostconditionHeld::Failed {
                        message: CheckError::raised(f)?,
                    }));
                    Held::Raised
                }
            };
            self.emit(m, OutputEvent::Checked);
            match evaluating.evaluated(held) {
                PostNext::Evaluate(e) => evaluating = e,
                PostNext::Done(_) => break,
            }
        }
        let post = if out.is_empty() && !self.has_cfg_checks() {
            Postconditions::None
        } else {
            Postconditions::Ran { outcomes: out }
        };
        Ok((post, written))
    }
}

/// The counterexample TLC's `-dumpTrace` POSTCONDITIONs write
pub(crate) enum DumpedTrace {
    /// The search found none
    Empty,
    Behavior(Behavior),
    /// One TLC records in a way the interpreter does not know, for this reason
    Unknown(&'static str),
}

/// What writing a trace dump came to
pub(crate) enum DumpWrite {
    /// TLC writes no file for this counterexample
    Nothing,
    Written,
    /// Converting the counterexample failed, not the file operation
    Conversion(CheckError),
    /// The POSTCONDITION that writes it is false, as Java could not write the file
    False,
}

impl DumpedTrace {
    fn write(&self, m: &Machine<'_>, dump: &TraceDump) -> R<DumpWrite> {
        match self {
            DumpedTrace::Empty => Ok(DumpWrite::Nothing),
            // TLC writes a trace whose failure the worker that reads it reported
            DumpedTrace::Behavior(b) if !b.reported() => Ok(DumpWrite::Nothing),
            DumpedTrace::Behavior(b) => m.write_trace_dump(dump, b),
            DumpedTrace::Unknown(why) => Err(Fault::unsupported(format!("a trace dump of {why}"))),
        }
    }
}

/// Refuses `-view` with a VIEW that may give or do something else each time TLC evaluates it to
/// print a state. Startup has run, so a definition TLC computed there is the value it holds
pub(crate) fn admit_view(m: &Machine<'_>) -> Result<(), Stop> {
    let (Some(trace), Some(uses)) = (&m.prog.view_trace, view_uses(m.prog)) else {
        return Ok(());
    };
    // a definition TLC keeps no value of may draw, which the row checks as it is printed
    let uses = uses.without(Uses::DRAWS);
    if uses.observable() || uses.varies() {
        return Err(Stop::Unsupported(format!(
            "-view with the VIEW {}, whose value or effects depend on when TLC evaluates it to print a state",
            trace.name
        )));
    }
    Ok(())
}

/// The row of a state TLC prints without an ALIAS: by the VIEW under `-view`, or raw
fn state_row(m: &Machine<'_>, state: &List<Value>) -> R<DisplayRow> {
    let Some(trace) = &m.prog.view_trace else {
        return raw_row(m, state);
    };
    let refused =
        |why: String| Fault::unsupported(format!("-view with the VIEW {} {why}", trace.name));
    let drawn = || (m.rng_state(), m.random.enumerable.get());
    let before = drawn();
    let value = match view_value(m, state) {
        Ok(value) => value,
        Err(f) => match TlcError::of(&f) {
            Some(error) => return unwritten_row(m, state, RowFault::View(error)),
            None => return Err(f),
        },
    };
    let Some(value) = value else {
        return raw_row(m, state);
    };
    if drawn() != before {
        return Err(refused(
            "drawing a random value TLC draws again for each state it prints".into(),
        ));
    }
    if value.has_opaque_lazy() {
        return Err(refused(
            "giving a lazy function or filter whose TLA+ text is not preserved".into(),
        ));
    }
    crate::value::check_replay_text(&value)?;

    let elements = if let Value::Seq(xs, Dom::Tuple) = &value {
        Some(xs)
    } else {
        None
    };
    let text = match (&trace.labels, elements) {
        (ViewLabels::Named(names), Some(xs)) if names.len() == xs.len() => names
            .iter()
            .zip(xs.iter())
            .map(|(name, v)| format!("/\\ {name} = {v}\n"))
            .collect::<String>(),
        (ViewLabels::Constants { constants, reads }, Some(xs)) if *reads == xs.len() => {
            return Err(Fault::unsupported(format!(
                "VIEW {} reads the constants {}, of which -view names one that depends on Java's hash order",
                trace.name,
                constants.join(", ")
            )));
        }
        _ => {
            return Ok(DisplayRow {
                // TLC leaves no line blank after the value
                kind: DisplayKind::Formatted,
                shown: ShownState::text(value.to_string()),
            });
        }
    };
    Ok(DisplayRow {
        kind: DisplayKind::Formatted,
        shown: ShownState::text(text),
    })
}

/// The row `-view -difftrace` prints for `state` where it does not show it whole: the
/// variables that changed since the state `before` it
fn changed_row(m: &Machine<'_>, before: &List<Value>, state: &List<Value>) -> R<DisplayRow> {
    let vars = &m.prog.hir.vars;
    let prefix = if vars.len() > 1 { "/\\ " } else { "" };
    let mut text = String::new();
    for ((name, old), new) in vars.iter().zip(before.iter()).zip(state.iter()) {
        if [old, new].iter().any(|v| v.has_opaque_lazy()) {
            return Err(Fault::unsupported(
                "printing a state containing a lazy function or filter whose TLA+ text is not preserved",
            ));
        }
        let shown = new.to_string();
        if old.to_string() != shown {
            text.push_str(&format!("{prefix}{name} = {shown}\n"));
        }
    }
    Ok(DisplayRow {
        kind: DisplayKind::Formatted,
        shown: ShownState::text(text),
    })
}

/// The row of a state shown by its variables because of `fault`
fn unwritten_row(m: &Machine<'_>, state: &[Value], fault: RowFault) -> R<DisplayRow> {
    Ok(DisplayRow {
        kind: DisplayKind::Unwritten(fault),
        ..raw_row(m, state)?
    })
}

/// The row of a state TLC prints raw
pub(crate) fn raw_row(m: &Machine<'_>, state: &[Value]) -> R<DisplayRow> {
    let (text, vars, tla) = show_state(m.prog, m.budget(), state.iter().map(Some))?;
    Ok(DisplayRow {
        kind: DisplayKind::Raw,
        shown: ShownState { text, vars, tla },
    })
}

/// What an ALIAS evaluated to
enum AliasValue {
    Value(Value),
    /// It raised an error TLC's `Tool.evalAlias` catches, with this message
    Raised(String),
    /// TLC's own lookup of `Trace` raised, with a message the interpreter does not know
    LookupRaised,
}

/// The fields TLC's `Tool.evalAlias` shows and keeps for a state whose ALIAS failed with
/// `message`: the state's variables, then `_ALIASEvalError`
fn eval_error_fields(m: &Machine<'_>, state: &[Value], message: &str) -> R<Vec<(Atom, Value)>> {
    crate::render::check_width(m.prog, state.len())?;
    let i = &m.prog.interner;
    Ok(m.prog
        .hir
        .vars
        .iter()
        .zip(state.iter())
        .map(|(name, v)| (i.atom(name), v.clone()))
        .chain(std::iter::once((
            i.atom(ALIAS_EVAL_ERROR),
            Value::Str(i.atom(message)),
        )))
        .collect())
}

/// The field TLC adds to a state whose ALIAS failed
const ALIAS_EVAL_ERROR: &str = "_ALIASEvalError";

// the witness can read this string before the CLI prints any frames
fn alias_message(prog: &Program, code: Option<u16>, message: String) -> String {
    match code {
        Some(id) if prog.tool_messages => {
            format!("@!@!@STARTMSG {id}:0 @!@!@\n{message}\n@!@!@ENDMSG {id} @!@!@")
        }
        _ => message,
    }
}

/// What the cfg's ALIAS `cfg` gives where TLC evaluates it as `evaluate` does, resolved as TLC
/// resolves it at each use
fn alias_row(
    m: &Machine<'_>,
    cfg: &CfgOp,
    evaluate: impl FnOnce(OpId) -> R<AliasValue>,
) -> R<WitnessValue> {
    let unresolved = |f: ResolutionFailure| {
        let (before, after) = f.message_parts(FinalizerField::Alias);
        WitnessValue::Row(AliasRow::EvalError(alias_message(
            m.prog,
            Some(f.code()),
            format!("{before}{}{after}", cfg.name),
        )))
    };
    let op = match fold::resolve(m, cfg) {
        FinalizerDef::Definition(op) => op,
        def @ (FinalizerDef::Folded(_) | FinalizerDef::Failure(_)) => {
            let f = def
                .failure()
                .ok_or_else(|| Fault::unsupported("an unresolved ALIAS with no failure"))?;
            return Ok(unresolved(f));
        }
    };
    Ok(match evaluate(op)? {
        AliasValue::Value(Value::Rec(fields, _)) => WitnessValue::Row(AliasRow::Shown(fields)),
        // a listed function with no keys converts to a record, unlike a tuple or interval function
        AliasValue::Value(Value::Seq(xs, Dom::Listed)) if xs.is_empty() => {
            WitnessValue::Row(AliasRow::Shown(Items::empty()))
        }
        AliasValue::Value(_) => WitnessValue::NonRecord,
        AliasValue::Raised(message) => WitnessValue::Row(AliasRow::EvalError(message)),
        AliasValue::LookupRaised => WitnessValue::LookupRaised,
    })
}

/// The fields TLC shows in place of `state`, which the ALIAS gave or which hold its error
fn aliased_row(
    m: &Machine<'_>,
    state: &[Value],
    row: &AliasRow<Items<(Atom, Value)>, String>,
) -> R<DisplayRow> {
    match row {
        AliasRow::Shown(fields) => {
            let fields = fields_in_tlc_order(fields).cloned().collect::<Vec<_>>();
            match show_record(m.prog, m.budget(), &fields)? {
                Ok(row) => Ok(row),
                Err(fault) => unwritten_row(m, state, fault),
            }
        }
        AliasRow::EvalError(message) => {
            // the state's variables name no `_format`, unless one is called so
            let fields = eval_error_fields(m, state, message)?;
            match show_record(m.prog, m.budget(), &fields)? {
                Ok(row) => Ok(DisplayRow {
                    kind: DisplayKind::EvalError,
                    ..row
                }),
                Err(fault) => unwritten_row(m, state, fault),
            }
        }
    }
}

impl Program {
    /// The ALIAS whose value TLC labels each node of this run's DOT graph with, evaluating it
    /// once for each state it finds, as it writes the node. None where the run draws no graph:
    /// a list of states shows their variables
    pub(crate) fn node_alias(&self) -> Option<&CfgOp> {
        (self.plan.alias.as_ref()).filter(|_| self.draws_graph())
    }

    /// Whether the run dumps its states as a graph, whose edges are every step to a kept state
    pub(crate) fn draws_graph(&self) -> bool {
        match self.dump.as_ref().map(|d| d.format) {
            Some(DumpFormat::Dot { .. }) => true,
            Some(DumpFormat::States) | None => false,
        }
    }
}

/// What TLC labels the node of `state` with in a DOT graph under the cfg's ALIAS `cfg`
/// (`TLCState.evalStateLevelAlias`), none where the ALIAS gives no record and the state's
/// variables stand for it. TLC evaluates it as it writes the node, in the search itself and on
/// no successor state, as `label` says
pub(crate) fn node_label(
    m: &Machine<'_>,
    cfg: &CfgOp,
    state: &[Value],
    label: NodeLabel,
) -> R<Option<String>> {
    let value = alias_row(m, cfg, |op| {
        let cx = Ctx::succ(None, St::Full(state));
        let value = m.with_levels(label.level, Some(1), || {
            m.in_context(Context::Label(label), || {
                m.call_written_global(op, &[], &cx)
            })
        });
        alias_value(m, value)
    })?;
    match value {
        WitnessValue::Row(row) => {
            let row = aliased_row(m, state, &row)?;
            match row.fault() {
                None => Ok(Some(row.shown.text)),
                Some(fault) => Err(Fault::unsupported(format!(
                    "a DOT graph's node labelled by the ALIAS {}, {}",
                    cfg.name,
                    fault.refused()
                ))),
            }
        }
        WitnessValue::NonRecord => Ok(None),
        WitnessValue::LookupRaised => Err(Fault::Internal(
            "a node's label with a counterexample's lookup".into(),
        )),
    }
}

/// The ALIAS `op` for `request` over `states`, in the frame the request describes
fn alias_on(
    m: &Machine<'_>,
    op: OpId,
    request: ShowRequest<'_>,
    states: &[List<Value>],
    counts: SearchCounts,
) -> R<AliasValue> {
    let k = request.state();
    let paired = request.paired();
    let (Some(state), Some(next)) = (states.get(k), states.get(paired)) else {
        return Err(Fault::Internal(
            "an ALIAS request past the trace it shows".into(),
        ));
    };
    let records = |len: usize| -> R<Vec<Value>> {
        states
            .get(..len)
            .ok_or_else(|| Fault::Internal("short ALIAS trace prefix".into()))?
            .iter()
            .map(|s| m.state_record(s))
            .collect()
    };
    let trace = match request.trace() {
        TraceSource::Supplied(prefix) => TraceBinding::Supplied(records(prefix.len())?),
        TraceSource::WorkerLookup(at) => TraceBinding::Lookup(match at.lookup() {
            Lookup::Initial => Ok(vec![m.state_record(state)?]),
            Lookup::Stored => Ok(records(at.state() + 1)?),
            Lookup::Rebuilt => Err("a state the worker rebuilt by equality"),
        }),
        TraceSource::Unbound => TraceBinding::Unbound,
    };
    let executor = request.executor();
    let frame = Frame {
        trace,
        lookup_raised: Cell::new(false),
        totals: Totals::of_stop(tlc_workers(m), executor, StopCounts::AtStop(counts)),
        slots: executor.register_slots(),
    };
    // the state's level, and that of the state TLC pairs it with as its successor
    let (level, successor) = (k as u64 + 1, paired as u64 + 1);
    let cx = Ctx {
        cur: St::Full(state),
        next: St::Full(next),
        ..Ctx::CONSTANT
    };
    let (r, lookup_raised) = m.with_levels(level, Some(successor), || {
        m.in_context(Context::Alias(frame), || {
            let r = m.call_written_global(op, &[], &cx);
            let raised = matches!(&*m.context(), Context::Alias(f) if f.lookup_raised.get());
            (r, raised)
        })
    });
    // TLC's own lookup raises where the interpreter has no state to give
    if r.is_err() && lookup_raised {
        return Ok(AliasValue::LookupRaised);
    }
    alias_value(m, r)
}

/// What an ALIAS evaluated to, its error caught where TLC's `Tool.evalAlias` catches it
fn alias_value(m: &Machine<'_>, evaluated: R<Value>) -> R<AliasValue> {
    match evaluated {
        Ok(v) => Ok(AliasValue::Value(v)),
        Err(f) if f.is_refusal() => Err(f),
        // `Tool.evalAlias` catches an `EvalException` and an `Assert` failure, and nothing else
        Err(f) => match f.class().tlc_exception() {
            Some(TlcException::Eval | TlcException::Runtime) => {
                let error = f.into_deferred().map_err(|refusal| refusal.into_fault())?;
                Ok(AliasValue::Raised(alias_message(
                    m.prog,
                    error.message_code(),
                    error.message().to_owned(),
                )))
            }
            Some(TlcException::Fingerprint) | None => Err(Fault::unsupported(format!(
                "an ALIAS that raises an error TLC's evaluation of it does not catch: {}",
                f.message()
            ))),
        },
    }
}

/// The action into each state of a trace after the first, and whether the worker whose
/// counterexample it is reported the failure itself, which TLC's `CounterExample` records
#[derive(Clone, Copy)]
pub(crate) struct TraceSteps<'a> {
    pub(crate) actions: &'a [Option<Label>],
    pub(crate) reported: bool,
    /// How a lasso goes on from its last state
    pub(crate) close: Option<&'a ClosingStep>,
}

/// The action a lasso closes by
#[derive(Clone)]
pub(crate) enum ClosingAction {
    /// The one that takes the step, none where the search did not keep it
    Taken(Option<Label>),
    /// No action, TLC's `Action.UNKNOWN`: a stutter on an initial state, which no action
    /// reached, and every stutter of TLC's simulator
    Unnamed,
}

/// The step a lasso closes with, which TLC's counterexample records as one more
#[derive(Clone)]
pub(crate) struct ClosingStep {
    pub(crate) action: ClosingAction,
    /// The state it goes back to, the last itself for a stutter
    pub(crate) to: usize,
}

impl TraceSteps<'_> {
    /// A trace of one state, whose worker reported it
    pub(crate) const INITIAL: TraceSteps<'static> = TraceSteps {
        actions: &[],
        reported: true,
        close: None,
    };

    /// The behavior through `states`, the first of the trace's states, with their steps
    fn behavior(self, states: Vec<Value>) -> R<Behavior> {
        let steps = self
            .actions
            .get(..states.len().saturating_sub(1))
            .ok_or_else(|| Fault::Internal("short action list for counterexample".into()))?
            .to_vec();
        Ok(Behavior::new(states, steps, self.reported)?.closing(self.close.cloned()))
    }
}

/// The states of a temporal property's lasso, as TLC's liveness printer shows them
pub(crate) struct LassoStates {
    pub(crate) states: Vec<List<Value>>,
    /// How many come before the cycle
    pub(crate) stem: usize,
    pub(crate) close: LassoClose,
    /// The action into each state after the first
    pub(crate) actions: Vec<Option<Label>>,
    /// The action back to the cycle's first state, where the cycle does not stutter
    pub(crate) back: Option<Label>,
}

/// The states of a finite path to a violated safety part of a temporal property
pub(crate) struct PrefixStates {
    pub(crate) states: Vec<List<Value>>,
    /// The action into each state after the first
    pub(crate) actions: Vec<Option<Label>>,
}

impl LassoStates {
    /// The step it closes with. TLC records a stutter with the action that reached the state
    pub(crate) fn closing(&self) -> ClosingStep {
        let last = self.states.len().saturating_sub(1);
        match self.close {
            LassoClose::BackTo(to) => ClosingStep {
                action: ClosingAction::Taken(self.back.clone()),
                to,
            },
            LassoClose::Stutter => ClosingStep {
                action: match self.actions.last() {
                    Some(reached) => ClosingAction::Taken(reached.clone()),
                    None => ClosingAction::Unnamed,
                },
                to: last,
            },
        }
    }

    /// The step a simulated behavior's lasso closes with, whose stutter names no action
    fn simulated_closing(&self) -> ClosingStep {
        match self.close {
            LassoClose::BackTo(_) => self.closing(),
            LassoClose::Stutter => ClosingStep {
                action: ClosingAction::Unnamed,
                ..self.closing()
            },
        }
    }
}

impl Finalizers {
    /// The row TLC prints for `request`: under the ALIAS, or the state itself without one.
    /// `last` is whether the printer shows the last of `states` whole under `-difftrace`. Also
    /// gives the ALIAS's value, where there is one
    fn row(
        &self,
        m: &Machine<'_>,
        request: ShowRequest<'_>,
        states: &[List<Value>],
        counts: SearchCounts,
        last: WholeLast,
    ) -> R<(DisplayRow, Option<WitnessValue>)> {
        let k = request.state();
        if self.alias.is_some() {
            let value = match self.alias_row(m, request, states, counts) {
                Ok(value) => value,
                Err(f) => {
                    let why = m.endless(f)?;
                    let row = unwritten_row(m, &states[k], RowFault::Recursion { why })?;
                    return Ok((row, None));
                }
            };
            let row = Self::shown_alias(m, &states[k], &value)?;
            return Ok((row, Some(value)));
        }
        let whole = k == 0 || (last == WholeLast::Yes && k + 1 == states.len());
        let row = match &m.prog.view_trace {
            Some(trace) if trace.diff && !whole => changed_row(m, &states[k - 1], &states[k]),
            _ => state_row(m, &states[k]),
        };
        Ok((row?, None))
    }

    /// The row a report shows for a state past the one TLC's printer threw on, for which TLC
    /// evaluates nothing: by the ALIAS where evaluating it leaves no trace of itself, and by the
    /// state's variables otherwise
    fn row_past(
        &self,
        m: &Machine<'_>,
        request: ShowRequest<'_>,
        states: &[List<Value>],
        counts: SearchCounts,
    ) -> R<DisplayRow> {
        let k = request.state();
        let quiet = match &self.alias {
            Some(cfg) => cfg.op().is_none_or(|op| {
                let uses = Analysis::after_startup(m.prog).op(op);
                !uses.without(Uses::PRINTS).observable()
            }),
            None => true,
        };
        if !quiet {
            return raw_row(m, &states[k]);
        }
        let before = m.output.prints.len();
        let row = self.row(m, request, states, counts, WholeLast::Yes);
        m.output.prints.split_off(before);
        match row {
            Err(f) if !matches!(f, Fault::Internal(_)) => raw_row(m, &states[k]),
            row => row.map(|(row, _)| row),
        }
    }

    /// What the POSTCONDITIONs did where TLC runs none: nothing, or nothing for a cfg naming any
    pub(crate) fn not_run(&self) -> Postconditions {
        if self.has_cfg_checks() {
            Postconditions::NotRun
        } else {
            Postconditions::None
        }
    }

    /// Whether TLC prints a state otherwise than by its variables: under the cfg's ALIAS, or
    /// by its VIEW under `-view`
    pub(crate) fn has_alias(&self) -> bool {
        self.alias.is_some() || self.view
    }

    /// What TLC's finalizers did on a failure: the printed rows where an ALIAS shows them, the
    /// worker's walk as `witness` ended, and the POSTCONDITIONs on its counterexample over
    /// `states` and their `steps` with the search's `counts`
    pub(crate) fn after_witness<'p, C: CounterexampleValues>(
        &self,
        m: &Machine<'_>,
        rows: Option<Rows>,
        witness: WitnessEnd<'p, C>,
        (states, steps): (&[List<Value>], TraceSteps<'_>),
        counts: SearchCounts,
    ) -> R<Finalized> {
        let name = (self.alias.as_ref().map(|op| &op.name)).or(m
            .prog
            .view_trace
            .as_ref()
            .map(|v| &v.name));
        let alias = rows.zip(name).map(|(r, name)| AliasedTrace {
            name: name.clone(),
            rows: r.0,
        });
        let none = || (self.not_run(), Vec::new());
        let (witness, (postconditions, trace_dumps)) = match witness {
            WitnessEnd::Ready(ce) => {
                let prefix = |n| {
                    states
                        .get(..n)
                        .ok_or_else(|| Fault::Internal("short counterexample".into()))
                };
                let raw = |n| steps.behavior(records(m, prefix(n)?)?);
                let states =
                    |b: Behavior| (Counterexample::States(b.clone()), DumpedTrace::Behavior(b));
                let (counterexample, dumped) = match ce.kind() {
                    CounterexampleKind::RawStates(n) => states(raw(n)?),
                    CounterexampleKind::SafetyPrefix(n) if self.alias.is_none() => states(raw(n)?),
                    CounterexampleKind::Aliased(n) | CounterexampleKind::SafetyPrefix(n) => {
                        match ce.values().values(m, prefix(n)?)? {
                            Some(values) => states(steps.behavior(values)?),
                            None => (
                                Counterexample::Unreadable,
                                DumpedTrace::Unknown("a trace whose ALIAS raised on a state"),
                            ),
                        }
                    }
                    // TLC's liveness printer shows a lasso through the ALIAS and records its
                    // raw states
                    CounterexampleKind::Lasso { states: n, .. } => states(raw(n)?),
                    CounterexampleKind::Empty => (Counterexample::Empty, DumpedTrace::Empty),
                };
                let post = match ce.postconditions(tlc_workers(m), StopCounts::AtStop(counts)) {
                    Some(post) if self.has_checks() => {
                        self.postconditions(m, post, counterexample, dumped)?
                    }
                    _ => none(),
                };
                (WitnessOutcome::Ready, post)
            }
            WitnessEnd::Failed(f) => (WitnessOutcome::Failed(f.kind()), none()),
            WitnessEnd::NotScheduled => (WitnessOutcome::NotScheduled, none()),
        };
        Ok(Finalized {
            alias,
            witness,
            postconditions,
            transcript: self.transcript(m),
            trace_dumps,
        })
    }

    /// TLC's finalizers on a failure on an initial state: its row, then the POSTCONDITIONs on
    /// its raw state where `failure` says they follow
    pub(crate) fn initial<'p>(
        &self,
        m: &Machine<'_>,
        failure: InitialFailure<'p>,
        state: &List<Value>,
        counts: SearchCounts,
    ) -> R<Finalized> {
        let show = failure.show();
        let states = std::slice::from_ref(state);
        self.begin(m);
        let row = match show.request() {
            // the message of an initial state's failure carries the state with no fingerprint
            Some(request) => {
                let (row, value) = self.row(m, request, states, counts, WholeLast::Yes)?;
                written_alias(
                    m,
                    value.as_ref(),
                    &row,
                    "the message of an initial state's failure",
                )?;
                row
            }
            None => raw_row(m, state)?,
        };
        if self.view && self.alias.is_none() && row.throws() {
            return Err(Fault::unsupported(format!(
                "-view with the VIEW {} failing on an initial state, where TLC reports the VIEW's \
                 error in place of the state's",
                m.prog.view_trace.as_ref().map_or("", |v| &v.name)
            )));
        }
        let threw = row.throws();
        let (row, witness) = if threw {
            show.threw(row)
        } else {
            show.shown(row)
        };
        // TLC shows the state inside its error, after the ALIAS printed
        self.emit(m, OutputEvent::Header);
        if threw {
            self.emit(m, OutputEvent::Threw);
        }
        self.emit(m, OutputEvent::Row);
        let trace = (states, TraceSteps::INITIAL);
        self.after_witness(m, Some(Rows(vec![row])), witness, trace, counts)
    }

    /// The header and rows TLC's liveness printer prints once it has evaluated every row, and
    /// whether Java threw as it wrote one
    fn print_rows(&self, m: &Machine<'_>, rows: &Rows, safety: bool) -> bool {
        self.emit(m, OutputEvent::Header);
        if safety {
            self.emit(m, OutputEvent::Behavior);
        }
        let threw = rows.0.iter().position(DisplayRow::throws);
        for k in 0..rows.0.len() {
            if threw == Some(k) {
                self.emit(m, OutputEvent::Threw);
            }
            self.emit(m, OutputEvent::Row);
        }
        threw.is_some()
    }

    /// The witness ALIAS on each state of the worker's counterexample over `states`
    pub(crate) fn witness_aliases<'p>(
        &self,
        m: &Machine<'_>,
        mut aliases: WitnessAliases<'p, Values>,
        states: &[List<Value>],
        counts: SearchCounts,
    ) -> R<WitnessEnd<'p, Values>> {
        loop {
            match aliases.next() {
                AliasNext::Evaluate(pending) => {
                    match self.alias_row(m, pending.request(), states, counts) {
                        Ok(value) => aliases = pending.evaluated(value),
                        Err(f) => {
                            m.endless(f)?;
                            return Ok(pending.overflowed());
                        }
                    }
                }
                AliasNext::Done(end) => return Ok(end),
            }
        }
    }
}

/// What TLC's liveness printer runs again as it prints a lasso or a safety-temporal
/// violation's trace, at the points [`LassoNext`] schedules
/// The states a counterexample's printer shows, as one walk: each as TLC's recovery rebuilt
/// it once it is recovered, which can be built otherwise than the state the graph keeps for
/// its fingerprint, and the graph's state until then
pub(crate) struct RecoveredWalk(Vec<List<Value>>);

impl RecoveredWalk {
    /// The walk over the graph's `states`, none recovered yet
    pub(crate) fn of(states: &[List<Value>]) -> Self {
        Self(states.to_vec())
    }

    /// Its states, by index
    pub(crate) fn states(&self) -> &[List<Value>] {
        &self.0
    }

    /// Records state `i` as the recovery rebuilt it
    pub(crate) fn recovered(&mut self, i: usize, state: List<Value>) -> R<()> {
        let slot = self
            .0
            .get_mut(i)
            .ok_or_else(|| Fault::unsupported("a recovered state past the trace"))?;
        *slot = state;
        Ok(())
    }
}

pub(crate) trait LivenessRecovery {
    /// Recover the trace's states `from..=through` into `walk`: the first state by Init, each
    /// later one by Next from the state before it
    fn recover(&mut self, from: usize, through: usize, walk: &mut RecoveredWalk) -> R<()>;
    /// Evaluate the temporal properties again on the trace to name the violated one, on a
    /// safety-temporal violation's finite trace where `safety_prefix`
    fn name(&mut self, safety_prefix: bool) -> R<()>;
    /// Recover the closing step from the last state back to the state at index `to`
    fn close(&mut self, to: usize) -> R<()>;
}

/// The recovery of a graph that does not keep TLC's schedule, which runs nothing again: the
/// liveness check refuses its trace wherever running Init and Next again could print or
/// write a register
pub(crate) struct Unreplayed;

impl LivenessRecovery for Unreplayed {
    fn recover(&mut self, _: usize, _: usize, _: &mut RecoveredWalk) -> R<()> {
        Ok(())
    }

    fn name(&mut self, _: bool) -> R<()> {
        Ok(())
    }

    fn close(&mut self, _: usize) -> R<()> {
        Ok(())
    }
}

/// Rows the printer shows with no finalizer to evaluate them
#[derive(Default)]
struct NoRows(usize);

impl RowSink for NoRows {
    type Row = ();
    fn push(&mut self, (): ()) {
        self.0 += 1;
    }
}

/// Whether the POSTCONDITIONs of `finalizers` follow a temporal property's violation that
/// ends as `end`
pub(crate) fn liveness_postconditions(finalizers: Option<&Finalizers>, end: CheckEnd) -> bool {
    finalizers.is_some_and(|f| f.has_checks() && fin::finalizers_follow(CheckMode::Bfs, end))
}

/// TLC's liveness printer over `lasso` where no finalizer runs: only the recovery `recovery`
/// makes, in TLC's order
pub(crate) fn recover_liveness(
    lasso: Lasso<'_>,
    states: &[List<Value>],
    recovery: &mut dyn LivenessRecovery,
) -> R<()> {
    let mut walk = RecoveredWalk::of(states);
    let mut display = lasso.display(NoRows::default());
    loop {
        display = match display.next() {
            LassoNext::Recover(r) => {
                recovery.recover(r.from(), r.through(), &mut walk)?;
                r.recovered()
            }
            LassoNext::Show(pending) => pending.shown(()),
            LassoNext::Name(n) => {
                recovery.name(n.safety_prefix())?;
                n.named()
            }
            LassoNext::Close(c) => {
                recovery.close(c.to())?;
                c.closed()
            }
            LassoNext::Done(..) => return Ok(()),
        };
    }
}

impl Finalizers {
    /// TLC's liveness printer over `lasso`, whose states are `states`: the recovery
    /// `recovery` makes, interleaved with the ALIAS rows in TLC's order, the naming of the
    /// property and the closing step, then the POSTCONDITIONs on its raw states with the
    /// search's `counts`
    pub(crate) fn print_liveness(
        &self,
        m: &Machine<'_>,
        lasso: Lasso<'_>,
        (states, steps): (&[List<Value>], TraceSteps<'_>),
        counts: SearchCounts,
        recovery: &mut dyn LivenessRecovery,
    ) -> R<Finalized> {
        let f = self;
        // the rows and the POSTCONDITIONs read the states as the recovery rebuilt them
        let mut walk = RecoveredWalk::of(states);
        let mut display = lasso.display(Rows::default());
        // the ALIAS's value on each state shown, which a finite violation's counterexample holds
        let mut values = Values::default();
        f.begin(m);
        loop {
            display = match display.next() {
                LassoNext::Recover(r) => {
                    recovery.recover(r.from(), r.through(), &mut walk)?;
                    r.recovered()
                }
                LassoNext::Show(pending) => {
                    let request = pending.request();
                    let (row, value) = f.row(m, request, walk.states(), counts, WholeLast::No)?;
                    written_alias(m, value.as_ref(), &row, "a liveness trace")?;
                    if let Some(value) = value {
                        values.push(value);
                    }
                    pending.shown(row)
                }
                // TLC names the property before it prints its error and the rows
                LassoNext::Name(n) => {
                    recovery.name(n.safety_prefix())?;
                    if f.print_rows(m, n.rows(), n.safety_prefix()) {
                        let (rows, witness) = n.threw();
                        let trace = (walk.states(), steps);
                        return f.after_witness(m, Some(rows), witness, trace, counts);
                    }
                    n.named()
                }
                // and recovers the closing step once it printed them, before "Back to state"
                LassoNext::Close(c) => {
                    recovery.close(c.to())?;
                    c.closed()
                }
                LassoNext::Done(rows, witness) => {
                    let trace = (walk.states(), steps);
                    let witness = witness.holding(values);
                    return f.after_witness(m, Some(rows), witness, trace, counts);
                }
            };
        }
    }
}

/// The error TLC raises writing the record an ALIAS gave, if it gave one
/// before Java threw on `row`, which it does on the first field that a `_format` shows
fn alias_text_error(
    m: &Machine<'_>,
    value: Option<&WitnessValue>,
    row: &DisplayRow,
) -> R<Option<Fault>> {
    match value {
        Some(WitnessValue::Row(AliasRow::Shown(fields))) => {
            let values = fields_in_tlc_order(fields)
                .filter(|(name, _)| !row.throws() || name.as_str() != FORMAT)
                .map(|(_, v)| v);
            let written = if row.throws() { 1 } else { usize::MAX };
            text_error(m, values.take(written))
        }
        Some(
            WitnessValue::Row(AliasRow::EvalError(_))
            | WitnessValue::NonRecord
            | WitnessValue::LookupRaised,
        )
        | None => Ok(None),
    }
}

/// Refuses an ALIAS whose record TLC fails to write `place`, where the error leaves the printer
/// for a caller that replaces the verdict's exit
fn written_alias(
    m: &Machine<'_>,
    value: Option<&WitnessValue>,
    row: &DisplayRow,
    place: &str,
) -> R<()> {
    match alias_text_error(m, value, row)? {
        None => Ok(()),
        Some(f) => Err(Fault::unsupported(format!(
            "an ALIAS whose value TLC cannot write in {place}: {}",
            f.message()
        ))),
    }
}

/// The values a counterexample holds of its own, which only the witness ALIAS gives
pub(crate) trait CounterexampleValues {
    /// The values, each on the state of `states` at its index; none where TLC's own lookup
    /// raised on any, whose record the interpreter does not know
    fn values(&self, m: &Machine<'_>, states: &[List<Value>]) -> R<Option<Vec<Value>>>;
}

impl CounterexampleValues for Values {
    fn values(&self, m: &Machine<'_>, states: &[List<Value>]) -> R<Option<Vec<Value>>> {
        if states.len() != self.0.len() {
            return Err(Fault::Internal("wrong number of witness ALIAS rows".into()));
        }
        let mut out = Vec::with_capacity(self.0.len());
        for (v, state) in self.0.iter().zip(states) {
            out.push(match v {
                WitnessValue::Row(AliasRow::Shown(fields)) => {
                    Value::Rec(fields.clone(), warpspec_tlc_value::RecordForm::Record)
                }
                WitnessValue::NonRecord => m.state_record(state)?,
                // `Tool.evalAlias` keeps the state with the error beside it, as built
                WitnessValue::Row(AliasRow::EvalError(message)) => {
                    Value::written_record(eval_error_fields(m, state, message)?, m.budget())?
                }
                WitnessValue::LookupRaised => return Ok(None),
            });
        }
        Ok(Some(out))
    }
}

impl CounterexampleValues for NoValues {
    fn values(&self, _: &Machine<'_>, _: &[List<Value>]) -> R<Option<Vec<Value>>> {
        Ok(Some(Vec::new()))
    }
}

/// The records of `states`, as `Trace` and `CounterExample` hold them
fn records(m: &Machine<'_>, states: &[List<Value>]) -> R<Vec<Value>> {
    states.iter().map(|s| m.state_record(s)).collect()
}

/// TLC's printer over a finite trace, driven by the search's own recovery walk: the walk
/// reports each state it recovers, and the printer shows the rows due once it has
pub(crate) struct Printer<'f, 'p> {
    finalizers: &'f Finalizers,
    states: &'f [List<Value>],
    counts: SearchCounts,
    perms: &'f Permutations,
    /// The error that kept TLC from printing the next state
    unshown: Option<Unshown>,
    at: Option<PrinterAt<'p>>,
    /// Whether message 2121 ("The behavior up to this point is:") has been recorded
    behavior_emitted: Cell<bool>,
    /// The prints and register writes its rows made, which are not the walk's effects
    made: Cell<(usize, u64)>,
    /// Whether the printer threw on a row, after which TLC recovers no more states for it
    threw: Cell<bool>,
}

enum PrinterAt<'p> {
    /// Waiting on a recovery the walk has not reported yet
    Waiting(PendingRecovery<'p, Rows>),
    Ended(DisplayEnd<'p, Rows>),
}

impl<'f, 'p> Printer<'f, 'p> {
    /// The printer over `states` from its start, having shown what it shows before any
    /// recovery
    pub(crate) fn start(
        m: &Machine<'_>,
        finalizers: &'f Finalizers,
        states: &'f [List<Value>],
        display: Display<'p, Rows>,
        counts: SearchCounts,
        perms: &'f Permutations,
    ) -> R<Self> {
        finalizers.begin(m);
        // a worker prints its error before it recovers the trace
        finalizers.emit(m, OutputEvent::Header);
        let mut printer = Printer {
            finalizers,
            states,
            counts,
            perms,
            unshown: None,
            at: None,
            behavior_emitted: Cell::new(false),
            made: Cell::new((0, 0)),
            threw: Cell::new(false),
        };
        printer.at = Some(printer.advance(m, display)?);
        Ok(printer)
    }

    /// Shows every row due until the next recovery, or the end
    fn advance(&mut self, m: &Machine<'_>, mut display: Display<'p, Rows>) -> R<PrinterAt<'p>> {
        let pruned = display.trace().end() == FiniteEnd::Pruned;
        // TLC recovers the first state of a longer trace by its fingerprint and keeps that
        // with the ALIAS's record (`TLCStateInfo.fp`), where it holds an initial parent itself
        let recovered = display.trace().expanded() > 0;
        loop {
            match display.next() {
                DisplayNext::Recover(pending) => return Ok(PrinterAt::Waiting(pending)),
                DisplayNext::Show(pending) => {
                    if !self.behavior_emitted.replace(true) {
                        self.finalizers.emit(m, OutputEvent::Behavior);
                    }
                    if !pending.printed() {
                        let request = pending.request();
                        let row =
                            (self.finalizers).row_past(m, request, self.states, self.counts)?;
                        self.finalizers.emit(m, OutputEvent::Row);
                        display = pending.shown(row);
                        continue;
                    }
                    let before = (m.output.prints.len(), m.registers.writes.get());
                    let request = pending.request();
                    let k = request.state();
                    let (row, value) = self.finalizers.row(
                        m,
                        request,
                        self.states,
                        self.counts,
                        WholeLast::Yes,
                    )?;
                    let pruned = pruned && k + 1 == self.states.len();
                    let unkept =
                        Finalizers::unkept(m, (&self.states[k], k), value.as_ref(), pruned);
                    // TLC writes the row's text before it reads the fingerprint
                    let text = alias_text_error(m, value.as_ref(), &row)?;
                    let raised = match (text, unkept) {
                        (Some(f), _) => Some(f),
                        (None, _) if row.throws() => None,
                        (None, Some((t, level))) if k > 0 || !recovered => {
                            state_error(m, m.prog, self.perms, &t, level)?
                        }
                        (None, Some(_) | None) => None,
                    };
                    let (prints, writes) = self.made.get();
                    self.made.set((
                        prints + m.output.prints.len() - before.0,
                        writes + (m.registers.writes.get() - before.1),
                    ));
                    if let Some(fault) = raised {
                        let met = Unshown::of(&fault)?;
                        let raised = met.raised;
                        self.unshown = Some(met);
                        self.finalizers.emit(m, OutputEvent::Interrupted);
                        return Ok(PrinterAt::Ended(pending.unshown(raised)));
                    }
                    display = if row.throws() {
                        self.threw.set(true);
                        self.finalizers.emit(m, OutputEvent::Threw);
                        pending.threw(row)
                    } else {
                        pending.shown(row)
                    };
                    self.finalizers.emit(m, OutputEvent::Row);
                }
                DisplayNext::Raw(pending) => {
                    if !self.behavior_emitted.replace(true) {
                        self.finalizers.emit(m, OutputEvent::Behavior);
                    }
                    let row = state_row(m, &self.states[0])?;
                    display = if row.throws() {
                        self.threw.set(true);
                        self.finalizers.emit(m, OutputEvent::Threw);
                        pending.threw(row)
                    } else {
                        pending.shown(row)
                    };
                    self.finalizers.emit(m, OutputEvent::Row);
                }
                DisplayNext::Done(end) => return Ok(PrinterAt::Ended(end)),
            }
        }
    }

    /// The prints and register writes the rows shown so far made
    pub(crate) fn made(&self) -> (usize, u64) {
        self.made.get()
    }

    /// Whether the printer threw on a row, so that the walk it waits on ends there
    pub(crate) fn threw(&self) -> bool {
        self.threw.get()
    }

    /// The error that kept TLC from printing the next state, where one did
    pub(crate) fn unshown(&self) -> Option<&Unshown> {
        self.unshown.as_ref()
    }

    /// The walk recovered the state at `k`, and every state before it
    pub(crate) fn reached(&mut self, m: &Machine<'_>, k: usize) -> R<()> {
        let at = self.at.take().expect("the printer is between operations");
        self.at = Some(match at {
            PrinterAt::Waiting(pending) if pending.op().last() == k => {
                self.advance(m, pending.recovered())?
            }
            PrinterAt::Waiting(pending) if pending.op().last() < k => {
                return Err(Fault::unsupported(
                    "a recovery walk past a state TLC's printer recovers apart",
                ));
            }
            // a state the walk recovers that the printer has no recovery for
            at @ (PrinterAt::Waiting(_) | PrinterAt::Ended(_)) => at,
        });
        Ok(())
    }

    /// The walk failed as TLC's does, with `kind`
    pub(crate) fn failed(&mut self, m: &Machine<'_>, kind: RecoveryFailureKind) -> R<()> {
        let at = self.at.take().expect("the printer is between operations");
        self.at = Some(match at {
            PrinterAt::Waiting(pending) => {
                let ended = pending.failed(kind).map_err(|_| {
                    Fault::unsupported(format!(
                        "a recovery failure ({kind:?}) after which TLC prints another state than \
                         the search's"
                    ))
                })?;
                self.finalizers.emit(m, OutputEvent::Interrupted);
                PrinterAt::Ended(ended)
            }
            PrinterAt::Ended(_) => {
                return Err(Fault::unsupported(
                    "a recovery failure after TLC's printer was done",
                ));
            }
        });
        Ok(())
    }

    /// The printer once the walk ended, and [`Self::unshown`]. `walked` says whether the walk ran Next again; where
    /// TLC's own recovery evaluates nothing, its recoveries each give the search's state
    pub(crate) fn end(
        mut self,
        m: &Machine<'_>,
        walked: bool,
    ) -> R<(DisplayEnd<'p, Rows>, Option<Unshown>)> {
        loop {
            match self.at.take().expect("the printer is between operations") {
                PrinterAt::Ended(end) => return Ok((end, self.unshown)),
                PrinterAt::Waiting(pending) if !walked => {
                    self.at = Some(self.advance(m, pending.recovered())?);
                }
                PrinterAt::Waiting(_) => {
                    return Err(Fault::unsupported(
                        "a recovery TLC's printer makes that the search's walk did not",
                    ));
                }
            }
        }
    }
}

/// TLC's finalizers that follow the search's end: the ALIAS on a temporal property's lasso
/// and the POSTCONDITIONs after it, or after a search that found no failure, reading the
/// search's totals. A failure's finalizers already ran where its trace was printed, and a
/// refusal of any of them keeps what startup printed
pub(crate) fn finish_search(
    m: &Machine<'_>,
    verdict: &Verdict,
    stats: &Stats,
    ending: Ending,
) -> Result<Finalized, Stop> {
    let finalized = finish(m, verdict, stats, ending)?;
    if let Some(view) = &m.prog.view_trace
        && finalized.alias.is_none()
        && prints_state(verdict)
    {
        return Err(Stop::Unsupported(format!(
            "-view with the VIEW {}, by which TLC prints the state in this error",
            view.name
        )));
    }
    if let Verdict::Continued(failures) = verdict {
        admit_continued(failures)?;
    }
    Ok(finalized)
}

/// Checks that the trace of each failure a search went on from shows its ALIAS rows
fn admit_continued(failures: &[ContinueFailure]) -> Result<(), Stop> {
    let shown = |trace: Option<&Trace>, alias: Option<&AliasedTrace>| {
        trace
            .zip(alias)
            .is_none_or(|(trace, alias)| trace.shows(alias))
    };
    let agree = failures.iter().all(|f| {
        let again = |d: &RepeatedViolation| {
            let alias = d.display.as_ref().and_then(RepeatedDisplay::alias);
            shown(Some(&d.trace), alias)
        };
        let alias = f.display.as_ref().and_then(|d| d.first.alias());
        shown(f.trace.as_ref(), alias) && f.diagnostics.iter().all(again)
    });
    if !agree {
        return Err(Stop::Fault(
            "a continued failure's trace and its ALIAS rows disagree".into(),
        ));
    }
    Ok(())
}

/// Whether TLC prints a state for `verdict`
fn prints_state(verdict: &Verdict) -> bool {
    match verdict {
        Verdict::Passed
        | Verdict::NoNextAction
        | Verdict::Assumption { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::SpecError { .. } => false,
        Verdict::InitTemporalError { reported, .. } => reported.is_some(),
        Verdict::InitError { at, .. } => match at {
            InitStep::Predicate => false,
            InitStep::Incomplete | InitStep::Unprintable | InitStep::State(..) => true,
        },
        Verdict::Violated { .. }
        | Verdict::InvariantError { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. }
        | Verdict::NextError { .. }
        | Verdict::LivenessError { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::ActionPropertyError { .. }
        | Verdict::Continued(_) => true,
    }
}

fn finish(
    m: &Machine<'_>,
    verdict: &Verdict,
    stats: &Stats,
    ending: Ending,
) -> Result<Finalized, Stop> {
    let finalizers = Finalizers::of(m.prog).ok_or_else(|| {
        Stop::Unsupported("a search that finalized with no ALIAS or POSTCONDITION".into())
    })?;
    let counts = search_counts(m, stats);
    let follow = |end| finalizers.has_checks() && fin::finalizers_follow(CheckMode::Bfs, end);
    match ending {
        Ending::Failure(finalized) => Ok(finalized),
        Ending::Lasso(walk) => {
            let lasso = Lasso::new(
                walk.stem,
                walk.states.len(),
                walk.close,
                follow(CheckEnd::LivenessViolated),
            )
            .ok_or_else(|| {
                Stop::Unsupported("a lasso TLC's liveness printer cannot show".into())
            })?;
            // only a search whose graph keeps TLC's schedule runs the recovery again, and it
            // finalizes its lasso where it meets it
            let closing = walk.closing();
            let steps = TraceSteps {
                actions: &walk.actions,
                reported: true,
                close: Some(&closing),
            };
            finalizers
                .print_liveness(m, lasso, (&walk.states, steps), counts, &mut Unreplayed)
                .map_err(stop)
        }
        Ending::Prefix(path) => {
            let prefix = Lasso::safety_prefix(path.states.len(), follow(CheckEnd::Answered))
                .ok_or_else(|| Stop::Unsupported("an empty safety-temporal trace".into()))?;
            let steps = TraceSteps {
                actions: &path.actions,
                reported: true,
                close: None,
            };
            // the search over every state requires a recovery that does nothing observable
            finalizers
                .print_liveness(m, prefix, (&path.states, steps), counts, &mut Unreplayed)
                .map_err(stop)
        }
        // TLC returns before postconditions when Init succeeds with no actions.
        // a failed initial check has already run its own finalizers
        Ending::NoTrace { .. }
            if !follow(verdict_end(verdict))
                || (matches!(verdict, Verdict::Passed)
                    && m.actions.get().is_some_and(Vec::is_empty)) =>
        {
            let post = finalizers.not_run();
            Ok(if matches!(verdict, Verdict::Passed) {
                Finalized::nothing(post)
            } else {
                Finalized::failure(post, None, false)
            })
        }
        // a failure that printed no trace leaves a trace dump nothing to write
        Ending::NoTrace { .. }
            if !finalizers.has_cfg_checks() && !matches!(verdict, Verdict::Passed) =>
        {
            Ok(Finalized::failure(finalizers.not_run(), None, false))
        }
        Ending::NoTrace { .. } if verdict_end(verdict) == CheckEnd::InitIncomplete => Ok(
            Finalized::failure(Postconditions::OverIncompleteInit, None, false),
        ),
        Ending::NoTrace { initial } => match verdict {
            // `-continue` forgets the violations it went on from, so once it finds every state
            // TLC's checks read no counterexample
            Verdict::Passed | Verdict::Continued(_) => {
                let post = fin::Postconditions::after_success(
                    tlc_workers(m),
                    StopCounts::AtStop(SearchCounts { initial, ..counts }),
                );
                let (postconditions, _) = finalizers
                    .postconditions(m, post, Counterexample::Empty, DumpedTrace::Empty)
                    .map_err(stop)?;
                Ok(Finalized {
                    transcript: finalizers.transcript(m),
                    ..Finalized::nothing(postconditions)
                })
            }
            Verdict::Violated { .. }
            | Verdict::NoNextAction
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
            | Verdict::SpecError { .. } => Err(Stop::Unsupported(
                "POSTCONDITIONs after a failure that printed no trace".into(),
            )),
        },
    }
}

/// What `m`'s search counted where it stopped, as `stats` gives it
pub(crate) fn search_counts(m: &Machine<'_>, stats: &Stats) -> SearchCounts {
    SearchCounts {
        generated: stats.generated,
        distinct: stats.distinct,
        queue: stats.queue,
        diameter: reporting_diameter(m.search.diameter.get().unwrap_or(1)),
        initial: stats.init.map_or(stats.generated, |i| i.generated),
        duration: m.began.elapsed().as_secs(),
    }
}

/// How many workers TLC runs the check on
fn tlc_workers(m: &Machine<'_>) -> NonZeroU32 {
    NonZeroU32::new(m.prog.tlc_workers).unwrap_or(NonZeroU32::MIN)
}

/// How the interpreter's search ended, as TLC's finalizer rule reads it
fn verdict_end(verdict: &Verdict) -> CheckEnd {
    match verdict {
        Verdict::Passed
        | Verdict::Violated { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. } => CheckEnd::Answered,
        Verdict::LivenessViolated { .. } => CheckEnd::LivenessViolated,
        Verdict::InitError {
            at: crate::check::InitStep::Incomplete,
            ..
        } => CheckEnd::InitIncomplete,
        Verdict::NextError {
            cause,
            then_deadlocked,
            ..
        } => CheckEnd::Raised {
            before_deadlock: cause.raised_before_deadlock(),
            then_deadlocked: *then_deadlocked,
        },
        Verdict::InvariantError { .. }
        | Verdict::NoNextAction
        | Verdict::LivenessError { .. }
        | Verdict::InitError { .. }
        | Verdict::Assumption { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::InitTemporalError { .. }
        | Verdict::ActionPropertyError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::SpecError { .. } => CheckEnd::Raised {
            before_deadlock: false,
            then_deadlocked: false,
        },
        // the failure a continued search stopped at ran its own finalizers
        Verdict::Continued(failures) => match failures.iter().find(|f| f.stop_totals.is_some()) {
            None => CheckEnd::Answered,
            Some(f) if matches!(f.kind, ContinueKind::InitIncomplete { .. }) => {
                CheckEnd::InitIncomplete
            }
            Some(_) => CheckEnd::Unanswered,
        },
    }
}

/// The error that keeps TLC's simulator from printing the row of the state at `k`: it writes the
/// row's text, then fingerprints the state, which no search did before
fn simulated_row_error(
    m: &Machine<'_>,
    state: &List<Value>,
    k: usize,
    shown: Option<&(DisplayRow, Option<WitnessValue>)>,
) -> R<Option<Fault>> {
    let value = shown.and_then(|(_, value)| value.as_ref());
    let threw = shown.is_some_and(|(row, _)| row.throws());
    let text = match (shown, value) {
        (Some((row, _)), Some(WitnessValue::Row(AliasRow::Shown(_)))) => {
            alias_text_error(m, value, row)?
        }
        _ if threw => None,
        _ => text_error(m, state.iter())?,
    };
    if text.is_some() || threw {
        return Ok(text);
    }
    match Finalizers::unkept(m, (state, k), value, true) {
        Some((state, level)) => state_error(m, m.prog, &Permutations::default(), &state, level),
        None => Ok(None),
    }
}

/// Simulation prints its retained path directly, with no recovery walk or BFS counters
pub(crate) fn finish_walk(
    m: &Machine<'_>,
    walk: &mut crate::simulate::WalkResult,
) -> Result<Finalized, Stop> {
    let f = Finalizers::configured(m.prog);
    let states = walk.walked.states();
    let counts = SearchCounts {
        generated: walk.stats.states_generated,
        initial: walk.stats.initial.map_or(0, |i| i.0),
        distinct: 0,
        diameter: 0,
        queue: 0,
        duration: m.began.elapsed().as_secs(),
    };
    f.begin(m);
    // the simulator checks its initial states as the breadth-first search does, and reads the
    // POSTCONDITIONs there before any behavior starts
    if let (Walked::Initial(state), Verdict::Violated { .. }) = (&walk.walked, &walk.verdict) {
        let failure = InitialFailure::new(f.has_alias(), f.has_checks());
        return f.initial(m, failure, state, counts).map_err(stop);
    }
    let started = walk.stats.initial.is_some();
    let failed = !matches!(walk.verdict, Verdict::Passed);
    let mut rows = None;
    // the ALIAS's value on each state shown, which a lasso's counterexample holds
    let mut values = Values::default();
    let mut threw = false;
    let mut unshown = None;
    if failed {
        f.emit(m, OutputEvent::Header);
        let finite = matches!(walk.walked, Walked::Finite { .. });
        if started
            && !states.is_empty()
            && !matches!(walk.verdict, Verdict::LivenessViolated { .. })
        {
            f.emit(m, OutputEvent::Behavior);
        }
        if f.alias.is_some() && started && !states.is_empty() {
            rows = Some(Rows::default());
        }
        for k in 0..states.len() {
            let row = match (&rows, threw) {
                (None, _) => None,
                (Some(_), false) => {
                    Some(f.simulated(k, states, |r| f.row(m, r, states, counts, WholeLast::Yes)))
                }
                (Some(_), true) => {
                    Some(f.simulated(k, states, |r| Ok((f.row_past(m, r, states, counts)?, None))))
                }
            };
            let row = row.transpose().map_err(stop)?;
            if finite
                && !threw
                && let Some(fault) =
                    simulated_row_error(m, &states[k], k, row.as_ref()).map_err(stop)?
            {
                unshown = Some((k, Unshown::of(&fault).map_err(stop)?));
                f.emit(m, OutputEvent::Interrupted);
                break;
            }
            if let (Some(rows), Some((row, value))) = (&mut rows, row) {
                if let Some(value) = value {
                    values.push(value);
                }
                if row.throws() && !std::mem::replace(&mut threw, true) {
                    f.emit(m, OutputEvent::Threw);
                }
                rows.push(row);
            }
            f.emit(m, OutputEvent::Row);
        }
    }
    let alias = (rows.zip(f.alias.as_ref())).map(|(rows, cfg)| AliasedTrace {
        name: cfg.name.clone(),
        rows: rows.0,
    });
    // the error leaves the simulator, which reads no POSTCONDITION after it
    if let Some((shown, met)) = unshown {
        if let Some(trace) = &mut walk.trace {
            trace.end_before(shown, met).map_err(stop)?;
        }
        return Ok(Finalized {
            alias,
            transcript: f.transcript(m),
            ..Finalized::nothing(f.not_run())
        });
    }
    let end = verdict_end(&walk.verdict);
    // the exception ends the simulation, which then records no counterexample
    if threw {
        return Ok(Finalized {
            alias,
            transcript: f.transcript(m),
            ..Finalized::nothing(f.not_run())
        });
    }
    let (counterexample, dumped) = match started {
        true => f.simulated_counterexample(m, &walk.walked, &values, end, counts),
        false => Ok((Counterexample::Empty, DumpedTrace::Empty)),
    }
    .map_err(stop)?;
    let (postconditions, trace_dumps) =
        if f.has_checks() && started && fin::finalizers_follow(CheckMode::Simulate, end) {
            let post =
                fin::Postconditions::after_simulation(tlc_workers(m), StopCounts::AtStop(counts));
            f.postconditions(m, post, counterexample, dumped)
                .map_err(stop)?
        } else {
            (f.not_run(), Vec::new())
        };
    Ok(Finalized {
        alias,
        postconditions,
        trace_dumps,
        transcript: f.transcript(m),
        witness: WitnessOutcome::NotScheduled,
    })
}

impl Finalizers {
    /// `show` on state `k` of the simulated behavior through `states`
    fn simulated<T>(
        &self,
        k: usize,
        states: &[List<Value>],
        show: impl FnOnce(ShowRequest<'_>) -> R<T>,
    ) -> R<T> {
        let request = ShowRequest::simulation(k, states.len())
            .ok_or_else(|| Fault::Internal("a simulated row past its behavior".into()))?;
        show(request)
    }

    /// Whether the cfg's ALIAS reads the state after the one shown
    fn alias_reads_next(&self, m: &Machine<'_>) -> bool {
        let ops = &m.prog.hir.ops;
        let op = self.alias.as_ref().and_then(CfgOp::op);
        op.is_some_and(|op| {
            expr_level(
                ops.defs(),
                &ops[op].body,
                &None,
                LevelSemantics::TlcBound,
                Outer::Formal,
            ) >= Level::Action
        })
    }

    /// The counterexample TLC's simulator reads its POSTCONDITIONs with. It builds a finite
    /// behavior's whether any reads it or not, evaluating the ALIAS on each state again once
    /// the behavior is printed. Its liveness checker keeps a lasso's `shown` values.
    /// `-dumpTrace` writes the same behavior
    fn simulated_counterexample(
        &self,
        m: &Machine<'_>,
        walked: &Walked,
        shown: &Values,
        end: CheckEnd,
        counts: SearchCounts,
    ) -> R<(Counterexample, DumpedTrace)> {
        let reported = end.counterexample_on_console(CheckMode::Simulate);
        let evaluated = |states: &[List<Value>]| {
            if self.alias.is_none() {
                return records(m, states).map(Some);
            }
            let mut values = Values::default();
            for k in 0..states.len() {
                values.push(self.simulated(k, states, |r| self.alias_row(m, r, states, counts))?);
            }
            values.values(m, states)
        };
        let unreadable = DumpedTrace::Unknown("a trace whose ALIAS raised on a state");
        let same = |b: Behavior| (Counterexample::States(b.clone()), DumpedTrace::Behavior(b));
        Ok(match walked {
            Walked::Nothing | Walked::Initial(_) => (Counterexample::Empty, DumpedTrace::Empty),
            Walked::Finite {
                states, actions, ..
            } => {
                let steps = TraceSteps {
                    actions,
                    reported,
                    close: None,
                };
                match evaluated(states)? {
                    Some(states) => same(steps.behavior(states)?),
                    None => (Counterexample::Unreadable, unreadable),
                }
            }
            Walked::Lasso(lasso) => {
                let closing = lasso.simulated_closing();
                let steps = TraceSteps {
                    actions: &lasso.actions,
                    reported,
                    close: Some(&closing),
                };
                let states = match self.alias {
                    Some(_) => shown.values(m, &lasso.states)?,
                    None => Some(records(m, &lasso.states)?),
                };
                // TLC has no such lasso, so only the files hold the rows printed
                if self.alias_reads_next(m) {
                    let dumped = match states {
                        Some(states) if self.dumps => {
                            DumpedTrace::Behavior(steps.behavior(states)?)
                        }
                        Some(_) => DumpedTrace::Empty,
                        None => unreadable,
                    };
                    return Ok((Counterexample::PrimedAlias, dumped));
                }
                match states {
                    Some(states) => same(steps.behavior(states)?),
                    None => (Counterexample::Unreadable, unreadable),
                }
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{CheckKind, PostconditionHeld, PostconditionOutcome};

    #[test]
    fn a_refused_postcondition_names_its_reason() {
        let why = r#"TLCGet("stats") in a POSTCONDITION: unknown"#;
        let outcome = |kind, held| PostconditionOutcome {
            kind,
            name: "P".into(),
            at: "x".into(),
            held,
        };
        let refused = || PostconditionHeld::Refused(why.into());
        for (kind, section) in [
            (CheckKind::Postcondition, "POSTCONDITION"),
            (CheckKind::Possible, "_POSSIBLE"),
        ] {
            assert_eq!(
                outcome(kind, refused()).refusal(),
                Some(format!("{section} P: {why}"))
            );
            assert_eq!(outcome(kind, PostconditionHeld::False).refusal(), None);
        }
    }
}
