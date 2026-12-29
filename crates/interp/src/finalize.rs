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
use std::rc::Rc;

use warpspec_abi::finalization::{
    self as fin, AliasNext, AliasRow, Check, CheckEnd, CheckKind, CounterexampleKind, Display,
    DisplayEnd, DisplayNext, Disposition, FinalizerField, Held, InitialFailure, Lasso, LassoClose,
    LassoNext, Lookup, NoValues, OutputEvent, PendingRecovery, PostNext, ResolutionFailure,
    RowSink, SearchCounts, ShowRequest, StopCounts, Totals, TraceSource, WitnessAliases,
    WitnessEnd, reporting_diameter,
};
use warpspec_abi::trace_recovery::RecoveryFailureKind;
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, JavaNative, Literal, OpId, VarId};
use warpspec_sema::plan::CfgOp;
use warpspec_tlc_value::order::fields_in_tlc_order;
use warpspec_value::TlcException;

use warpspec_abi::check_order::{CheckMode, ContinueExitPolicy};

use crate::action::Label;
use crate::check::{CheckError, Ending, InitStep, PrintAt, PrintPhase, Stats, Stop, Verdict, stop};
use crate::diag::{ContinueFailure, ContinueKind, TraceDump, TraceFormat};
use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine, St};
use crate::execution::{Behavior, Context, Counterexample, Final, Frame, TraceBinding};
use crate::fingerprint::{view_uses, view_value};
use crate::list::List;
use crate::load::view::ViewLabels;
use crate::load::{Program, ProgramCheck};
use crate::par::{expr_reaches_pred, ops_reaching_pred};
use crate::render::{ShownState, show_record, show_state};
use crate::simulate::Walked;
use crate::uses::Uses;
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
    /// Why the interpreter could not evaluate one as TLC does, which leaves the check with no
    /// answer
    pub fn refusal(&self) -> Option<&str> {
        match self {
            Postconditions::Ran { outcomes } => outcomes.iter().find_map(|o| match &o.held {
                PostconditionHeld::Refused(why) => Some(why.as_str()),
                PostconditionHeld::True
                | PostconditionHeld::False
                | PostconditionHeld::Failed { .. } => None,
            }),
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
    /// A failure before a display walk, with the partial behavior for an incomplete successor
    pub(crate) fn failure(postconditions: Postconditions, partial_rows: Option<usize>) -> Self {
        let mut events = vec![OutputEvent::Header];
        if let Some(rows) = partial_rows {
            events.push(OutputEvent::Behavior);
            events.extend(std::iter::repeat_n(OutputEvent::Row, rows));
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
    /// failure stopped the search. TLC's stream lists what those checks printed with the trace
    pub(crate) fn continued(self, before: PrintAt) -> (crate::ContinueDisplay, Option<Self>) {
        let Finalized {
            alias,
            witness: _,
            postconditions,
            transcript: Transcript { mut events, .. },
            trace_dumps,
        } = self;
        let checking = |e: &OutputEvent<_>| matches!(e, OutputEvent::Checking);
        let checks = events.split_off(events.iter().position(checking).unwrap_or(events.len()));
        let printed = |e: &&OutputEvent<_>| matches!(e, OutputEvent::Print(_));
        events.extend(checks.iter().filter(printed).cloned());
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

/// A collection can also expose its order through ordinary trace rendering.
#[derive(Clone, Copy, PartialEq, Eq)]
enum OrderUse {
    Independent,
    Observe,
    Collection,
}

impl OrderUse {
    fn of(e: &Expr) -> Self {
        use ExprKind::*;
        match &e.kind {
            Builtin(b, _) => Self::builtin(*b),
            SetEnum(_) | SetFilter(..) | SetMap(..) | FuncCons(..) | FuncSet(..) | RecordSet(_)
            | Product(_) | Except(..) => Self::Collection,
            Quant(..) | Choose(..) | In(..) | NotIn(..) | Eq(..) | Neq(..) | App(..)
            | Enabled(_) => Self::Observe,
            Lit(_) | Const(_) | EvalError(_) | Unsupported(_) | Local(_) | Label(_) | Var(_)
            | Primed(_) | Prime(_) | Fresh(_) | Call(..) | CallLocal(..) | Lambda(_) | OpRef(_)
            | And(_) | Or(_) | Not(_) | Implies(..) | Equiv(..) | If(..) | Case(..) | Let(..)
            | Record(_) | Field(..) | Tuple(_) | Unchanged(_) | SquareAct(..) | AngleAct(..)
            | Compose(..) | Temporal(..) => Self::Independent,
        }
    }

    fn builtin(b: BuiltinId) -> Self {
        use BuiltinId::*;
        match b {
            Java(j) => Self::native(j),
            Union | Intersect | SetMinus | Subset | BigUnion | Domain | Seq | ColonGt | AtAt
            | Permutations => Self::Collection,
            BagMethod(_) | Subseteq | SelectSeq | IsFiniteSet | Cardinality | Print | PrintT
            | Assert | SortSeq | RandomElement | ToString | TlcEval | FoldSet | FoldFunction
            | FoldSeq | FoldFunctionOnSet | FoldLeft | FoldRight | FoldLeftDomain
            | FoldRightDomain | Quantify | SelectInSeq | SelectInSubSeq | SelectLastInSeq
            | SelectLastInSubSeq | RemoveFirstMatch | FoldBag | DotDiGraph => Self::Observe,
            Plus | Minus | Times | Div | Mod | Pow | Lt | Gt | Le | Ge | Range | Neg | Nat
            | IntSet | Real | Boolean | Strings | Len | Concat | Append | Head | Tail | SubSeq
            | JavaTime | TlcGet | TlcSet | Any => Self::Independent,
        }
    }

    fn native(j: JavaNative) -> Self {
        use JavaNative::*;
        match j {
            IoEnv
            | IoExec
            | IoEnvExec
            | IoExecTemplate
            | IoEnvExecTemplate
            | Deserialize
            | IoDeserialize
            | CsvRead
            | JsonDeserialize
            | NdJsonDeserialize
            | FromCbor
            | CborDeserialize
            | NodeOfRingNetwork
            | NodesOfDirectedMultiGraph
            | PointOnLine
            | TlcGetOrDefault
            | SetToSeqs
            | DyadicReduce
            | ConnectedComponents
            | BagCup
            | AntiFunction
            | AllSubSeqs
            | Suffixes
            | TlcCache
            | Trace
            | CounterExample
            | ToTrace
            | Counts
            | RandomSubset
            | RandomSetOfSubsets
            | RandomSubsetSet
            | KSubset => Self::Collection,
            Serialize | CsvWrite | CsvWriteRecord | ToJson | ToJsonArray | ToJsonObject
            | JsonSerialize | NdJsonSerialize | ToCbor | CborSerialize | SvgElemToString
            | ChiSquare | TlcModelValue | IsABag | BagIn | CopiesIn | BagCardinality
            | IsInjective | Contains | IsPrefix | AssertError | TlcDefer | TlcFp
            | PickSuccessor | IoSerialize | AreConnectedIn | SetToSeq | CausalOrder
            | LongestCommonPrefix | RemoveFirst | ReplaceFirstSubSeq | ReplaceAllSubSeqs => {
                Self::Observe
            }
            IoEnvField | IoEnvHas | Atoi | CsvRecords | And | Or | Xor | BitNot | BitShiftR => {
                Self::Independent
            }
        }
    }
}

/// A collection can refer to a binding outside its subtree. A complete finalizer
/// also visits the binding's definition and arguments.
#[derive(Clone, Copy, PartialEq, Eq)]
enum StringSource {
    Children,
    Binding,
    Runtime,
}

impl StringSource {
    fn of(prog: &Program, e: &Expr) -> Self {
        use ExprKind::*;
        match &e.kind {
            Local(_) | CallLocal(..) => Self::Binding,
            Var(_) | Primed(_) | Fresh(_) | Unsupported(_) => Self::Runtime,
            Builtin(BuiltinId::Java(JavaNative::Trace | JavaNative::CounterExample), _) => {
                Self::Runtime
            }
            Builtin(BuiltinId::TlcGet, args) if !matches!(args.as_slice(), [key] if matches!(prog.literal_value(key), Some(Value::Str(_)))) => {
                Self::Runtime
            }
            Builtin(..) if makes_string(prog, e) => Self::Runtime,
            Lit(_) | Const(_) | EvalError(_) | Label(_) | Prime(_) | Call(..) | Lambda(_)
            | OpRef(_) | Builtin(..) | And(_) | Or(_) | Not(_) | Implies(..) | Equiv(..)
            | Eq(..) | Neq(..) | In(..) | NotIn(..) | If(..) | Case(..) | Let(..) | Quant(..)
            | Choose(..) | SetEnum(_) | SetFilter(..) | SetMap(..) | FuncCons(..) | FuncSet(..)
            | Record(_) | RecordSet(_) | Except(..) | App(..) | Field(..) | Tuple(_)
            | Product(_) | Unchanged(_) | SquareAct(..) | AngleAct(..) | Compose(..)
            | Enabled(_) | Temporal(..) => Self::Children,
        }
    }
}

fn makes_string(prog: &Program, e: &Expr) -> bool {
    // CSV writers format their arguments but return TRUE. CSVRecords only counts lines.
    if matches!(
        e.kind,
        ExprKind::Builtin(
            BuiltinId::Java(
                JavaNative::CsvWrite | JavaNative::CsvWriteRecord | JavaNative::CsvRecords
            ),
            _
        )
    ) {
        return false;
    }
    matches!(&e.kind, ExprKind::Builtin(b, _)
        if b.may_make_string(|s| prog.interner.get(s).is_some()))
}

fn contains_string(value: &Value) -> bool {
    match value {
        Value::Int(_) | Value::Bool(_) | Value::Model(_) => false,
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().any(contains_string),
        Value::Fun(xs, _) => xs
            .iter()
            .any(|(k, v)| contains_string(k) || contains_string(v)),
        Value::Str(_) | Value::Rec(..) | Value::Lazy(_) | Value::LazyFun(_) => true,
    }
}

/// Tail, SubSeq and concatenation make strings only if a string can reach them.
/// A scalar used only in literal comparisons and UNCHANGED cannot supply an operand.
#[derive(Default)]
struct StringInputs {
    visited: std::collections::HashSet<OpId>,
    assigned: std::collections::HashSet<VarId>,
    read: std::collections::HashSet<VarId>,
    source: bool,
}

impl StringInputs {
    fn visit(&mut self, prog: &Program, e: &Expr) {
        use ExprKind::*;
        if self.source {
            return;
        }
        if let Eq(lhs, rhs) | Neq(lhs, rhs) = &e.kind
            && let Var(v) | Primed(v) = lhs.kind
            && let Some(value) = prog.literal_value(rhs)
        {
            if contains_string(&value) {
                self.assigned.insert(v);
            }
            return;
        }
        if let Unchanged(x) = &e.kind
            && matches!(x.kind, Var(_))
        {
            return;
        }
        if let Var(v) | Primed(v) = e.kind {
            self.read.insert(v);
        }
        if let Call(op, _) | OpRef(op) = e.kind
            && self.visited.insert(op)
        {
            self.visit(prog, &prog.hir.ops[op].body);
        }
        self.source |= matches!(
            &e.kind,
            Lit(Literal::Str(_))
                | Record(_)
                | RecordSet(_)
                | Builtin(BuiltinId::Strings | BuiltinId::TlcGet | BuiltinId::Any, _)
        ) || matches!(e.kind, Const(c) if contains_string(prog.constant(c)));
        e.each_child(&mut |child| self.visit(prog, child));
    }
}

/// Compiled claims do not carry TLC's order of first use for strings made during search.
#[derive(Clone)]
pub(crate) enum SearchStrings {
    Available,
    Missing { observers: Rc<[OpId]>, trace: bool },
}

impl SearchStrings {
    pub(crate) fn compiled(m: &Machine<'_>) -> Self {
        let prog = m.prog;
        let ops = prog.hir.ops.defs();
        let search = || {
            m.checked_exprs()
                .chain(prog.prop_parts.iter().map(|p| p.expr()))
        };
        let reaches = |pred: &dyn Fn(&Expr) -> bool| {
            let test = |e: &Expr| pred(e);
            let hit = ops_reaching_pred(ops, &test);
            search().any(|e| expr_reaches_pred(e, &hit, &test))
        };
        if !reaches(&|e| makes_string(prog, e)) {
            return Self::Available;
        }
        if !reaches(&|e| {
            makes_string(prog, e)
                && !matches!(
                    e.kind,
                    ExprKind::Builtin(BuiltinId::Concat | BuiltinId::Tail | BuiltinId::SubSeq, _)
                )
        }) {
            let mut inputs = StringInputs::default();
            for e in search() {
                inputs.visit(prog, e);
            }
            if !inputs.source && inputs.assigned.is_disjoint(&inputs.read) {
                return Self::Available;
            }
        }
        let trace_input = |e: &Expr| StringSource::of(prog, e) != StringSource::Children;
        let trace_values = ops_reaching_pred(ops, &trace_input);
        let raw_trace = reaches(&|e| {
            OrderUse::of(e) == OrderUse::Collection
                && expr_reaches_pred(e, &trace_values, &trace_input)
        });
        let values =
            ops_reaching_pred(ops, &|e| StringSource::of(prog, e) == StringSource::Runtime);
        let orders = ops_reaching_pred(ops, &|e| OrderUse::of(e) != OrderUse::Independent);
        let affected: Vec<_> = Finalizers::user_ops(prog)
            .flatten()
            .filter(|id| orders[id.index()] && values[id.index()])
            .collect();
        let trace = raw_trace
            || prog
                .plan
                .alias
                .as_ref()
                .and_then(CfgOp::op)
                .is_some_and(|id| affected.contains(&id));
        if affected.is_empty() && !trace {
            Self::Available
        } else {
            Self::Missing {
                observers: affected.into(),
                trace,
            }
        }
    }

    pub(crate) fn admit_trace(&self, verdict: &Verdict) -> Result<(), Stop> {
        if matches!(self, Self::Missing { trace: true, .. }) && prints_state(verdict) {
            return Err(Stop::Unsupported(
                "the compiled trace lacks TLC's search string order".into(),
            ));
        }
        Ok(())
    }

    fn admit(&self, op: OpId) -> R<()> {
        if let Self::Missing { observers, .. } = self
            && observers.contains(&op)
        {
            return Err(Fault::unsupported(
                "the compiled search did not record TLC's string order",
            ));
        }
        Ok(())
    }
}

/// The cfg's ALIAS and POSTCONDITIONs by name, none looked up before TLC uses it, and the
/// `_POSSIBLE` checks startup resolved
pub(crate) struct Finalizers {
    strings: SearchStrings,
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
        Self::for_search(prog, SearchStrings::Available)
    }

    pub(crate) fn for_search(prog: &Program, strings: SearchStrings) -> Option<Self> {
        prog.finalizes.then(|| Self::configured(prog, strings))
    }

    fn configured(prog: &Program, strings: SearchStrings) -> Self {
        let commands = |named| {
            (prog.command_checks.iter()).any(move |c: &ProgramCheck| c.op().is_some() == named)
        };
        Finalizers {
            strings,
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
        Self::user_ops(prog)
            .chain(prog.possible_checks.iter().map(|p| Some(p.check)))
            .map(|op| Some(&prog.hir.ops[op?].body))
            .collect()
    }

    /// User expressions that can observe search strings. The generated _POSSIBLE
    /// check reads integer counts keyed by predicate names known at startup.
    fn user_ops(prog: &Program) -> impl Iterator<Item = Option<OpId>> {
        prog.plan
            .alias
            .iter()
            .chain(&prog.plan.postconditions)
            .map(CfgOp::op)
            .chain(
                prog.command_checks
                    .iter()
                    .filter_map(ProgramCheck::op)
                    .map(Some),
            )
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
        self.strings.admit(op)?;
        Ok(match alias_on(m, op, request, states, counts)? {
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

    fn shown_alias(m: &Machine<'_>, state: &List<Value>, value: &WitnessValue) -> R<DisplayRow> {
        match value {
            WitnessValue::Row(AliasRow::Shown(fields)) => {
                let fields = fields_in_tlc_order(fields).cloned().collect::<Vec<_>>();
                show_record(m.prog, &fields)
            }
            WitnessValue::NonRecord => Ok(DisplayRow {
                kind: DisplayKind::NonRecord,
                ..state_row(m, state)?
            }),
            WitnessValue::Row(AliasRow::EvalError(message)) => Ok(DisplayRow {
                kind: DisplayKind::EvalError,
                ..show_record(m.prog, &eval_error_fields(m, state, message)?)?
            }),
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
            let r = self.strings.admit(op).and_then(|()| {
                m.in_context(context, || m.call_written_global(op, args, &Ctx::CONSTANT))
            });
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

/// What a VIEW that failed with `f` on a state `-view` prints stops the check with. An internal
/// fault stays one, never an input this declines
fn view_fault(view: &str, f: Fault) -> Fault {
    if matches!(f, Fault::Internal(_)) || f.is_refusal() {
        return f;
    }
    // TLC stops its trace at this state with a general error
    Fault::unsupported(format!(
        "-view with the VIEW {view} failing on a state it prints: {}",
        f.message()
    ))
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
    let value = view_value(m, state).map_err(|f| view_fault(&trace.name, f))?;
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

/// The row of a state TLC prints raw
pub(crate) fn raw_row(m: &Machine<'_>, state: &List<Value>) -> R<DisplayRow> {
    let (text, vars, tla) = show_state(m.prog, state.iter().map(Some))?;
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
fn eval_error_fields(m: &Machine<'_>, state: &List<Value>, message: &str) -> R<Vec<(Atom, Value)>> {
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
    match r {
        Ok(v) => Ok(AliasValue::Value(v)),
        // TLC's own lookup raises where the interpreter has no state to give
        Err(_) if lookup_raised => Ok(AliasValue::LookupRaised),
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
    /// The one that takes the step, none for a stutter on an initial state, which no action
    /// reached
    Taken(Option<Label>),
    /// No action: TLC's simulator records a stutter as its `Action.UNKNOWN`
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
                action: ClosingAction::Taken(self.actions.last().cloned().flatten()),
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
    /// `last` is whether the printer shows the last of `states` whole under `-difftrace`
    fn row(
        &self,
        m: &Machine<'_>,
        request: ShowRequest<'_>,
        states: &[List<Value>],
        counts: SearchCounts,
        last: WholeLast,
    ) -> R<DisplayRow> {
        let k = request.state();
        if self.alias.is_some() {
            let value = self.alias_row(m, request, states, counts)?;
            return Self::shown_alias(m, &states[k], &value);
        }
        let whole = k == 0 || (last == WholeLast::Yes && k + 1 == states.len());
        match &m.prog.view_trace {
            Some(trace) if trace.diff && !whole => changed_row(m, &states[k - 1], &states[k]),
            _ => state_row(m, &states[k]),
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
                    CounterexampleKind::Aliased(n) => match ce.values().values(m, prefix(n)?)? {
                        Some(values) => states(steps.behavior(values)?),
                        None => (
                            Counterexample::Unreadable,
                            DumpedTrace::Unknown("a trace whose ALIAS raised on a state"),
                        ),
                    },
                    CounterexampleKind::Lasso { states, .. } => (
                        Counterexample::Lasso,
                        match self.dumps {
                            true => DumpedTrace::Behavior(raw(states)?),
                            false => DumpedTrace::Empty,
                        },
                    ),
                    CounterexampleKind::SafetyPrefix(n) => (
                        Counterexample::SafetyPrefix,
                        match (self.dumps, self.has_alias()) {
                            (false, _) => DumpedTrace::Empty,
                            (true, false) => DumpedTrace::Behavior(raw(n)?),
                            (true, true) => DumpedTrace::Unknown(
                                "a temporal property's finite violation under an ALIAS",
                            ),
                        },
                    ),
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
            Some(request) => self.row(m, request, states, counts, WholeLast::Yes)?,
            None => raw_row(m, state)?,
        };
        let (row, witness) = show.shown(row);
        // TLC shows the state inside its error, after the ALIAS printed
        self.emit(m, OutputEvent::Header);
        self.emit(m, OutputEvent::Row);
        let trace = (states, TraceSteps::INITIAL);
        self.after_witness(m, Some(Rows(vec![row])), witness, trace, counts)
    }

    /// The header and rows TLC's liveness printer prints once it has evaluated every row
    fn print_rows(&self, m: &Machine<'_>, rows: usize, safety: bool) {
        self.emit(m, OutputEvent::Header);
        if safety {
            self.emit(m, OutputEvent::Behavior);
        }
        for _ in 0..rows {
            self.emit(m, OutputEvent::Row);
        }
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
                    let value = self.alias_row(m, pending.request(), states, counts)?;
                    aliases = pending.evaluated(value);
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
        f.begin(m);
        loop {
            display = match display.next() {
                LassoNext::Recover(r) => {
                    recovery.recover(r.from(), r.through(), &mut walk)?;
                    r.recovered()
                }
                LassoNext::Show(pending) => {
                    let row = f.row(m, pending.request(), walk.states(), counts, WholeLast::No)?;
                    pending.shown(row)
                }
                // TLC names the property before it prints its error and the rows
                LassoNext::Name(n) => {
                    recovery.name(n.safety_prefix())?;
                    f.print_rows(m, states.len(), n.safety_prefix());
                    n.named()
                }
                // and recovers the closing step once it printed them, before "Back to state"
                LassoNext::Close(c) => {
                    recovery.close(c.to())?;
                    c.closed()
                }
                LassoNext::Done(rows, witness) => {
                    let trace = (walk.states(), steps);
                    return f.after_witness(m, Some(rows), witness, trace, counts);
                }
            };
        }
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
    at: Option<PrinterAt<'p>>,
    /// Whether message 2121 ("The behavior up to this point is:") has been recorded
    behavior_emitted: Cell<bool>,
    /// The prints and register writes its rows made, which are not the walk's effects
    made: Cell<(usize, u64)>,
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
    ) -> R<Self> {
        finalizers.begin(m);
        // a worker prints its error before it recovers the trace
        finalizers.emit(m, OutputEvent::Header);
        let mut printer = Printer {
            finalizers,
            states,
            counts,
            at: None,
            behavior_emitted: Cell::new(false),
            made: Cell::new((0, 0)),
        };
        printer.at = Some(printer.advance(m, display)?);
        Ok(printer)
    }

    /// Shows every row due until the next recovery, or the end
    fn advance(&self, m: &Machine<'_>, mut display: Display<'p, Rows>) -> R<PrinterAt<'p>> {
        loop {
            match display.next() {
                DisplayNext::Recover(pending) => return Ok(PrinterAt::Waiting(pending)),
                DisplayNext::Show(pending) => {
                    if !self.behavior_emitted.replace(true) {
                        self.finalizers.emit(m, OutputEvent::Behavior);
                    }
                    let before = (m.output.prints.len(), m.registers.writes.get());
                    let row = self.finalizers.row(
                        m,
                        pending.request(),
                        self.states,
                        self.counts,
                        WholeLast::Yes,
                    )?;
                    let (prints, writes) = self.made.get();
                    self.made.set((
                        prints + m.output.prints.len() - before.0,
                        writes + (m.registers.writes.get() - before.1),
                    ));
                    display = pending.shown(row);
                    self.finalizers.emit(m, OutputEvent::Row);
                }
                DisplayNext::Raw(pending) => {
                    if !self.behavior_emitted.replace(true) {
                        self.finalizers.emit(m, OutputEvent::Behavior);
                    }
                    let row = state_row(m, &self.states[0])?;
                    display = pending.shown(row);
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

    /// The printer once the walk ended. `walked` says whether the walk ran Next again; where
    /// TLC's own recovery evaluates nothing, its recoveries each give the search's state
    pub(crate) fn end(mut self, m: &Machine<'_>, walked: bool) -> R<DisplayEnd<'p, Rows>> {
        loop {
            match self.at.take().expect("the printer is between operations") {
                PrinterAt::Ended(end) => return Ok(end),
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
    finish_with_strings(m, verdict, stats, ending, SearchStrings::Available)
}

pub(crate) fn finish_with_strings(
    m: &Machine<'_>,
    verdict: &Verdict,
    stats: &Stats,
    ending: Ending,
    strings: SearchStrings,
) -> Result<Finalized, Stop> {
    let finalized = finish(m, verdict, stats, ending, strings)?;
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
        admit_continued(m.prog, failures, &finalized.postconditions)?;
    }
    Ok(finalized)
}

/// Whether the search continues past its failures and reports them as TLC's stream does
fn continues_as_tlc(prog: &Program) -> bool {
    prog.continue_search == Some(ContinueExitPolicy::TlcLastRaise)
}

/// Refuses what the reports of a continued search cannot show as TLC does
fn admit_continued(
    prog: &Program,
    failures: &[ContinueFailure],
    post: &Postconditions,
) -> Result<(), Stop> {
    let streamed = continues_as_tlc(prog);
    for f in failures {
        // these traces have no display schedule to run the ALIAS in
        if prog.plan.alias.is_some() && !f.diagnostics.is_empty() {
            return Err(Stop::Unsupported(
                "the ALIAS of a violation TLC prints again once an invariant raised".into(),
            ));
        }
        let Some(alias) = f.display.as_ref().and_then(|d| d.first.alias()) else {
            continue;
        };
        if f.trace.as_ref().is_some_and(|t| !t.shows(alias)) {
            return Err(Stop::Fault(
                "a continued failure's trace and its ALIAS rows disagree".into(),
            ));
        }
        if streamed && !alias.rows.iter().all(|r| r.shown.listed()) {
            return Err(Stop::Unsupported(format!(
                "the ALIAS {}, whose _format prints a trace -continue goes on from",
                alias.name
            )));
        }
    }
    if let Postconditions::Unresolved {
        name, disposition, ..
    } = post
        && *disposition != Disposition::Swallow
    {
        return Err(Stop::Unsupported(format!(
            "the POSTCONDITION {name}, which TLC cannot evaluate, after a search that continues past its failures"
        )));
    }
    let held = |o: &PostconditionOutcome| o.held == PostconditionHeld::True;
    if streamed
        && let Postconditions::Ran { outcomes } = post
        && let Some(o) = outcomes.iter().find(|o| !held(o))
    {
        return Err(Stop::Unsupported(match &o.held {
            PostconditionHeld::Refused(why) => why.clone(),
            PostconditionHeld::True
            | PostconditionHeld::False
            | PostconditionHeld::Failed { .. } => format!(
                "the postcondition {}, which does not hold after the violations -continue went on from",
                o.name
            ),
        }));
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
            InitStep::Incomplete | InitStep::Unprintable | InitStep::State(_) => true,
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
    strings: SearchStrings,
) -> Result<Finalized, Stop> {
    let finalizers = Finalizers::for_search(m.prog, strings).ok_or_else(|| {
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
                Finalized::failure(post, None)
            })
        }
        // a failure that printed no trace leaves a trace dump nothing to write
        Ending::NoTrace { .. }
            if !finalizers.has_cfg_checks() && !matches!(verdict, Verdict::Passed) =>
        {
            Ok(Finalized::failure(finalizers.not_run(), None))
        }
        Ending::NoTrace { .. } if verdict_end(verdict) == CheckEnd::InitIncomplete => {
            Ok(Finalized::failure(Postconditions::OverIncompleteInit, None))
        }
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
        duration: stats.seconds.max(0.0) as u64,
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

/// Simulation prints its retained path directly, with no recovery walk or BFS counters
pub(crate) fn finish_walk(
    m: &Machine<'_>,
    walk: &crate::simulate::WalkResult,
    strings: SearchStrings,
) -> Result<Finalized, Stop> {
    let f = Finalizers::configured(m.prog, strings);
    let states = walk.walked.states();
    let counts = SearchCounts {
        generated: walk.stats.states_generated,
        initial: walk.stats.initial.map_or(0, |i| i.0),
        distinct: 0,
        diameter: 0,
        queue: 0,
        duration: walk.stats.seconds as u64,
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
    if failed {
        f.emit(m, OutputEvent::Header);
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
            if let Some(rows) = &mut rows {
                let row = f.simulated(k, states, |r| f.row(m, r, states, counts, WholeLast::Yes));
                rows.push(row.map_err(stop)?);
            }
            f.emit(m, OutputEvent::Row);
        }
    }
    let alias = (rows.zip(f.alias.as_ref())).map(|(rows, cfg)| AliasedTrace {
        name: cfg.name.clone(),
        rows: rows.0,
    });
    let end = verdict_end(&walk.verdict);
    let counterexample = match started {
        true => f.simulated_counterexample(m, &walk.walked, end, counts),
        false => Ok(Counterexample::Empty),
    }
    .map_err(stop)?;
    let (postconditions, trace_dumps) =
        if f.has_checks() && started && fin::finalizers_follow(CheckMode::Simulate, end) {
            let post =
                fin::Postconditions::after_simulation(tlc_workers(m), StopCounts::AtStop(counts));
            // a walk refuses `-dumpTrace` before it starts, so this trace is never written
            let dumped = DumpedTrace::Unknown("a simulated behavior");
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

    /// The counterexample TLC's simulator reads its POSTCONDITIONs with. It builds a finite
    /// behavior's whether any reads it or not, evaluating the ALIAS on each state again once
    /// the behavior is printed
    fn simulated_counterexample(
        &self,
        m: &Machine<'_>,
        walked: &Walked,
        end: CheckEnd,
        counts: SearchCounts,
    ) -> R<Counterexample> {
        let reported = end.counterexample_on_console(CheckMode::Simulate);
        Ok(match walked {
            Walked::Nothing | Walked::Initial(_) => Counterexample::Empty,
            Walked::Finite { states, actions } => {
                let steps = TraceSteps {
                    actions,
                    reported,
                    close: None,
                };
                let shown = if self.alias.is_some() {
                    let mut values = Values::default();
                    for k in 0..states.len() {
                        let row =
                            self.simulated(k, states, |r| self.alias_row(m, r, states, counts))?;
                        values.push(row);
                    }
                    values.values(m, states)?
                } else {
                    Some(records(m, states)?)
                };
                match shown {
                    Some(shown) => Counterexample::States(steps.behavior(shown)?),
                    None => Counterexample::Unreadable,
                }
            }
            // the simulator's liveness checker fails on a state its ALIAS replaced
            Walked::Lasso(_) if self.alias.is_some() => Counterexample::Lasso,
            Walked::Lasso(lasso) => {
                let closing = lasso.simulated_closing();
                let steps = TraceSteps {
                    actions: &lasso.actions,
                    reported,
                    close: Some(&closing),
                };
                Counterexample::States(steps.behavior(records(m, &lasso.states)?)?)
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::view_fault;
    use crate::error::Fault;

    /// A VIEW's TLC error is declined, while an internal fault and a refusal keep their class
    #[test]
    fn a_view_that_fails_on_a_printed_state_keeps_internal_faults() {
        assert_eq!(
            view_fault("V", Fault::Internal("broken".into())),
            Fault::Internal("broken".into())
        );
        assert_eq!(
            view_fault("V", Fault::unsupported("a lazy value")),
            Fault::unsupported("a lazy value")
        );
        assert_eq!(
            view_fault("V", Fault::Eval("no value".into())),
            Fault::unsupported("-view with the VIEW V failing on a state it prints: no value")
        );
    }
}
