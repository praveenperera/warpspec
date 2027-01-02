//! How a check ended, and the errors TLC raises on the way

use serde_json::Value as Json;
use warpspec_abi::RaisedKind;
use warpspec_abi::check_order::{InitBatch, KeepCallStack};
use warpspec_abi::wire::claim;
use warpspec_sema::hir::Expr;
use warpspec_tableau::frontend::TableauError;
use warpspec_value::TlcException;

use crate::error::{Fault, R, TlcError};
use crate::load::Program;
use crate::{EvaluationDiagnostic, ShownState, SpecLoc};

/// A failure and its original TLC exception, when evaluation raised one
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckError {
    /// Evaluation raised this exception
    Raised(TlcError),
    /// No member of the domain satisfied the CHOOSE predicate
    NoChoice(String),
    /// A predicate returned a value other than TRUE or FALSE
    NonBoolean(String),
    /// A state was missing one or more assignments
    Incomplete(String),
    /// TLC could not print a value it tried to fingerprint
    Unprintable(String),
}

impl CheckError {
    /// Whether `replay` is this error raised again by the call-stack tool. Values hold sources
    /// there and a failing filter stays lazy, so the same evaluation error may pass a handler it
    /// did not meet before and change its class, but never its message
    pub(super) fn replayed_as(&self, replay: &Self) -> bool {
        self == replay
            || matches!((self, replay), (Self::Raised(a), Self::Raised(b)) if a.message() == b.message())
    }

    /// The exception TLC catches on replay, absent for an incomplete assignment
    pub fn exception(&self) -> Option<TlcException> {
        match self {
            Self::Raised(error) => error.class().tlc_exception(),
            Self::NonBoolean(_) | Self::NoChoice(_) => Some(TlcException::Runtime),
            Self::Incomplete(_) => None,
            Self::Unprintable(_) => Some(TlcException::Fingerprint),
        }
    }

    pub(crate) fn non_boolean(at: &str) -> Self {
        Self::NonBoolean(format!(
            "TLC expected a boolean value, but did not find one. {at}"
        ))
    }

    pub(super) fn predicate(prog: &Program, expr: &Expr, fallback: &str) -> Self {
        if let Some(at) = prog.check_locations.get(&expr.id()) {
            return Self::non_boolean(at);
        }
        match prog.locations.get(&expr.id()) {
            Some(at) => Self::non_boolean(&at.location()),
            None => Self::non_boolean(fallback),
        }
    }

    pub(crate) fn raised(f: Fault) -> R<Self> {
        f.into_deferred()
            .map(Self::Raised)
            .map_err(|r| r.into_fault())
    }

    pub(crate) fn generation(f: Fault, partial: bool, composed: bool) -> R<(Self, NextCause)> {
        let error = f.into_deferred().map_err(|r| r.into_fault())?;
        let cause = match error {
            TlcError::Eval(_)
            | TlcError::Method(_)
            | TlcError::Sourced(_)
            | TlcError::Undefined(_) => {
                if partial {
                    return Ok((Self::Incomplete(error.to_string()), NextCause::Incomplete));
                }
                NextCause::Eval
            }
            TlcError::Module(_) | TlcError::Arithmetic(..) | TlcError::EmptySequence(_)
                if composed =>
            {
                NextCause::Composed
            }
            TlcError::Module(_) | TlcError::Arithmetic(..) | TlcError::EmptySequence(_) => {
                NextCause::Module
            }
            TlcError::Overflow(_) => NextCause::Overflow,
            TlcError::Assert(_) => NextCause::Assert,
        };
        Ok((Self::Raised(error), cause))
    }

    pub(crate) fn constraint(f: Fault, by: Pruner) -> R<(Self, NextCause)> {
        let error = f.into_deferred().map_err(|r| r.into_fault())?;
        let cause = match error {
            TlcError::Eval(_)
            | TlcError::Method(_)
            | TlcError::Sourced(_)
            | TlcError::Undefined(_) => NextCause::ConstraintEval(by),
            TlcError::Module(_) | TlcError::Arithmetic(..) | TlcError::EmptySequence(_) => {
                NextCause::ConstraintModule(by)
            }
            TlcError::Overflow(_) => NextCause::ConstraintOverflow(by),
            TlcError::Assert(_) => NextCause::ConstraintAssert(by),
        };
        Ok((Self::Raised(error), cause))
    }
}

impl std::ops::Deref for CheckError {
    type Target = str;
    fn deref(&self) -> &str {
        match self {
            Self::Raised(error) => error.message(),
            Self::NoChoice(message)
            | Self::NonBoolean(message)
            | Self::Incomplete(message)
            | Self::Unprintable(message) => message,
        }
    }
}

impl std::fmt::Display for CheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self)
    }
}

/// How a search ended
#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    Passed,
    /// Init populated the queue but TLC has no action to expand it with
    NoNextAction,
    /// A state falsifies an invariant, or a PROPERTY's `[]P`. On an initial state TLC prints no
    /// closing totals, which the trace's own [`TraceFailure`] says
    /// ([`InvariantSite::InitialState`])
    ///
    /// [`TraceFailure`]: warpspec_abi::trace_recovery::TraceFailure
    /// [`InvariantSite::InitialState`]: warpspec_abi::trace_recovery::InvariantSite::InitialState
    Violated {
        invariant: String,
    },
    /// Evaluating an invariant raised an error TLC raises too, on an initial state or a
    /// later one, which TLC tells apart by its exit code
    InvariantError {
        invariant: String,
        message: CheckError,
        at: InvariantErrorAt,
    },
    Deadlock,
    /// A PROPERTY's state predicate fails on an initial state, where TLC prints no closing
    /// totals ([`PropertyKind::Initial`]), or its `[][A]_v` on a step
    PropertyViolated {
        kind: PropertyKind,
        property: String,
    },
    /// Computing a successor raised an error TLC raises too, in the named action
    NextError {
        action: Option<String>,
        message: CheckError,
        cause: NextCause,
        /// The breadth-first call-stack flag or the outcome of DFID's diagnostic pass
        keep_call_stack: KeepCallStack,
        /// The error came before Next generated any successor of the state, with deadlock
        /// checking, so TLC checked the state for a deadlock too, which without `-continue`
        /// prints nothing more but runs the POSTCONDITIONs over the trace to it
        then_deadlocked: bool,
    },
    /// Evaluating the named liveness atom raised an error TLC raises too, as its liveness
    /// step checked the temporal PROPERTYs and the fairness on a state it expanded: TLC
    /// stops there, exiting 14 for a false Assert and 255 for another
    LivenessError {
        atom: String,
        error: TlcError,
        stacked: bool,
    },
    /// Computing the initial states raised an error TLC raises too
    InitError {
        message: CheckError,
        /// What raised it, which decides whether the search's totals are TLC's
        at: InitStep,
    },
    /// An ASSUME is false or fails to evaluate, in TLC's words
    Assumption {
        message: String,
        error: Option<(String, CheckError)>,
    },
    /// Temporal PROPERTIES fail on the behavior the lasso shows
    LivenessViolated {
        properties: ViolatedProperties,
        lasso: Lasso,
    },
    /// Evaluating a PROPERTY's state predicate, the named atom, on an initial state raised an
    /// error TLC raises too, which stops it inside Init (exit 75) with TLC's totals there, as
    /// an invariant's error does; TLC prints no state with it
    InitPropertyError {
        atom: String,
        message: CheckError,
        totals: InitTotals,
    },
    /// Evaluating a temporal PROPERTY's state predicate, the named atom, on an initial state
    /// raised an error (`LiveCheck.addInitState`), and TLC's second pass over Init finished
    /// without raising another error, exiting 255 and optionally reporting a false check met
    /// on the second pass
    InitTemporalError {
        atom: String,
        error: TlcError,
        reported: Option<InitReported>,
        totals: InitTotals,
    },
    /// Evaluating a `[][A]_v` conjunct of a PROPERTY on a step raised an error, which TLC
    /// reports as that property's failure (exit 13 in simulation; in BFS, exits by `cause`
    /// unless the liveness step cleared `keep_call_stack`)
    ActionPropertyError {
        property: String,
        message: CheckError,
        cause: NextCause,
        /// The breadth-first call-stack flag or the outcome of DFID's diagnostic pass
        keep_call_stack: KeepCallStack,
    },
    /// TLC rejected the temporal formula before checking states (exit 255)
    TemporalError {
        property: String,
        failure: TableauError,
    },
    /// TLC stopped with a general/stack-overflow error processing the specification before
    /// computing initial states (exit 255)
    SpecError {
        message: String,
    },
    /// `--continue` explored every reachable state and recorded one or more failure kinds
    Continued(Vec<crate::diag::ContinueFailure>),
}

/// The temporal PROPERTIES one counterexample violates, each once in the cfg's order. TLC
/// evaluates them all on the lasso it found and names every one that is false there
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViolatedProperties {
    first: String,
    rest: Vec<String>,
}

impl ViolatedProperties {
    /// `names` without their repeats, or `found` alone, the property whose check found the
    /// counterexample, where there are none
    pub fn new(names: impl IntoIterator<Item = String>, found: &str) -> Self {
        let mut names = names.into_iter();
        let first = names.next().unwrap_or_else(|| found.to_string());
        let mut rest = Vec::new();
        for name in names {
            if name != first && !rest.contains(&name) {
                rest.push(name);
            }
        }
        Self { first, rest }
    }

    pub fn first(&self) -> &str {
        &self.first
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        std::iter::once(&self.first)
            .chain(&self.rest)
            .map(String::as_str)
    }

    /// TLC's message for them
    pub fn message(&self) -> String {
        let Some((last, middle)) = self.rest.split_last() else {
            return format!("Temporal property {} was violated.", self.first);
        };
        if middle.is_empty() {
            return format!(
                "Temporal properties {} and {last} were violated.",
                self.first
            );
        }
        let middle = middle.join(", ");
        format!(
            "Temporal properties {}, {middle}, and {last} were violated.",
            self.first
        )
    }
}

/// Exactly the one property of that name
impl PartialEq<str> for ViolatedProperties {
    fn eq(&self, name: &str) -> bool {
        self.rest.is_empty() && self.first == name
    }
}

impl PartialEq<&str> for ViolatedProperties {
    fn eq(&self, name: &&str) -> bool {
        *self == **name
    }
}

/// A liveness counterexample: a behavior that runs through `stem` states into a cycle of
/// `cycle` states it repeats forever, as TLC prints it and as the runner's JSON
/// (`{"stem", "cycle", "back_to"}`)
#[derive(Clone, Debug, PartialEq)]
pub struct Lasso {
    pub stem: u64,
    /// At least 1: a cycle of one state stutters there
    pub cycle: u64,
    pub json: Json,
}

impl Lasso {
    /// The action TLC shows closing the cycle (`Back to state`): the call with its arguments
    /// where the step was a parameterized action's, as every trace row shows it
    pub fn back_action(&self) -> Option<&str> {
        let back = &self.json["back_to"];
        back.get("call").unwrap_or(&back["action"]).as_str()
    }
}

/// Where evaluating an invariant raised an error, which decides TLC's exit code and totals
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvariantErrorAt {
    /// An initial state, which TLC reports as an error computing the initial states (exit
    /// 75), with TLC's totals there
    Initial(InitTotals),
    /// A successor, after which TLC replays the step it came from
    Successor(Replay),
}

/// What TLC's replay of a step met. Once an invariant fails to evaluate on a successor, TLC
/// generates the successors of the state it came from again with its call-stack tool, to
/// place the error (`ModelChecker.doNext`), with the visited set it has: it checks the
/// invariants of each successor it has not seen, adding it to the distinct states and
/// queueing it, and every step's `[][A]_v`, and the first error it raises gives the exit
pub use warpspec_abi::check_order::ReplayOutcome as Replay;

/// A false check TLC reports during its second pass over Init after a temporal state
/// predicate raised an error in `LiveCheck.addInitState`
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InitReported {
    /// The named invariant
    Invariant(String),
    /// The named PROPERTY's initial-state conjunct
    Property(String),
}

/// Where computing the initial states raised an error
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitStep {
    /// Evaluating the initial predicate, where TLC stops with its totals so far
    Predicate,
    /// An initial state Init left with a variable unassigned, where TLC exits 255 with code
    /// 2102, the partial state (`null` where unassigned), and no closing totals
    Incomplete,
    /// Checking an initial state whose value TLC cannot print (such as an unsorted set
    /// enumeration whose members do not compare): `ModelChecker.modelCheck` calls
    /// `errState.toString()`, throwing an uncaught `RuntimeException` with exit 255 and no
    /// closing totals
    Unprintable,
    /// Checking an initial state the predicate gave, with TLC's totals there
    State(StateCheck, InitTotals),
}

/// What TLC evaluates on an initial state to decide whether to keep it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateCheck {
    /// A CONSTRAINT the cfg names
    Constraint,
    /// A `_POSSIBLE` predicate
    Possible,
    /// The cfg's VIEW
    View,
    /// The state's own fingerprint, where the cfg names no VIEW
    Fingerprint,
}

/// Where TLC reports a failure during initial state generation
#[derive(Clone, Debug, PartialEq)]
pub enum InitialContext {
    /// The error alone: one evaluating the initial predicate, or one checking a state it gave
    /// that TLC reports without the state
    Predicate,
    /// TLC reports the error with the initial state it was checking
    AtState(NamedState),
}

impl InitialContext {
    /// Where the checker that takes Init's states as `init` reports the error its first pass met
    /// as `met` checking one of them, which `show` shows where the report names it
    pub(super) fn of(
        init: InitBatch,
        met: CheckRaised,
        show: impl FnOnce() -> R<ShownState>,
    ) -> R<Self> {
        Ok(match StateAttachment::of(init, met) {
            StateAttachment::Named => Self::AtState(NamedState(show()?)),
            StateAttachment::Alone => Self::Predicate,
        })
    }
}

/// An initial state TLC's report names, which only [`InitialContext::of`] makes
#[derive(Clone, Debug, PartialEq)]
pub struct NamedState(ShownState);

impl std::ops::Deref for NamedState {
    type Target = ShownState;
    fn deref(&self) -> &ShownState {
        &self.0
    }
}

/// Which of TLC's messages says that a conjunct of Init is no Boolean
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NonBooleanInit {
    /// Text without a message code of its own, for a literal or an operator TLC evaluates itself
    Uncoded,
    /// The message naming the value found
    Found,
    /// The message for a function or sequence applied to its argument, which names no value
    Applied,
}

/// TLC's second pass over a failed initial predicate
#[derive(Clone, Debug, PartialEq)]
pub enum InitDiagnostic {
    /// A conjunct that is no Boolean
    Predicate {
        message: String,
        stack: Vec<SpecLoc>,
        form: NonBooleanInit,
        prints: Vec<Vec<String>>,
    },
    /// Output repeated by CallStackTool when evaluating Init raises an exception
    Evaluation {
        context: Box<InitialContext>,
        diagnostic: EvaluationDiagnostic,
        prints: Vec<Vec<String>>,
    },
}

/// Whether TLC's report of an error checking an initial state names that state, as
/// `EC.TLC_INITIAL_STATE` (2102) "While working on the initial state", or is the error alone
/// (1000). [`StateAttachment::of`] is the only rule, with and without `-continue`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StateAttachment {
    Named,
    Alone,
}

impl StateAttachment {
    /// What the checker that takes Init's states as `init` reports of the error its first pass
    /// met as `met`. That pass runs TLC's `FastTool` ([`crate::eval::Machine::fast_tool`]), so
    /// `met` is the class the exception was raised with, which no value's source replaced
    pub(super) fn of(init: InitBatch, met: CheckRaised) -> Self {
        match init {
            // `DFIDModelChecker.doInit` names the state for every error
            InitBatch::Whole => Self::Named,
            // `ModelChecker.DoInitFunctor` keeps the state for any other error, but a module's
            // `EvalException` or a false `Assert` escapes before it does
            InitBatch::Streamed => match met {
                CheckRaised::Method
                | CheckRaised::Tlc
                | CheckRaised::Sourced
                | CheckRaised::Undefined
                | CheckRaised::Runtime
                | CheckRaised::NotBoolean => Self::Named,
                CheckRaised::Module | CheckRaised::Overflow | CheckRaised::Assert => Self::Alone,
            },
        }
    }
}

/// The totals TLC closes with after an error checking an initial state. TLC prints the
/// error, computes the initial states again with the tool that places errors, counting them
/// from 0, and stops that second pass where the error is raised again. An error a composite
/// value's operation raises there, on a value the expression built (membership in a set
/// enumeration written in place), it raises as a `FingerprintException`, which it goes past,
/// counting every initial state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitTotals {
    /// The states counted up to the error, the distinct ones kept and queued
    SoFar,
    /// Replay counted more generated states after the error. The distinct and queued
    /// counts still stop at the error
    Replayed(u64),
    /// Not ones the interpreter knows: it cannot tell whether TLC raises the error as a
    /// `FingerprintException`, and the initial states past it change the count
    Unknown,
}

/// What kind of error TLC raises checking an initial state, which decides its totals
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CheckRaised {
    /// TLC's own error, such as comparing values of different kinds, which TLC may raise as a
    /// `FingerprintException` where a composite value's operation raises it, which the
    /// interpreter does not tell apart
    Tlc,
    /// A Java method boundary prevents the error from counting later initial states
    Method,
    /// TLC's own error raised inside an operation of a composite value the expression built
    /// ([`Fault::Sourced`]), which TLC's second pass raises as a `FingerprintException`
    Sourced,
    /// An undefined identifier or unassigned primed variable (`EC.TLC_EVAL_ID_UNDEFINED`, 2280),
    /// which TLC exits 151 for on an initial liveness atom
    Undefined,
    /// A standard module's error, such as `x \div 0`, which those operations never raise as a
    /// `FingerprintException`, as their operands are values already
    Module,
    /// A standard module's integer overflow (`Fault::Overflow`), a module error on a step
    Overflow,
    /// A false `Assert`, which TLC raises with its own code (exit 14), and never as a
    /// `FingerprintException` either
    Assert,
    /// An invariant or an initial state's CONSTRAINT whose value is no Boolean, which TLC
    /// finds testing the value it got, past any operation that could raise a
    /// `FingerprintException`
    NotBoolean,
    /// [`CheckRaised::Tlc`] that TLC's second pass over Init raises outside any value's source,
    /// as a `RuntimeException` that stops the pass there; only that pass tells it apart
    Runtime,
}

impl CheckRaised {
    /// The kind of error `f` is, none for a fault TLC does not raise
    pub(crate) fn of(f: &Fault) -> Option<CheckRaised> {
        use warpspec_value::FaultClass;
        let class = f.class();
        if matches!(f, Fault::Method(_)) {
            return Some(Self::Method);
        }
        Some(match class.tlc_exception()? {
            TlcException::Fingerprint => Self::Sourced,
            TlcException::Runtime if class == FaultClass::Undefined => Self::Undefined,
            TlcException::Runtime => Self::Tlc,
            TlcException::Eval if class == FaultClass::Overflow => Self::Overflow,
            TlcException::Eval if class == FaultClass::Assert => Self::Assert,
            TlcException::Eval => Self::Module,
        })
    }

    /// The class of TLC's exception, which gives the exit where TLC's replay raises it
    pub(crate) fn kind(self) -> RaisedKind {
        match self {
            CheckRaised::Method
            | CheckRaised::Tlc
            | CheckRaised::Sourced
            | CheckRaised::Undefined
            // `Tool.isValid` raises it with `Assert.fail`, as the evaluator raises its errors
            | CheckRaised::NotBoolean
            | CheckRaised::Runtime => RaisedKind::Core,
            CheckRaised::Module | CheckRaised::Overflow => RaisedKind::Module,
            CheckRaised::Assert => RaisedKind::Assert,
        }
    }

    /// The class a compiled claim states this error by, which names an undefined identifier
    /// apart from the core errors [`CheckRaised::kind`] counts it with
    pub(crate) fn claimed(self) -> Option<RaisedKind> {
        match self {
            CheckRaised::Undefined => Some(RaisedKind::Undefined),
            CheckRaised::NotBoolean
            | CheckRaised::Method
            | CheckRaised::Tlc
            | CheckRaised::Sourced
            | CheckRaised::Runtime
            | CheckRaised::Module
            | CheckRaised::Overflow
            | CheckRaised::Assert => Some(self.kind()),
        }
    }

    /// Whether a claim may state class `stated` for this error, which Init's first pass met
    /// without any source. A claim states the class the call-stack tool raises, which is the
    /// core evaluator's where a value's source replaced the exception. The second pass, which
    /// has the sources, settles which ([`Evidence::initial_class`])
    ///
    /// [`Evidence::initial_class`]: super::witness::Evidence::initial_class
    pub(super) fn may_be_claimed(self, stated: RaisedKind) -> bool {
        self.claimed() == Some(stated) || stated == RaisedKind::Core
    }

    /// TLC's totals for this error raised on the `k`th initial state, where Init gives
    /// `all` initial states, none when the interpreter could not compute them all
    pub(super) fn totals(self, k: u64, all: Option<u64>) -> InitTotals {
        match (self, all) {
            (
                CheckRaised::Method
                | CheckRaised::Undefined
                | CheckRaised::Module
                | CheckRaised::Overflow
                | CheckRaised::Assert
                | CheckRaised::NotBoolean
                | CheckRaised::Runtime,
                _,
            ) => InitTotals::SoFar,
            // replay changes the reported count only if it visits another state
            (CheckRaised::Sourced | CheckRaised::Tlc, Some(n)) if n == k => InitTotals::SoFar,
            (CheckRaised::Sourced, Some(n)) => InitTotals::Replayed(n),
            (CheckRaised::Sourced | CheckRaised::Tlc, _) => InitTotals::Unknown,
        }
    }

    /// Whether TLC's totals for this error may count the initial states past it
    pub(super) fn counts_past(self) -> bool {
        match self {
            CheckRaised::Tlc | CheckRaised::Sourced | CheckRaised::Undefined => true,
            CheckRaised::Method
            | CheckRaised::Module
            | CheckRaised::Overflow
            | CheckRaised::Assert
            | CheckRaised::NotBoolean
            | CheckRaised::Runtime => false,
        }
    }
}

/// What raised a [`Verdict::NextError`], which decides TLC's exit code and what its trace
/// ends with
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NextCause {
    /// An error evaluating Next (TLC's exit 75), traced up to the state it was expanding
    Eval,
    /// A standard-module `EvalException` evaluating Next or VIEW on a successor (TLC's exit
    /// 255), traced up to the state it was expanding
    Module,
    /// A standard-module `EvalException` inside an action composition `A \cdot B` (TLC's exit
    /// 255), traced up to the state it was expanding
    Composed,
    /// [`NextCause::Module`] for a result outside TLC's 32-bit integers (exit 255)
    Overflow,
    /// A false Assert evaluating Next (exit 14), traced up to the state it was expanding
    Assert,
    /// A successor Next left with a variable unassigned (exit 75), traced up to that
    /// successor, `null` where unassigned
    Incomplete,
    /// A CONSTRAINT or ACTION_CONSTRAINT whose value on a successor is not a Boolean (exit 75),
    /// traced up to that successor
    ConstraintNotBoolean(Pruner),
    /// A false Assert evaluating a CONSTRAINT or ACTION_CONSTRAINT on a successor (exit 14),
    /// traced up to that successor
    ConstraintAssert(Pruner),
    /// An error evaluating a CONSTRAINT or ACTION_CONSTRAINT on a successor that TLC raises as
    /// a `RuntimeException` (exit 75), traced up to that successor
    ConstraintEval(Pruner),
    /// A standard-module `EvalException` evaluating a CONSTRAINT or ACTION_CONSTRAINT on a
    /// successor (exit 255), traced up to that successor
    ConstraintModule(Pruner),
    /// [`NextCause::ConstraintModule`] for a result outside TLC's 32-bit integers (exit 255)
    ConstraintOverflow(Pruner),
}

/// Which of the cfg's checks on a successor raised an error, CONSTRAINT or ACTION_CONSTRAINT
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Pruner {
    Constraint,
    ActionConstraint,
}

impl Pruner {
    pub(crate) fn kind(self) -> claim::ConstraintKind {
        match self {
            Self::Constraint => claim::ConstraintKind::State,
            Self::ActionConstraint => claim::ConstraintKind::Action,
        }
    }
}

impl NextCause {
    /// The exception class TLC records for the step, independent of the encoding width
    pub fn raised(self) -> RaisedKind {
        match self {
            Self::Assert | Self::ConstraintAssert(_) => RaisedKind::Assert,
            Self::Module
            | Self::Composed
            | Self::Overflow
            | Self::ConstraintModule(_)
            | Self::ConstraintOverflow(_) => RaisedKind::Module,
            Self::Eval
            | Self::Incomplete
            | Self::ConstraintEval(_)
            | Self::ConstraintNotBoolean(_) => RaisedKind::Core,
        }
    }

    /// Whether TLC raises it computing a successor before Next generated it, so a state that
    /// generated none before it is one TLC checks for a deadlock too: not a successor Next left
    /// incomplete, nor a CONSTRAINT's error on one it generated
    pub(crate) fn raised_before_deadlock(self) -> bool {
        self != Self::Incomplete && self.pruner().is_none()
    }

    /// The CONSTRAINT or ACTION_CONSTRAINT that raised it on a successor, which TLC traces up
    /// to that successor; none for an error computing the successor itself
    pub fn pruner(self) -> Option<Pruner> {
        match self {
            Self::ConstraintNotBoolean(p)
            | Self::ConstraintAssert(p)
            | Self::ConstraintEval(p)
            | Self::ConstraintModule(p)
            | Self::ConstraintOverflow(p) => Some(p),
            Self::Eval
            | Self::Module
            | Self::Composed
            | Self::Overflow
            | Self::Assert
            | Self::Incomplete => None,
        }
    }

    /// Whether a CONSTRAINT or ACTION_CONSTRAINT raised it on a successor
    pub fn constraint(self) -> bool {
        self.pruner().is_some()
    }
}

/// What part of a PROPERTY a [`Verdict::PropertyViolated`] names
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropertyKind {
    /// A state predicate the PROPERTY conjoins, false on an initial state
    Initial,
    /// A `[][A]_v` the PROPERTY conjoins, false on a step
    Action,
    /// A safety-temporal PROPERTY (`L :: []P`, `[]~<>P`, `~<>P`, `[][]P`, `[](P => []Q)`,
    /// etc.) whose violation TLC detects mid-BFS during `LiveCheck.addNextState` (exit 12
    /// with a finite trace)
    SafetyTemporal,
}

impl PropertyKind {
    /// The kind as the runner's JSON names it
    pub fn name(self) -> &'static str {
        match self {
            Self::Initial => "initial",
            Self::Action => "action",
            Self::SafetyTemporal => "safety_temporal",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EVERY_RAISED: [CheckRaised; 9] = [
        CheckRaised::Tlc,
        CheckRaised::Method,
        CheckRaised::Sourced,
        CheckRaised::Undefined,
        CheckRaised::Module,
        CheckRaised::Overflow,
        CheckRaised::Assert,
        CheckRaised::NotBoolean,
        CheckRaised::Runtime,
    ];

    #[test]
    fn only_a_breadth_first_eval_exception_is_reported_without_its_state() {
        let alone = |init| {
            EVERY_RAISED
                .into_iter()
                .filter(|&met| StateAttachment::of(init, met) == StateAttachment::Alone)
                .collect::<Vec<_>>()
        };
        assert_eq!(
            alone(InitBatch::Streamed),
            [
                CheckRaised::Module,
                CheckRaised::Overflow,
                CheckRaised::Assert
            ]
        );
        assert_eq!(alone(InitBatch::Whole), []);
    }

    #[test]
    fn a_claim_states_an_errors_own_class_or_the_one_a_source_gives_it() {
        let stated = [
            RaisedKind::Assert,
            RaisedKind::Core,
            RaisedKind::Module,
            RaisedKind::Undefined,
            RaisedKind::Unknown,
        ];
        let allowed = |met: CheckRaised| stated.map(|kind| met.may_be_claimed(kind));
        assert_eq!(
            allowed(CheckRaised::Module),
            [false, true, true, false, false]
        );
        assert_eq!(
            allowed(CheckRaised::Assert),
            [true, true, false, false, false]
        );
        assert_eq!(
            allowed(CheckRaised::Undefined),
            [false, true, false, true, false]
        );
        assert_eq!(
            allowed(CheckRaised::Tlc),
            [false, true, false, false, false]
        );
    }
}
