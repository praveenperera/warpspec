//! The breadth-first search, as warpspec's CPU runner makes it: level by level, each level's
//! states expanded in order, every successor counted as generated, duplicates and the ones a
//! CONSTRAINT prunes included, and a level's failures reported once the level is expanded,
//! a deadlock before a failed invariant before an error computing a successor

mod dfid;
use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::time::{Duration, Instant};

use serde_json::{Value as Json, json};
use warpspec_abi::check_order::{
    CheckMode, InvariantScan, KeepCallStack, ReplayCheck, ReplayFalse, ReplayRule, ViolatedCheck,
};
use warpspec_abi::finalization::{
    self, CheckEnd, FiniteEnd, FiniteTrace, InitialFailure, SearchCounts, WalkEnd, Witness,
    WitnessPlan, WorkerFailure,
};
use warpspec_abi::trace_recovery::{
    self as tr, EvalErrorSite, ExpandedState, InvariantSite, PassEvidence, RecoveryPasses,
    RecoveryPhase, StepEvidence, TraceFailure, TraceRecoveryOutcome,
};
use warpspec_abi::{RaisedKind, SiteRef, ViolationKind};
use warpspec_abi::{search_counts::ClosingTotals, wire::claim};
use warpspec_tableau::frontend::TableauError;

use crate::action::{Label, Sink, Succ, enumerate_init, enumerate_named, generation_result};
use crate::constraints::Asked;
use crate::diagnostic::{DiagnosticPass, Thrown};
use crate::early::{self, Decided, Known};
use crate::error::{Fault, R, TlcError};
use crate::eval::{Ctx, Deferral, Draws, Effects, Machine, St};
use crate::finalize::{
    Finalized, Finalizers, LassoStates, LivenessRecovery, Printer, Rows, TraceSteps, Unreplayed,
    Values, finish_search, liveness_postconditions, recover_liveness,
};
use crate::fingerprint::{self, State, StateKey};
use crate::list::List;
use crate::live::{self, AtomFault, Expansion, Plan, Recorder, ResolvedProps, WalkReplay};
use crate::load::{OnFull, Program};
use crate::memory::{BudgetedTable, BudgetedVec};
use crate::par::{self, InvResult, ParPool, SendFault, SuccEntry};
use crate::render::show_state;
use crate::startup::{Begun, Started, run_startup};
use crate::value::{self, Atom, Budget, Cutoff, Items, Lazy, Value};
use crate::{DiagnosticStack, EvaluationDiagnostic, ShownState, SpecLoc};
use warpspec_sema::hir::{Expr, OpDef};
use warpspec_tlc_value::RuntimeClass;
use warpspec_value::TlcException;

pub use crate::memory::MemoryLimit;
pub use crate::value::Cancel;

/// When the interpreter gives a search up for the compiled pipeline
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Limits {
    /// The most distinct states it keeps
    pub max_distinct: Option<u64>,
    /// The longest it searches
    pub max_elapsed: Option<Duration>,
    /// What gives it up from another thread
    pub cancel: Option<Cancel>,
    /// The memory it may hold, past which it stops with [`Stop::Memory`]
    pub memory: MemoryLimit,
}

impl Limits {
    /// Why a search that ran out of time stopped: given up, or past its time limit
    pub(crate) fn passed(&self) -> String {
        if self.cancel.as_ref().is_some_and(Cancel::cancelled) {
            "given up by its caller".to_string()
        } else {
            format!(
                "longer than {} ms",
                self.max_elapsed.unwrap_or_default().as_millis()
            )
        }
    }
}

/// States kept between two readings of the memory the process holds; a reading also comes
/// before each of the search's tables grows
const MEASURE_EVERY: u32 = 1024;

/// Observations from the coordinator, excluding uncommitted worker results and replays
pub struct Progress {
    /// Current level, zero while computing initial states
    pub depth: u64,
    /// All states generated, including repeats
    pub generated: u64,
    /// States retained
    pub distinct: u64,
    /// States left to expand
    pub queue: u64,
    /// Workers used for this level
    pub workers: u32,
}

/// What a search counted where it stopped, as TLC's closing totals count it: for a failure,
/// up to and with the state that failed
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Stats {
    /// Initial counts, absent before Init finishes
    pub init: Option<InitCount>,
    pub distinct: u64,
    pub generated: u64,
    /// The depth TLC reports: the level of the deepest state kept, at least 1 once any state
    /// was generated, and 0 when none was
    pub depth: u64,
    /// States kept and not yet expanded, the one that failed never among them
    pub queue: u64,
    /// Widest expanded level, zero when no level width was recorded
    pub widest_level: u64,
    pub seconds: f64,
}

/// What computing the initial states counted, as TLC's message on finishing them reports
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InitCount {
    /// Every state Init gave, a repeat and one the CONSTRAINT prunes too
    pub generated: u64,
    /// The distinct ones kept, told apart by their VIEW or under SYMMETRY
    pub distinct: u64,
}

/// The stopped worker and the diagnostic input it left behind
struct Diagnostic<'a> {
    failure: &'a Failure,
    decision: &'a tr::DecidedRecovery,
    stack: Replay,
}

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
    // the call-stack tool can attach the source of a value to the same evaluation error
    fn replayed_as(&self, replay: &Self) -> bool {
        self == replay
            || matches!((self, replay), (Self::Raised(TlcError::Eval(a)), Self::Raised(TlcError::Sourced(b))) if a == b)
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

    fn predicate(prog: &Program, expr: &Expr, fallback: &str) -> Self {
        let location = prog.check_locations.get(&expr.id());
        Self::non_boolean(location.map_or(fallback, String::as_str))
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
    /// A state falsifies an invariant, or a PROPERTY's `[]P`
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
    /// A PROPERTY's state predicate fails on an initial state, or its `[][A]_v` on a step
    PropertyViolated {
        kind: PropertyKind,
        property: String,
    },
    /// Computing a successor raised an error TLC raises too, in the named action
    NextError {
        action: Option<String>,
        message: CheckError,
        cause: NextCause,
        /// Whether TLC's liveness step on the state it was expanding left its replay of the
        /// state to run, which decides the exit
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
    /// A temporal PROPERTY fails on the behavior the lasso shows
    LivenessViolated {
        property: String,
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

/// A liveness counterexample: a behavior that runs through `stem` states into a cycle of
/// `cycle` states it repeats forever, as TLC prints it and as the runner's JSON
/// (`{"stem", "cycle", "back_to"}`)
#[derive(Clone, Debug, PartialEq)]
pub struct Lasso {
    pub stem: u64,
    /// At least 1: a cycle of one state stutters there
    pub cycle: u64,
    pub text: String,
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum InitialSite {
    Admission,
    Invariant(usize),
    Property(usize),
}

enum InitReplay {
    Evaluation(TlcError),
    Check {
        site: InitialSite,
        /// Whether Pass 1 stored this state in the seen set (not pruned by CONSTRAINT)
        stored: bool,
        fault: CheckError,
        context: Box<InitialContext>,
    },
    Live {
        error: InitAtomError,
        first: usize,
        tableau_prints: Vec<std::ops::Range<usize>>,
    },
}

struct InitAtomError {
    state: u32,
    atom: String,
    error: TlcError,
}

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
    /// Checking an initial state the predicate gave, its CONSTRAINT or VIEW, with TLC's
    /// totals there
    State(InitTotals),
}

/// Where TLC reports a failure during initial state generation
#[derive(Clone, Debug, PartialEq)]
pub enum InitialContext {
    /// The initial predicate or a module exception without a state attachment
    Predicate,
    /// TLC reports the error with the initial state it was checking
    AtState(ShownState),
}

/// TLC's second pass over a failed initial predicate
#[derive(Clone, Debug, PartialEq)]
pub enum InitDiagnostic {
    /// A non-boolean conjunct, before or after all variables were assigned
    Predicate {
        message: String,
        stack: Vec<SpecLoc>,
        nested: bool,
        prints: Vec<Vec<String>>,
    },
    /// Output repeated by CallStackTool when evaluating Init raises an exception
    Evaluation {
        context: Box<InitialContext>,
        diagnostic: EvaluationDiagnostic,
        prints: Vec<Vec<String>>,
    },
    /// An initial value failed to fingerprint after Init produced the state
    Fingerprint {
        state: String,
        source: crate::load::FingerprintSource,
    },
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
pub(crate) enum Raised {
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
    /// [`Raised::Tlc`] that TLC's second pass over Init raises outside any value's source,
    /// as a `RuntimeException` that stops the pass there; only that pass tells it apart
    Runtime,
}

/// How TLC's second pass over Init raises an error, as far as the interpreter can tell
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Replayed {
    /// The pass raises it as this kind
    Known(Raised),
    /// An operation on a value whose source the interpreter does not track, which TLC raises
    /// as a `FingerprintException` (going past it) only when the pass built that value
    UnknownSource,
}

/// How a diagnostic pass with TLC's call-stack tool raises an error of kind `raised`, from
/// where the replay placed it: an operation on a value the pass built raises a
/// `FingerprintException` (which TLC's second pass over Init goes past, counting every initial
/// state), and an error raised outside any value's source, the evaluator's own included, is
/// raised where it is. An error the replay did not place is of unknown source
fn replayed(raised: Raised, thrown: Option<Thrown>) -> Replayed {
    match (raised, thrown) {
        (Raised::Sourced, _) | (Raised::Tlc, Some(Thrown::Fingerprint)) => {
            Replayed::Known(Raised::Sourced)
        }
        (Raised::Tlc, Some(Thrown::UnknownSource) | None) => Replayed::UnknownSource,
        (Raised::Tlc, Some(Thrown::Nested)) => Replayed::Known(Raised::Runtime),
        (
            Raised::Method
            | Raised::Undefined
            | Raised::Module
            | Raised::Overflow
            | Raised::Assert
            | Raised::NotBoolean
            | Raised::Runtime,
            _,
        ) => Replayed::Known(raised),
    }
}

/// [`replayed`] in TLC's second pass over Init, which goes past an error of unknown source
/// as if it were a `FingerprintException`, noting it in `unknown_source` so the pass can tell
/// afterwards whether the source changed TLC's answer
fn init_replayed(raised: Raised, thrown: Option<Thrown>, unknown_source: &mut bool) -> Raised {
    match replayed(raised, thrown) {
        Replayed::Known(r) => r,
        Replayed::UnknownSource => {
            *unknown_source = true;
            Raised::Sourced
        }
    }
}

impl Raised {
    /// The kind of error `f` is, none for a fault TLC does not raise
    pub(crate) fn of(f: &Fault) -> Option<Raised> {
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

    /// The class of TLC's exception, which gives the exit where TLC's replay raises it; none
    /// for a value that is no Boolean, which TLC finds past the evaluation
    pub(crate) fn kind(self) -> Option<RaisedKind> {
        match self {
            Raised::Method
            | Raised::Tlc
            | Raised::Sourced
            | Raised::Undefined
            | Raised::Runtime => Some(RaisedKind::Core),
            Raised::Module | Raised::Overflow => Some(RaisedKind::Module),
            Raised::Assert => Some(RaisedKind::Assert),
            Raised::NotBoolean => None,
        }
    }

    /// The class a compiled claim states this error by, which names an undefined identifier
    /// apart from the core errors [`Raised::kind`] counts it with
    pub(crate) fn claimed(self) -> Option<RaisedKind> {
        match self {
            Raised::Undefined => Some(RaisedKind::Undefined),
            _ => self.kind(),
        }
    }

    /// Whether TLC reports this error checking an initial state with that state, as
    /// `EC.TLC_INITIAL_STATE` (2102) "While working on the initial state", rather than alone
    /// (1000): `ModelChecker.modelCheck` prints a standard module's `EvalException` and a
    /// false `Assert` without it
    fn at_state(self) -> bool {
        match self {
            Raised::Method
            | Raised::Tlc
            | Raised::Sourced
            | Raised::Undefined
            | Raised::Runtime
            | Raised::NotBoolean => true,
            Raised::Module | Raised::Overflow | Raised::Assert => false,
        }
    }

    /// TLC's totals for this error raised on the `k`th initial state, where Init gives
    /// `all` initial states, none when the interpreter could not compute them all
    fn totals(self, k: u64, all: Option<u64>) -> InitTotals {
        match (self, all) {
            (
                Raised::Method
                | Raised::Undefined
                | Raised::Module
                | Raised::Overflow
                | Raised::Assert
                | Raised::NotBoolean
                | Raised::Runtime,
                _,
            ) => InitTotals::SoFar,
            // replay changes the reported count only if it visits another state
            (Raised::Sourced | Raised::Tlc, Some(n)) if n == k => InitTotals::SoFar,
            (Raised::Sourced, Some(n)) => InitTotals::Replayed(n),
            (Raised::Sourced | Raised::Tlc, _) => InitTotals::Unknown,
        }
    }

    /// Whether TLC's totals for this error may count the initial states past it
    fn counts_past(self) -> bool {
        !matches!(
            self,
            Raised::Method
                | Raised::Module
                | Raised::Overflow
                | Raised::Assert
                | Raised::NotBoolean
                | Raised::Runtime
        )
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

/// A completed trace recovery, with TLC's error where it fails rebuilding the trace's last
/// step
#[derive(Clone, Debug, PartialEq)]
pub struct RecoveredTrace {
    pub decided: tr::DecidedRecovery,
    /// The error TLC raises evaluating the last step's action again, exactly where the
    /// recovery fails like TLC with an evaluation fault
    pub rebuild_error: Option<TlcError>,
}

/// A counterexample: TLC's text, and the runner's JSON (`violation` and `trace`)
#[derive(Clone, Debug, PartialEq)]
pub struct Trace {
    /// The completed recovery for a BFS failure, absent for a directly held behavior
    pub recovery: Option<RecoveredTrace>,
    pub text: String,
    pub json: Json,
}

impl Trace {
    /// The failure that led to this BFS trace, before any alias changed its rows
    pub fn failure(&self) -> Option<TraceFailure> {
        self.recovery
            .as_ref()
            .map(|r| r.decided.plan().context().failure)
    }
}

/// TLC's histogram of new successors per expanded parent
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Outdegree([u64; 32]);

impl Outdegree {
    fn record(&mut self, new: usize) {
        let bucket = &mut self.0[new.min(31)];
        *bucket = bucket.saturating_add(1);
    }

    /// Rounded mean, minimum, maximum and the bucket at zero-based rank floor(0.95 n)
    pub fn summary(&self) -> Option<(u128, usize, usize, usize)> {
        let min = self.0.iter().position(|&n| n != 0)?;
        let max = self.0.iter().rposition(|&n| n != 0)?;
        let count: u128 = self.0.iter().copied().map(u128::from).sum();
        let sum: u128 = self
            .0
            .iter()
            .enumerate()
            .map(|(i, &n)| i as u128 * u128::from(n))
            .sum();
        let mut cumulative = 0;
        let p95 = self.0.iter().position(|&n| {
            cumulative += u128::from(n);
            cumulative > count * 95 / 100
        })?;
        Some(((sum + count / 2) / count, min, max, p95))
    }
}

/// Facts recorded by the checker for the message stream, including on a passing run
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CheckMessages {
    /// On-disk modules checked by SANY
    pub modules: Vec<std::path::PathBuf>,
    /// Constant-level invariants that evaluated to TRUE and were dropped, each once in the
    /// cfg's order, as far as startup got: TLC warns of each as it finds it
    pub constant_invariants: Vec<String>,
    /// How many of startup's prints came before TLC checked the ASSUMEs, which it warns of
    /// the cfg's checks and counts the tableau's branches before; none where startup ended
    /// before the ASSUMEs, after all of them
    pub before_assumptions: Option<usize>,
    /// State predicates supplied as properties
    pub state_properties: Vec<String>,
    /// Number of temporal solutions, absent without temporal checking
    pub temporal: Option<usize>,
    /// Source ranges for trace captions, absent where a name covers different actions
    pub diagnostic_actions: BTreeMap<String, Option<String>>,
    /// The exception caught while replaying the failing action or successor check
    pub evaluation: Option<Box<EvaluationDiagnostic>>,
    /// The selected liveness solution requires a warning on a stuttering loop
    pub warn_stuttering: bool,
    /// TLC's samples from expanded parents, absent for runners without this measurement
    pub outdegree: Option<Box<Outdegree>>,
}

/// A finished check
#[derive(Debug, PartialEq)]
pub struct Report {
    /// Facts for TLC's startup and initial-state messages
    pub messages: CheckMessages,
    /// State writes awaiting publication of this run
    pub pending_writes: crate::PendingWrites,
    pub verdict: Verdict,
    /// What the search counted; for a failure, up to where it stopped
    pub stats: Stats,
    pub trace: Option<Trace>,
    /// What Print and PrintT printed, in order: each print's values as TLC writes them on one
    /// line, `Print(out, val)`'s two and `PrintT(out)`'s one, which TLC prints joined by two
    /// spaces after it pretty-prints each
    pub prints: Vec<Vec<String>>,
    /// How many of `prints`, from the first, startup made before Init
    pub startup_prints: usize,
    init_end: Option<usize>,
    /// How the cfg's checks were read, as the generator notes them
    pub notes: Vec<String>,
    /// Whether the check wrote a file or started a process, as the startup definitions and
    /// ASSUMEs requested from the enclosing check
    pub changed_world: bool,
    /// The temporal PROPERTIES under the cfg's SYMMETRY, which were checked over every state;
    /// none without a SYMMETRY or a temporal PROPERTY
    pub under_symmetry: Option<UnderSymmetry>,
    /// Choices an independent run may make differently
    pub draws: Draws,
    /// Additional messages from TLC's replay of an initial-state error
    pub init_diagnostic: Option<InitDiagnostic>,
    /// What TLC's liveness step on the state the search stopped expanding printed, which
    /// TLC prints after the trace and its finalizers
    pub liveness_prints: Vec<Vec<String>>,
    /// Inputs for finalizers or the reason replay is unavailable
    pub replay_inputs: Result<crate::ReplayInputs, String>,
    /// Per-action coverage counts when `Options::coverage` was set
    pub coverage: Option<crate::diag::CoverageReport>,
    /// Dump summary when `Options::dump` was set
    pub dump: Option<crate::diag::DumpReport>,
    /// `_POSSIBLE`'s register on TLC's workers once the search is done; None when the cfg
    /// names no `_POSSIBLE`
    pub possible: Option<PossibleRegisters>,
    /// Final values of numeric TLC registers (`TLCSet`/`TLCGet`) as TLA+ text, for
    /// `POSTCONDITION` evaluation after the search finishes
    pub regs: BTreeMap<i64, String>,
    /// What TLC's ALIAS and POSTCONDITIONs did, where the check ran them itself
    /// ([`crate::FinalizerOwner`])
    pub finalized: Option<Finalized>,
}

/// `_POSSIBLE`'s register `"s:_possible"` on TLC's workers once the search is done, in
/// the schedule where TLC's first worker took every step, one TLC with several workers may run
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PossibleRegisters {
    /// The counts `_Possible!_Track` recorded in `"s:_possible"`, each a map from predicate name
    /// to count (`None` when the register was unset on that worker):
    /// - `explorer`: on the first worker (Init's states and every step)
    /// - `idle`: on each other worker (Init's states alone, written on TLC's main thread)
    Counts {
        explorer: Option<BTreeMap<String, u64>>,
        idle: Option<BTreeMap<String, u64>>,
    },
    /// The register held a value `_Possible!_Track` did not build
    Foreign,
}

/// The register TLC's `_Possible` module counts its predicates in
pub const POSSIBLE_REGISTER: &str = "s:_possible";

pub use warpspec_sema::startup::UnderSymmetry;

/// Values the check printed, by the part of the check that printed them
pub struct PrintGroups<'a> {
    /// Startup definitions and assumptions
    pub startup: &'a [Vec<String>],
    /// Initial state generation and checks
    pub initial: &'a [Vec<String>],
    /// Exploration before trace recovery
    pub search: &'a [Vec<String>],
}

impl Report {
    /// Output by stage, absent if the recorded boundaries disagree with the print log
    pub fn print_groups(&self) -> Option<PrintGroups<'_>> {
        let end = self.init_end.unwrap_or(self.prints.len());
        Some(PrintGroups {
            startup: self.prints.get(..self.startup_prints)?,
            initial: self.prints.get(self.startup_prints..end)?,
            search: self.prints.get(end..)?,
        })
    }
}

/// Source of an integer literal rejected during TLC startup
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumeralSite {
    /// A loaded TLA+ module
    Spec,
    /// The model configuration
    Cfg,
}

impl NumeralSite {
    fn tlc_message(self, numeral: &str) -> String {
        match self {
            Self::Cfg => format!(
                "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a java.lang.NumberFormatException\n: For input string: \"{numeral}\""
            ),
            Self::Spec => format!("TLC can't handle a number this big.\n{numeral}"),
        }
    }
}

/// Why a check did not finish here
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    /// Startup failed after printing values or warning of the cfg's checks, before the run
    /// could hand its machine to the caller
    Startup {
        stop: Box<Stop>,
        prints: Vec<Vec<String>>,
        /// The constant-level INVARIANTs equal to TRUE TLC warned about before it stopped,
        /// each once, in the cfg's order ([`CheckMessages::constant_invariants`])
        warned: Vec<String>,
    },
    /// The search passed a limit
    Limit(String),
    /// The spec met a possible TLC evaluation error in an operation whose eagerness or order
    /// TLC may defer, so a handoff must not silently accept a compiled pass
    MaybeEval(String),
    /// The spec needs what the interpreter does not evaluate
    Unsupported(String),
    /// A compiler, engine, evidence or output failure, never a fallback request
    Fault(String),
    /// An invariant is above state level (TLC exit 76)
    InvariantLevel { name: String, message: String },
    /// SANY rejects the spec, with its messages
    Spec(String),
    /// TLC rejects an oversized numeral before startup
    NumberTooBig { site: NumeralSite, numeral: String },
    /// The cfg does not parse, or names what the spec does not define
    Config(String),
    /// Reading or parsing the configuration failed before SANY
    ConfigFile(warpspec_syntax::cfg::ErrorKind, String),
    /// The checks require a next-state predicate the configuration omitted
    MissingNext,
    /// A configured constant check evaluated to a value other than TRUE
    ConstantCheck {
        /// TLC's message
        message: String,
    },
    /// The search kept more distinct states than `--slots` allows, where a fixed fingerprint
    /// table of that many slots fills, with what it printed before then
    TableFull(Printed),
    /// The search, or a value evaluation builds, would pass the memory its [`MemoryLimit`]
    /// lets it hold, or an allocation for either failed, or the interpreter's thread could not
    /// get its stack
    Memory(String),
}

/// The lines a search printed before it stopped, startup's first
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Printed {
    /// Each print's values, in the order they printed
    pub prints: Vec<Vec<String>>,
    /// How many of `prints`, from the first, startup printed before any search
    pub startup: usize,
}

impl Stop {
    /// What it says
    pub fn message(&self) -> std::borrow::Cow<'_, str> {
        match self {
            Stop::NumberTooBig { site, numeral } => site.tlc_message(numeral).into(),
            Stop::Startup { stop, .. } => stop.message(),
            Stop::Limit(m)
            | Stop::MaybeEval(m)
            | Stop::Fault(m)
            | Stop::Unsupported(m)
            | Stop::Spec(m)
            | Stop::Config(m)
            | Stop::ConstantCheck { message: m, .. }
            | Stop::ConfigFile(_, m)
            | Stop::Memory(m) => m.as_str().into(),
            Stop::InvariantLevel { message, .. } => message.as_str().into(),
            Stop::TableFull(_) => "table full".into(),
            Stop::MissingNext => {
                "The configuration file did not specify the next state predicate.".into()
            }
        }
    }

    /// The same stop without the lines the spec printed before it, for a caller that shows
    /// none of them
    pub fn without_prints(self) -> Self {
        match self {
            Stop::Startup { stop, warned, .. } => Stop::Startup {
                stop: Box::new(stop.without_prints()),
                prints: Vec::new(),
                warned,
            },
            Stop::TableFull(_) => Stop::TableFull(Printed::default()),
            Stop::Limit(_)
            | Stop::MaybeEval(_)
            | Stop::Unsupported(_)
            | Stop::Fault(_)
            | Stop::InvariantLevel { .. }
            | Stop::Spec(_)
            | Stop::NumberTooBig { .. }
            | Stop::Config(_)
            | Stop::ConfigFile(..)
            | Stop::MissingNext
            | Stop::ConstantCheck { .. }
            | Stop::Memory(_) => self,
        }
    }
}

/// A state of a trace, the action into it, whether the constraints pruned it,
/// and its stored VIEW or SYMMETRY key when the state itself is not the key
type Step = (List<Value>, Option<Label>, bool, Option<Value>);
/// A state computing which failed, with the action into it and whether a CONSTRAINT or
/// ACTION_CONSTRAINT raised on it, which a trace marks as it marks a state they prune
type PartialStep = (Rc<[Option<Value>]>, Option<Label>, bool);

/// One state of a rendered trace, `None` for a variable Next left unassigned
struct Row<'a> {
    vars: Vec<Option<&'a Value>>,
    label: Option<&'a Label>,
    pruned: bool,
}

/// A kept state, with how the search reached it
struct Node {
    state: List<Value>,
    /// The state it was generated from, none for an initial state
    parent: Option<u32>,
    action: Option<Label>,
    /// Its level, 1 for an initial state
    level: u64,
}

/// How a state fails an invariant
#[derive(Clone, Debug)]
pub(crate) enum Breach {
    /// The invariant is FALSE there
    False,
    /// Evaluating it raised an error TLC raises too
    Error { message: CheckError, raised: Raised },
}

impl Breach {
    pub(crate) fn raised(f: Fault) -> R<Self> {
        let Some(raised) = Raised::of(&f) else {
            return Err(f);
        };
        Ok(Self::Error {
            message: CheckError::raised(f)?,
            raised,
        })
    }
}

/// Where a failure was met: a kept state, or a pruned one after its parent
#[derive(Clone)]
enum At {
    Kept(u32),
    Pruned {
        parent: Option<u32>,
        state: List<Value>,
        action: Option<Label>,
    },
    /// A step from kept state `parent` to a state found before, which a `[][A]_v` is checked
    /// on all the same
    Seen {
        parent: u32,
        state: List<Value>,
        action: Label,
    },
}

/// The compound values of the kept states, each held once: a kept state takes the value
/// held already in place of its own where the two are built alike ([`Value::identical`]),
/// so states share their parts, and comparing a successor with a kept state finds shared
/// parts equal at once. Values equal but built differently (a domain's form, a set TLC
/// holds unlisted) are never merged, as they behave differently
#[derive(Default)]
struct Pool {
    table: BudgetedTable<Value>,
}

impl Pool {
    /// The value held built alike to `v`, which is held from now on when none was
    fn intern(&mut self, v: &Value) -> Value {
        if matches!(
            v,
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
        ) {
            return v.clone();
        }
        let h = v.hash64();
        if let Some(x) = self.table.find(h, |x| x.identical(v)) {
            return x.clone();
        }
        self.table.insert_unique(h, v.clone(), Value::hash64);
        v.clone()
    }

    /// Budget-admitted interning for sub-values decoded on the coordinator from parallel workers
    /// so nested compound values (such as blockchain ledgers) share `Rc` allocations just as in
    /// single-worker execution.
    fn intern_budgeted(&mut self, v: Value, gate: &crate::memory::Gate) -> R<Value> {
        if matches!(
            v,
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
        ) {
            return Ok(v);
        }
        let h = v.hash64();
        if let Some(x) = self.table.find(h, |x| x.identical(&v)) {
            return Ok(x.clone());
        }
        self.table
            .reserve(1, Value::hash64, Some(gate), || "value pool".into())?;
        self.table.insert_unique(h, v.clone(), Value::hash64);
        Ok(v)
    }

    /// State `t` with each value the one held
    fn state(&mut self, t: State<'_>) -> List<Value> {
        t.values().map(|v| self.intern(v)).collect()
    }
}

/// Where [`Search::admit`] put a state: kept as the state with this id, or seen before as it
enum Admitted {
    New(u32),
    Seen(u32),
}
impl Admitted {
    fn disposition(&self) -> claim::Admission {
        match self {
            Self::New(_) => claim::Admission::New,
            Self::Seen(j) => claim::Admission::Seen {
                discovery: u64::from(*j),
            },
        }
    }
}

/// The kept states, told apart by their keys: a table of their ids, by key hash
#[derive(Default)]
struct Seen {
    table: BudgetedTable<u32>,
    /// Each kept state's key, by id, under a VIEW or SYMMETRY; empty when the key is the
    /// state itself
    keys: BudgetedVec<Value>,
}

impl Seen {
    /// The hash the table keys node `j` by
    fn hash_of(keys: &[Value], nodes: &[Node], j: u32) -> u64 {
        match keys.get(j as usize) {
            Some(k) => k.hash64(),
            None => Value::seq_hash(nodes[j as usize].state.iter()),
        }
    }
}

/// How long a bounded search walks Init's first choice on its own before it hands the rest
/// to the workers, so a small Init never starts them
const FAN_AFTER: Duration = Duration::from_millis(5);

/// The members of Init's first choice one window hands to the workers
const FAN_CHUNK: u128 = 1024;

/// A parallel Init's coordinator ([`crate::action::Fanout`]): it starts the worker pool once
/// Init's first choice looks worth it and hands the workers windows of its members
struct InitFan<'a, 'm, 'p> {
    m: &'m Machine<'p>,
    prog: &'p Program,
    /// The SYMMETRY's permutations, for the pool this may leave to Next
    perms: Vec<HashMap<Atom, Value>>,
    limits: Limits,
    /// Whether the workers may evaluate the invariants: they read no `TLCGet("level")`
    check_invs: bool,
    /// When the walk reached the choice
    started: Option<Instant>,
    pool: &'a mut Option<ParPool>,
    /// What the next state's emission learns of its invariants
    hint: &'a Cell<bool>,
    /// The pool did not start, so the walk stays on this thread
    no_pool: bool,
    /// A worker gave a member up, so it may hold interned values the coordinator lacks
    gave_up: bool,
}

impl crate::action::Fanout for InitFan<'_, '_, '_> {
    fn wants(&mut self, n: u128, done: u128) -> bool {
        if self.no_pool || n.saturating_sub(done) < 2 {
            return false;
        }
        let started = *self.started.get_or_insert_with(Instant::now);
        // a search with no limit was handed on as no small one, so its workers start at once
        let bounded = self.limits.max_distinct.is_some() || self.limits.max_elapsed.is_some();
        if bounded && started.elapsed() < FAN_AFTER {
            return false;
        }
        if self.pool.is_none() {
            *self.pool = ParPool::new(
                self.m,
                self.prog,
                &self.perms,
                &self.limits,
                self.m.deadline(),
            );
            self.no_pool = self.pool.is_none();
        }
        self.pool.is_some()
    }

    fn chunk(&self) -> u128 {
        FAN_CHUNK
    }

    fn window(&mut self, range: std::ops::Range<u128>) -> R<crate::action::Window> {
        let pool = self
            .pool
            .as_ref()
            .expect("a window follows the pool's start");
        let window = pool.init_window(self.m, self.prog, range, self.check_invs)?;
        if window.then == crate::action::WindowEnd::HandBack {
            self.gave_up = true;
        }
        Ok(window)
    }

    fn hint(&mut self, invariants_hold: bool) {
        self.hint.set(invariants_hold);
    }
}

pub(crate) struct Lookups {
    pub registers: Option<HashMap<crate::eval::Register, Value>>,
    pub seen: SeenInput,
}

pub(crate) enum SeenInput {
    Supplied(HashSet<Vec<Value>>),
    Unused,
}

pub(crate) fn first_invariant<'p>(
    m: &Machine<'p>,
    props: &ResolvedProps<'p>,
    t: St<'_>,
) -> R<Option<(usize, Breach)>> {
    scan_invariants(m, props, t, |_| Ok(false))
}

fn scan_invariants<'p>(
    m: &Machine<'p>,
    props: &ResolvedProps<'p>,
    t: St<'_>,
    mut pass_over: impl FnMut(&str) -> R<bool>,
) -> R<Option<(usize, Breach)>> {
    let cx = Ctx::succ(None, t);
    for (k, inv) in props.invariants.iter().enumerate() {
        let breach = match m.eval(inv.expr, &inv.env, &cx) {
            Ok(Value::Bool(true)) => continue,
            Ok(Value::Bool(false)) if pass_over(&inv.name)? => continue,
            Ok(Value::Bool(false)) => Breach::False,
            Ok(_) => Breach::Error {
                message: CheckError::predicate(m.prog, inv.expr, &inv.name),
                raised: Raised::NotBoolean,
            },
            Err(f) => Breach::raised(f)?,
        };
        return Ok(Some((k, breach)));
    }
    Ok(None)
}

impl Lookups {
    /// A supplied pass set cannot contain a state that fails a state-only invariant
    pub(crate) fn check_pass<'p>(&self, m: &Machine<'p>, props: &ResolvedProps<'p>) -> R<()> {
        let SeenInput::Supplied(states) = &self.seen else {
            return Ok(());
        };
        if props.invariants.is_empty() || par::inv_uses_level(m.prog) || par::search_uses_impure(m)
        {
            return Ok(());
        }
        let effects = m.effects.replace(Effects::Deferred(Deferral::Verification));
        let result = states
            .iter()
            .try_for_each(|state| require(first_invariant(m, props, St::Full(state))?.is_none()));
        m.effects.set(effects);
        result
    }

    fn verify(self, s: &Search<'_, '_>) -> R<()> {
        if let Some(regs) = &self.registers {
            require(*regs == *s.m.regs.borrow())?;
        }
        if let SeenInput::Supplied(seen) = self.seen {
            require(
                seen.len() as u64 == s.stats.distinct
                    && s.nodes.iter().all(|n| seen.contains(n.state.as_ref())),
            )?;
            *s.m.seen_states.borrow_mut() = seen;
        }
        Ok(())
    }
}

/// The terminal event, independent of whether earlier violations were enabled
enum Terminal<'a> {
    Pass(Option<&'a claim::History>),
    Init(&'a claim::InitExit),
    Expansion(&'a claim::ExpansionExit),
    TemporalNext(&'a claim::TemporalNextExit),
    SafetyTemporal(&'a claim::FiniteTemporalExit),
    Cycle(&'a claim::LassoExit),
}

impl<'a> Terminal<'a> {
    fn of(exit: &'a claim::SearchExit) -> R<Self> {
        use claim::{BfsExit, ContinueExit, DfidExit, FatalEvent, FinishedCounts, SearchExit};
        match exit {
            SearchExit::Dfid(DfidExit::Finished { .. })
            | SearchExit::Bfs(BfsExit::Finished { .. }) => Ok(Self::Pass(None)),
            SearchExit::Bfs(BfsExit::Recorded(h)) => Ok(Self::Pass(Some(h))),
            SearchExit::Dfid(DfidExit::InitFailure(e))
            | SearchExit::Bfs(BfsExit::InitFailure(e)) => Ok(Self::Init(e)),
            SearchExit::Dfid(DfidExit::ExpansionFailure(e))
            | SearchExit::Bfs(BfsExit::ExpansionFailure(e)) => Ok(Self::Expansion(e)),
            SearchExit::Bfs(BfsExit::TemporalNext(e)) => Ok(Self::TemporalNext(e)),
            SearchExit::Bfs(BfsExit::SafetyTemporal(e)) => Ok(Self::SafetyTemporal(e)),
            SearchExit::Bfs(BfsExit::Lasso(e)) => Ok(Self::Cycle(e)),
            SearchExit::Continue(ContinueExit::Finished {
                counts: FinishedCounts::Recorded(h),
                ..
            }) => Ok(Self::Pass(Some(h))),
            SearchExit::Continue(ContinueExit::Interrupted { terminal, .. }) => {
                match terminal.as_ref() {
                    FatalEvent::Init(e) => Ok(Self::Init(e)),
                    FatalEvent::Expansion(e) => Ok(Self::Expansion(e)),
                    FatalEvent::TemporalNext(e) => Ok(Self::TemporalNext(e)),
                    FatalEvent::SafetyTemporal(e) => Ok(Self::SafetyTemporal(e)),
                    FatalEvent::Lasso(e) => Ok(Self::Cycle(e)),
                }
            }
            _ => Err(mismatch()),
        }
    }
}

pub(crate) enum BoundEvidence {
    Passed {
        stats: Stats,
        initial: u64,
        lookups: Lookups,
        /// The claim itself where it holds the whole graph
        graph: Option<Box<WireReplay>>,
    },
    Witness(Box<WireReplay>),
}

/// How a claim's state words read as the run's values
pub(crate) enum StateWords {
    /// One word per variable: a sign-extended TLC integer, or a high half of 1 (Boolean), 2
    /// (string) or 3 (model value) over a low half of 0/1 or the atom's startup rank
    Scalar(Vec<Atom>),
    /// Packed in the compiled layout: every state the claim carries, decoded once when the
    /// claim was bound
    Packed(HashMap<Vec<u64>, Vec<Value>>),
}

impl StateWords {
    fn decode(&self, words: &[u64]) -> R<Vec<Value>> {
        match self {
            Self::Scalar(atoms) => words.iter().map(|&w| word_value(atoms, w)).collect(),
            Self::Packed(table) => table.get(words).cloned().ok_or_else(mismatch),
        }
    }

    /// Whether `values`, some unassigned, are the incomplete state `state`: word by word for
    /// scalar words; a packed state is read only whole, so an incomplete one never matches
    fn partial_matches(
        &self,
        budget: Budget<'_>,
        values: &[Option<Value>],
        state: &claim::PartialState,
    ) -> R<bool> {
        match self {
            Self::Scalar(atoms) => {
                if values.len() != state.words.len() {
                    return Ok(false);
                }
                for (v, w) in values.iter().zip(&state.words) {
                    if *v != w.map(|n| word_value(atoms, n)).transpose()? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Self::Packed(table) => {
                let Some(words) = state.words.iter().copied().collect::<Option<Vec<u64>>>() else {
                    return Ok(false);
                };
                let Some(row) = table.get(&words) else {
                    return Ok(false);
                };
                let Some(values) = values
                    .iter()
                    .map(Option::as_ref)
                    .collect::<Option<Vec<_>>>()
                else {
                    return Ok(false);
                };
                // a literal the replay holds in insertion order is still the decoded value
                replay_matches(budget, values.into_iter(), row)
            }
        }
    }
}

fn word_value(atoms: &[Atom], word: u64) -> R<Value> {
    let rank = word & u64::from(u32::MAX);
    let atom = || atoms.get(rank as usize).cloned().ok_or_else(mismatch);
    match word >> 32 {
        1 if rank <= 1 => Ok(Value::Bool(rank != 0)),
        2 => Ok(Value::Str(atom()?)),
        3 => Ok(Value::Model(atom()?)),
        _ => {
            let n = i64::from_ne_bytes(word.to_ne_bytes());
            require(i32::try_from(n).is_ok())?;
            Ok(Value::Int(n))
        }
    }
}

/// A continued search verifies each row, not only the terminal witness
#[derive(Default)]
struct ContinueCursor {
    rows: usize,
    events: usize,
}

/// What a compiled search made of a successor TLC's replay of the failing step meets
enum RowStanding {
    /// It stood for no discovery before the row
    New,
    /// It repeated a discovery, whose key the replay of the row has checked
    CheckedRepeat,
    /// The search says it repeats this discovery, whose key is still to be checked
    Repeats(List<Value>),
}

/// Parent links were indexed on admission
pub(crate) struct WireReplay {
    integers: crate::IntegerPolicy,
    claim: Box<claim::ExitClaim>,
    expected: Stats,
    states: StateWords,
    lookups: Cell<Option<Lookups>>,
    continued: Option<ContinueCursor>,
    emitted: usize,
    cursor: Cursor,
    /// Only set at the actual failed key computation, never at a failed constraint
    view_failure: Option<RaisedKind>,
    verified: Cell<bool>,
}

pub(crate) fn mismatch() -> Fault {
    Fault::Internal("compiled evidence differs from the started interpreter".into())
}

fn require(ok: bool) -> R<()> {
    ok.then_some(()).ok_or_else(mismatch)
}

#[derive(Default)]
pub(crate) struct Cursor(Option<(u64, u64)>);

impl Cursor {
    pub(crate) fn advance(&mut self, split: u64) -> R<u64> {
        let n = match self.0 {
            Some((previous, next)) if previous == split => next,
            Some((previous, _)) if previous > split => return Err(mismatch()),
            _ => 0,
        };
        self.0 = Some((split, n.checked_add(1).ok_or_else(mismatch)?));
        Ok(n)
    }

    fn matches(&mut self, split: u64, o: &claim::Occurrence) -> R<bool> {
        let n = self.advance(split)?;
        Ok(split == u64::from(o.action) && n == o.emission)
    }
}

/// A claim whose execution contract matched before decoding any state
pub(crate) struct MatchedClaim(claim::ExitClaim);

impl MatchedClaim {
    pub(crate) fn admit(
        request: &claim::Request,
        model: Option<&dyn crate::PackedModel>,
        claim: claim::ExitClaim,
    ) -> Option<Self> {
        (claim.request() == request && model.is_none_or(|m| m.matches_slots(&claim)))
            .then_some(Self(claim))
    }

    pub(crate) fn claim(&self) -> &claim::ExitClaim {
        &self.0
    }
}

impl WireReplay {
    /// Every complete state `claim` carries that a replay reads, each once: the history's roots
    /// and emissions, Init's checked states, a lasso's nodes and a complete partial state
    pub(crate) fn claim_states(claim: &claim::ExitClaim) -> R<Vec<Vec<u64>>> {
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        let mut add = |words: &[u64]| {
            if seen.insert(words.to_vec()) {
                out.push(words.to_vec());
            }
        };
        let history = |h: &claim::History, add: &mut dyn FnMut(&[u64])| {
            for root in &h.roots {
                add(&root.state);
            }
            for row in &h.rows {
                for e in &row.emissions {
                    add(&e.candidate.state);
                    if let claim::Admission::Recalled { representative, .. } =
                        &e.candidate.admission
                    {
                        add(representative);
                    }
                }
            }
        };
        let partial = |p: &claim::PartialState, add: &mut dyn FnMut(&[u64])| {
            if let Some(words) = p.words.iter().copied().collect::<Option<Vec<u64>>>() {
                add(&words);
            }
        };
        match Terminal::of(claim.outcome())? {
            Terminal::Pass(None) => {}
            Terminal::Pass(Some(h)) => history(h, &mut add),
            Terminal::Init(i) => {
                for c in &i.checked {
                    add(&c.state);
                }
                if let claim::InitFault::Incomplete(p) = &i.failure {
                    partial(p, &mut add);
                }
            }
            Terminal::Expansion(e) => {
                history(&e.history, &mut add);
                match &e.failure {
                    claim::ExpansionFault::SuccessorUnassigned { state, .. } => {
                        partial(state, &mut add);
                    }
                    claim::ExpansionFault::Check(claim::SuccessorCheck::Unclassified {
                        later,
                        ..
                    }) => {
                        for next in later {
                            add(&next.state);
                            if let claim::Standing::Repeats { representative, .. } = &next.standing
                            {
                                add(representative);
                            }
                        }
                    }
                    claim::ExpansionFault::Deadlock
                    | claim::ExpansionFault::Next { .. }
                    | claim::ExpansionFault::Constraint { .. }
                    | claim::ExpansionFault::Check(_) => {}
                }
            }
            Terminal::TemporalNext(e) => history(&e.history, &mut add),
            Terminal::SafetyTemporal(e) => history(&e.history, &mut add),
            Terminal::Cycle(e) => {
                history(&e.history, &mut add);
                for node in &e.lasso.nodes {
                    add(&node.state);
                }
            }
        }
        Ok(out)
    }

    pub(crate) fn bind(
        MatchedClaim(claim): MatchedClaim,
        states: StateWords,
        integers: crate::IntegerPolicy,
        lookups: Lookups,
    ) -> R<BoundEvidence> {
        let (roots, widest_level) = claim.history_widths();
        let expected = match claim.unverified_totals() {
            ClosingTotals::Bfs(t) => Stats {
                init: Some(InitCount {
                    generated: t.initial,
                    distinct: roots,
                }),
                generated: t.generated,
                distinct: t.distinct,
                depth: t.diameter,
                queue: t.queue,
                widest_level,
                seconds: 0.,
            },
            ClosingTotals::Dfid(t) => dfid::stats(&claim, t)?,
            ClosingTotals::Unavailable => return Err(mismatch()),
        };
        let w = Self {
            integers,
            continued: matches!(claim.outcome(), claim::SearchExit::Continue(_))
                .then(ContinueCursor::default),
            claim: Box::new(claim),
            expected,
            states,
            lookups: Cell::new(None),
            emitted: 0,
            cursor: Cursor::default(),
            view_failure: None,
            verified: Cell::new(false),
        };
        let terminal = w.terminal()?;
        let history = match terminal {
            Terminal::Pass(h) => h,
            Terminal::Expansion(e) => Some(&e.history),
            Terminal::TemporalNext(e) => Some(&e.history),
            Terminal::SafetyTemporal(e) => Some(&e.history),
            Terminal::Cycle(e) => Some(&e.history),
            Terminal::Init(_) => None,
        };
        if let SeenInput::Supplied(seen) = &lookups.seen {
            require(seen.len() as u64 == w.expected.distinct)?;
            if let Some(h) = history {
                require(!h.complete() || w.claim.discoveries().count() == seen.len())?;
                for (_, discovery) in w.claim.discoveries() {
                    let candidate = discovery.candidate(h).ok_or_else(mismatch)?;
                    require(seen.contains(&w.decode(&candidate.state)?))?;
                }
            }
        }
        if let Terminal::Pass(history) = terminal
            && w.continued.is_none()
        {
            if let ClosingTotals::Bfs(t) = w.claim.unverified_totals() {
                require(t.finished())?;
            }
            let recorded = history.is_some();
            return Ok(BoundEvidence::Passed {
                stats: w.stats(),
                initial: w.expected.init.ok_or_else(mismatch)?.generated,
                lookups,
                graph: recorded.then(|| Box::new(w)),
            });
        }
        w.lookups.set(Some(lookups));
        Ok(BoundEvidence::Witness(Box::new(w)))
    }

    fn terminal(&self) -> R<Terminal<'_>> {
        Terminal::of(self.claim.outcome())
    }

    /// The coverage and state dump of the claimed search, from the history it was admitted
    /// with
    pub(crate) fn graph(
        &self,
        m: &Machine<'_>,
    ) -> R<(
        Option<crate::diag::CoverageReport>,
        Option<crate::diag::DumpReport>,
    )> {
        let Some(mut graph) = crate::diag::Graph::new(m)? else {
            return Ok((None, None));
        };
        let decode = |words: &[u64]| self.decode(words);
        match self.terminal()? {
            Terminal::Pass(Some(h)) => graph.replay(m, h, false, decode)?,
            Terminal::Expansion(e) => graph.replay(m, &e.history, true, decode)?,
            // TLC's liveness step follows a whole row, so the row it stops on counts in full
            Terminal::TemporalNext(e) => graph.replay(m, &e.history, false, decode)?,
            Terminal::SafetyTemporal(e) => graph.replay(m, &e.history, false, decode)?,
            Terminal::Cycle(e) => graph.replay(m, &e.history, false, decode)?,
            Terminal::Init(_) => {}
            Terminal::Pass(None) => {
                return Err(Fault::Internal(
                    "a compiled search that recorded no state graph".into(),
                ));
            }
        }
        graph.finish(m.prog, &self.expected)
    }

    fn stats(&self) -> Stats {
        self.expected.clone()
    }

    fn decode(&self, words: &[u64]) -> R<Vec<Value>> {
        self.states.decode(words)
    }

    fn history(&self) -> R<&claim::History> {
        match self.terminal()? {
            Terminal::Pass(Some(h)) => Ok(h),
            Terminal::Expansion(_) | Terminal::TemporalNext(_) => self.stopped_history(),
            Terminal::Pass(None)
            | Terminal::Init(_)
            | Terminal::SafetyTemporal(_)
            | Terminal::Cycle(_) => Err(mismatch()),
        }
    }

    /// The history of a search that stopped expanding the parent of its last row, whose
    /// discovery chain the witness follows before it runs that row again
    fn stopped_history(&self) -> R<&claim::History> {
        match self.terminal()? {
            Terminal::Expansion(e) => Ok(&e.history),
            Terminal::TemporalNext(e) => Ok(&e.history),
            Terminal::Pass(_)
            | Terminal::Init(_)
            | Terminal::SafetyTemporal(_)
            | Terminal::Cycle(_) => Err(mismatch()),
        }
    }

    fn events(&self) -> R<&[claim::Event]> {
        use claim::{ContinueExit, SearchExit::Continue};
        match self.claim.outcome() {
            Continue(ContinueExit::Finished { violations, .. }) => Ok(violations),
            Continue(ContinueExit::Interrupted { earlier, .. }) => Ok(earlier),
            _ => Err(mismatch()),
        }
    }

    fn violation(&mut self, index: usize, name: &str) -> R<()> {
        use claim::{Event, InitialCheck, Predicate, SuccessorCheck};
        let c = self.continued.as_ref().ok_or_else(mismatch)?;
        let at = self.emitted.checked_sub(1).ok_or_else(mismatch)? as u64;
        let which = match self.events()?.get(c.events) {
            Some(Event::Initial {
                ordinal,
                failure:
                    InitialCheck::Invariant {
                        which,
                        predicate: Predicate::Violated {},
                        ..
                    },
            }) if c.rows == 0 && *ordinal == at => which,
            Some(Event::Successor {
                row,
                emission,
                failure:
                    SuccessorCheck::Invariant {
                        which,
                        predicate: Predicate::Violated {},
                        ..
                    },
            }) if row.checked_add(1) == Some(c.rows as u64) && *emission == at => which,
            _ => return Err(mismatch()),
        };
        require(which.index as usize == index && which.name.as_str() == name)?;
        self.continued.as_mut().ok_or_else(mismatch)?.events += 1;
        Ok(())
    }

    fn row_len(&self, rows: usize) -> R<usize> {
        let h = self.history()?;
        Ok(if rows == 0 {
            h.roots.len()
        } else {
            h.rows.get(rows - 1).ok_or_else(mismatch)?.emissions.len()
        })
    }

    fn begin_row(&mut self, parent: u32) -> R<()> {
        let Some(c) = &self.continued else {
            return Ok(());
        };
        require(
            self.emitted == self.row_len(c.rows)?
                && self
                    .history()?
                    .rows
                    .get(c.rows)
                    .is_some_and(|r| r.parent == u64::from(parent)),
        )?;
        self.continued.as_mut().ok_or_else(mismatch)?.rows += 1;
        self.emitted = 0;
        self.cursor = Cursor::default();
        Ok(())
    }

    fn prior(&self) -> R<Option<(u64, List<Value>)>> {
        let history = self.stopped_history()?;
        let row = history.rows.last().ok_or_else(mismatch)?;
        let Some(emission) = row.emissions.get(self.emitted) else {
            return Err(mismatch());
        };
        let (discovery, prior) = match &emission.candidate.admission {
            &claim::Admission::Seen { discovery } => {
                let id = usize::try_from(discovery).map_err(|_| mismatch())?;
                let carried = self.claim.discovery(id).ok_or_else(mismatch)?;
                let candidate = carried.candidate(history).ok_or_else(mismatch)?;
                (discovery, &candidate.state)
            }
            claim::Admission::Recalled {
                discovery,
                representative,
            } => (*discovery, representative),
            claim::Admission::New
            | claim::Admission::Pruned
            | claim::Admission::BeforeInsertion => return Ok(None),
        };
        Ok(Some((discovery, self.decode(prior)?.into())))
    }

    /// What the search made of successor `at` of the failing row, for a diagnostic pass over
    /// that row. The witness holds only its own path, so most repeats are known only to the
    /// claim
    fn standing(&self, at: u64, t: &List<Value>) -> R<RowStanding> {
        use claim::{ExpansionFault, Standing, SuccessorCheck};
        let history = self.stopped_history()?;
        let row = history.rows.last().ok_or_else(mismatch)?;
        let at = usize::try_from(at).map_err(|_| mismatch())?;
        let same = |state: &[u64]| {
            if self.same_words(t.iter(), state)? {
                return Ok(());
            }
            Err(recovery(
                "a different successor during the call-stack replay",
            ))
        };
        if let Some(item) = row.emissions.get(at).filter(|_| at < self.emitted) {
            same(&item.candidate.state)?;
            return Ok(match item.candidate.admission.repeats() {
                Some(_) => RowStanding::CheckedRepeat,
                None => RowStanding::New,
            });
        }
        let later = match self.terminal()? {
            Terminal::Expansion(claim::ExpansionExit {
                failure: ExpansionFault::Check(SuccessorCheck::Unclassified { later, .. }),
                ..
            }) => at
                .checked_sub(row.emissions.len())
                .and_then(|at| later.get(at)),
            _ => None,
        };
        let Some(later) = later else {
            return Err(recovery("a successor past the compiled search's evidence"));
        };
        same(&later.state)?;
        match &later.standing {
            Standing::Repeats { representative, .. } => {
                Ok(RowStanding::Repeats(self.decode(representative)?.into()))
            }
            Standing::New {} => Ok(RowStanding::New),
            // the replay found that the constraints keep it
            Standing::Pruned {} => Err(mismatch()),
        }
    }

    fn candidate(
        &mut self,
        state: State<'_>,
        split: Option<u64>,
        admission: claim::Admission,
    ) -> R<()> {
        let expected = match (self.terminal()?, split) {
            (_, None)
                if self.continued.as_ref().is_some_and(|c| c.rows == 0)
                    && !matches!(self.terminal()?, Terminal::Init(_)) =>
            {
                self.history()?
                    .roots
                    .get(self.emitted)
                    .ok_or_else(mismatch)?
            }
            (Terminal::Init(i), None) => i.checked.get(self.emitted).ok_or_else(mismatch)?,
            (
                Terminal::Expansion(_) | Terminal::TemporalNext(_) | Terminal::Pass(Some(_)),
                Some(slot),
            ) => {
                let rows = &self.history()?.rows;
                let row = match &self.continued {
                    Some(c) => c.rows.checked_sub(1).and_then(|i| rows.get(i)),
                    None => rows.last(),
                }
                .ok_or_else(mismatch)?;
                let item = row.emissions.get(self.emitted).ok_or_else(mismatch)?;
                let mut cursor = Cursor(self.cursor.0);
                require(cursor.matches(slot, &item.occurrence)?)?;
                require(
                    self.same_words(state.values(), &item.candidate.state)?
                        && match item.candidate.admission.repeats() {
                            Some(of) => admission.repeats() == Some(of),
                            None => item.candidate.admission == admission,
                        },
                )?;
                self.cursor = cursor;
                self.emitted += 1;
                return Ok(());
            }
            _ => return Err(mismatch()),
        };
        require(
            expected.admission == admission && self.same_words(state.values(), &expected.state)?,
        )?;
        self.emitted += 1;
        Ok(())
    }

    fn failed_view(&mut self, state: State<'_>, split: Option<u64>, error: &Fault) -> R<()> {
        let (fault, site) = match self.terminal()? {
            Terminal::Init(i) => {
                let claim::InitFault::Check(claim::InitialCheck::View { fault }) = &i.failure
                else {
                    return Err(mismatch());
                };
                (*fault, 0)
            }
            Terminal::Expansion(e) => {
                let claim::ExpansionFault::Check(claim::SuccessorCheck::View { fault }) =
                    &e.failure
                else {
                    return Err(mismatch());
                };
                (*fault, warpspec_abi::GENERATED_SITE)
            }
            _ => return Err(mismatch()),
        };
        require(
            fault.site == site && Raised::of(error).and_then(Raised::claimed) == Some(fault.raised),
        )?;
        self.candidate(state, split, claim::Admission::BeforeInsertion)?;
        self.view_failure = Some(fault.raised);
        Ok(())
    }

    fn evidence(&self, s: &Search<'_, '_>) -> R<()> {
        self.evidence_at(s, crate::finalize::search_counts(s.m, &s.stats))
    }

    fn evidence_at(&self, s: &Search<'_, '_>, c: SearchCounts) -> R<()> {
        if let Some(cursor) = &self.continued {
            require(cursor.events == self.events()?.len())?;
            if !matches!(self.terminal()?, Terminal::Init(_)) {
                require(cursor.rows == self.history()?.rows.len())?;
            }
        }
        let len = match self.terminal()? {
            Terminal::Pass(Some(h)) => self.row_len(h.rows.len())?,
            Terminal::Init(e) => e.checked.len(),
            Terminal::Expansion(_) | Terminal::TemporalNext(_) => {
                let rows = &self.stopped_history()?.rows;
                rows.last().ok_or_else(mismatch)?.emissions.len()
            }
            Terminal::Pass(None) | Terminal::SafetyTemporal(_) | Terminal::Cycle(_) => {
                return Err(mismatch());
            }
        };
        let t = &self.expected;
        require(
            self.emitted == len
                && (
                    t.init.ok_or_else(mismatch)?.generated,
                    t.generated,
                    t.distinct,
                    t.queue,
                    t.depth,
                ) == (c.initial, c.generated, c.distinct, c.queue, c.diameter),
        )?;
        self.lookups.take().ok_or_else(mismatch)?.verify(s)
    }

    fn generation(&mut self, split: Option<u64>) -> R<()> {
        let Terminal::Expansion(e) = self.terminal()? else {
            return Err(mismatch());
        };
        let occurrence = match &e.failure {
            claim::ExpansionFault::Next { occurrence, .. }
            | claim::ExpansionFault::SuccessorUnassigned { occurrence, .. }
            | claim::ExpansionFault::Constraint { occurrence, .. } => occurrence.clone(),
            _ => return Err(mismatch()),
        };
        require(
            self.cursor
                .matches(split.ok_or_else(mismatch)?, &occurrence)?,
        )
    }

    fn failure(&self, s: &Search<'_, '_>, f: &Failure) -> R<()> {
        use claim::{ExpansionFault as X, InitFault, InitialCheck as I, SuccessorCheck as S};
        require(!self.verified.get())?;
        self.evidence(s)?;
        let (initial, expansion) = match self.terminal()? {
            Terminal::Init(i) => (Some(&i.failure), None),
            Terminal::Expansion(e) => (None, Some(&e.failure)),
            Terminal::TemporalNext(e) => {
                let Failure::Liveness { atom, error, .. } = f else {
                    return Err(mismatch());
                };
                require(raises(&e.raised.atom, e.raised.fault, atom, error))?;
                self.verified.set(true);
                return Ok(());
            }
            Terminal::Pass(_) | Terminal::SafetyTemporal(_) | Terminal::Cycle(_) => {
                return Err(mismatch());
            }
        };
        let check = |which: &claim::Check, k: usize, name: &str| {
            which.index as usize == k && which.name.as_str() == name
        };
        let predicate = |p: &claim::Predicate, raised: Option<Raised>| match (p, raised) {
            (claim::Predicate::Violated {}, None) => true,
            (claim::Predicate::Raised { fault }, Some(r)) => {
                fault.site == 0 && r.claimed() == Some(fault.raised)
            }
            // the model kept no class, so the replayed error supplies it
            (claim::Predicate::Unclassified {}, Some(r)) => r.claimed().is_some(),
            _ => false,
        };
        let matches = match (f, initial, expansion) {
            (Failure::Deadlock(_), _, Some(X::Deadlock)) => true,
            (
                Failure::Invariant(k, _, breach),
                Some(InitFault::Check(I::Invariant {
                    which,
                    predicate: p,
                    ..
                })),
                _,
            )
            | (
                Failure::Invariant(k, _, breach),
                _,
                Some(X::Check(S::Invariant {
                    which,
                    predicate: p,
                    ..
                })),
            ) => {
                check(which, *k, &s.props.invariants[*k].name)
                    && predicate(
                        p,
                        match breach {
                            Breach::False => None,
                            Breach::Error { raised, .. } => Some(*raised),
                        },
                    )
            }
            // the model kept no class, so the replayed error supplies it
            (
                Failure::Invariant(k, _, Breach::Error { raised, .. }),
                _,
                Some(X::Check(S::Unclassified { which, .. })),
            ) => check(which, *k, &s.props.invariants[*k].name) && raised.claimed().is_some(),
            (
                Failure::Property(PropertyKind::Initial, k, _)
                | Failure::InitPropertyError { k, .. },
                Some(InitFault::Check(I::Property {
                    which,
                    predicate: p,
                    ..
                })),
                _,
            ) => {
                check(which, *k, &s.props.init_props[*k].name)
                    && predicate(
                        p,
                        if let Failure::InitPropertyError { raised, .. } = f {
                            Some(*raised)
                        } else {
                            None
                        },
                    )
            }
            (
                Failure::Property(PropertyKind::Action, k, _)
                | Failure::ActionPropertyError { k, .. },
                _,
                Some(X::Check(S::ActionProperty {
                    which,
                    predicate: p,
                    ..
                })),
            ) => {
                check(which, *k, &s.props.action_props[*k].name)
                    && predicate(
                        p,
                        if let Failure::ActionPropertyError { raised, .. } = f {
                            Some(*raised)
                        } else {
                            None
                        },
                    )
            }
            (Failure::Next(b), _, Some(X::SuccessorUnassigned { state, .. })) => {
                b.cause == NextCause::Incomplete
                    && b.successor.as_ref().is_some_and(|(values, _)| {
                        self.partial_matches(values, state).unwrap_or(false)
                    })
            }
            (Failure::Next(b), _, Some(X::Check(S::View { fault }))) => {
                self.view_failure == Some(fault.raised)
                    && b.successor.is_none()
                    && b.raised() == fault.raised
            }
            (Failure::Next(b), _, Some(X::Next { fault, .. })) => {
                !b.cause.constraint()
                    && b.successor.is_none()
                    && match warpspec_abi::classify_site(fault.site) {
                        // a table entry names a check in the compiled code, where the error
                        // was met and not what it is
                        SiteRef::EvalError | SiteRef::Table(_) => b.cause != NextCause::Composed,
                        SiteRef::Composed => {
                            !matches!(b.cause, NextCause::Module | NextCause::Overflow)
                        }
                        SiteRef::Generated
                        | SiteRef::Incomplete
                        | SiteRef::Fork
                        | SiteRef::Truncated
                        | SiteRef::None => false,
                    }
                    && b.raised() == fault.raised
            }
            (
                Failure::Next(b),
                _,
                Some(X::Constraint {
                    constraint, fault, ..
                }),
            ) => {
                b.cause.pruner().map(Pruner::kind) == Some(*constraint)
                    && b.successor.is_some()
                    && b.raised() == fault.raised
            }
            _ => false,
        };
        require(matches)?;
        self.verified.set(true);
        Ok(())
    }

    /// The claimed error of a temporal predicate on initial state `ordinal`, which stops Init's
    /// first pass before the state's own checks
    fn initial_atom(&self, s: &Search<'_, '_>, error: &InitAtomError) -> R<()> {
        require(!self.verified.get())?;
        self.evidence(s)?;
        let Terminal::Init(claim::InitExit {
            failure: claim::InitFault::Check(claim::InitialCheck::Atom { which, fault }),
            ..
        }) = self.terminal()?
        else {
            return Err(mismatch());
        };
        require(raises(which, *fault, &error.atom, &error.error))?;
        self.verified.set(true);
        Ok(())
    }

    /// The temporal predicate `step` names, raising again on the claimed step of `from`, the
    /// parent of the search's last row
    fn raised_step<'p>(
        &self,
        m: &Machine<'p>,
        plan: &Plan<'p>,
        from: &List<Value>,
        step: &claim::RaisedStep,
    ) -> R<AtomFault> {
        let to = match &step.edge {
            claim::Edge::Stutter {} => from.clone(),
            claim::Edge::Real { occurrence } => {
                let rows = &self.stopped_history()?.rows;
                let emission = rows
                    .last()
                    .ok_or_else(mismatch)?
                    .emissions
                    .iter()
                    .find(|e| e.occurrence == *occurrence)
                    .ok_or_else(mismatch)?;
                self.decode(&emission.candidate.state)?.into()
            }
        };
        plan.raised(m, step.atom.name.as_str(), step.fault.raised, from, &to)?
            .ok_or_else(mismatch)
    }

    fn same_words<'a>(&self, values: impl Iterator<Item = &'a Value>, words: &[u64]) -> R<bool> {
        replay_matches(
            Budget::outside_eval(self.integers),
            values,
            &self.decode(words)?,
        )
    }

    fn partial_matches(&self, values: &[Option<Value>], state: &claim::PartialState) -> R<bool> {
        self.states
            .partial_matches(Budget::outside_eval(self.integers), values, state)
    }
}

/// Whether `error`, raised by the temporal predicate `atom`, is the claimed `fault` of `which`
fn raises(which: &claim::Check, fault: claim::Fault, atom: &str, error: &TlcError) -> bool {
    which.name.as_str() == atom
        && fault.site == 0
        && Raised::of(&error.to_fault()).and_then(Raised::claimed) == Some(fault.raised)
}

/// Replay can see a literal in insertion order before the search lists its members. An error
/// comparing them is no answer TLC gives, so it stops the replay as unsupported with the
/// comparison's own message rather than passing as a mismatch
pub(crate) fn replay_matches<'a>(
    budget: Budget<'_>,
    mut values: impl Iterator<Item = &'a Value>,
    decoded: &[Value],
) -> R<bool> {
    for expected in decoded {
        let Some(actual) = values.next() else {
            return Ok(false);
        };
        // the decoded value receives the comparison, which lists only its receiver in
        // place, and no order is normalized in place: the replayed value is a successor TLC
        // has not fingerprinted, whose constraints still read it as its step built it
        let same = if actual.needs_fingerprint_norm() {
            value::eq(expected, actual, budget.immutable_order()).map_err(|f| {
                Fault::unsupported(format!(
                    "compiled evidence cannot be compared with the started interpreter: {f}"
                ))
            })?
        } else {
            actual == expected
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(values.next().is_none())
}

/// The part of the discovery chain before the failing expansion
struct Stem {
    ordinal: usize,
    states: Vec<Vec<Value>>,
    edges: Vec<claim::Occurrence>,
}

/// A matched occurrence, with the values TLC kept after fingerprinting
struct WitnessState {
    values: List<Value>,
    key: StateKey,
}

impl WireReplay {
    fn stem(&self) -> R<Stem> {
        let h = self.stopped_history()?;
        let mut row = h.rows.len().checked_sub(1).ok_or_else(mismatch)?;
        let mut states = Vec::new();
        let mut edges = Vec::new();
        let ordinal = loop {
            // iterative deepening can expand a discovery in several rows
            let id = usize::try_from(h.rows.get(row).ok_or_else(mismatch)?.parent)
                .map_err(|_| mismatch())?;
            match self.claim.discovery(id).ok_or_else(mismatch)? {
                claim::Discovery::Root(i) => {
                    states.push(self.decode(&h.roots[i].state)?);
                    break i;
                }
                claim::Discovery::Successor {
                    row: parent,
                    emission,
                } => {
                    let step = &h.rows[parent].emissions[emission];
                    states.push(self.decode(&step.candidate.state)?);
                    edges.push(step.occurrence.clone());
                    row = parent;
                }
            }
        };
        states.reverse();
        edges.reverse();
        Ok(Stem {
            ordinal,
            states,
            edges,
        })
    }

    fn cycle<'p>(
        &self,
        s: &Search<'_, 'p>,
        plan: &Plan<'p>,
        exit: &claim::LassoExit,
    ) -> R<(Verdict, LassoStates)> {
        use warpspec_tableau::product::{Literal, Site};
        let l = &exit.lasso;
        let check = plan
            .checks
            .get(l.property.index as usize)
            .ok_or_else(mismatch)?;
        let t = &check.tableau;
        require(
            exit.status == claim::TemporalStatus::Complete
                && matches!(self.claim.unverified_totals(),ClosingTotals::Bfs(t) if t.finished())
                && l.property.name.as_str() == check.property
                && exit.history.roots[l.initial as usize].admission == claim::Admission::New,
        )?;
        let close = usize::try_from(l.close_to).map_err(|_| mismatch())?;
        let mut ids = HashMap::new();
        let mut expected = Vec::new();
        let mut walk = Vec::new();
        for node in &l.nodes {
            let state = self.decode(&node.state)?;
            let id = node_id(expected.len())?;
            walk.push(*ids.entry(node.state.as_slice()).or_insert_with(|| {
                expected.push(state);
                id
            }));
        }
        require(expected.len() as u64 <= self.expected.distinct)?;
        let root = s.witness_root(l.initial as usize, expected.first().ok_or_else(mismatch)?)?;
        let mut states = vec![root.values];
        let mut labels = HashMap::new();
        let mut cycle = Vec::new();
        let atoms = plan
            .tableau_atoms
            .iter()
            .chain(&plan.source_atoms)
            .copied()
            .collect::<Vec<_>>();
        let bit = |bits: &[u64], k: usize| bits[k / 64] & (1 << (k % 64)) != 0;
        for (i, node) in l.nodes.iter().enumerate() {
            let next = if i + 1 == walk.len() { close } else { i + 1 };
            let (a, b) = (walk[i], walk[next]);
            match &node.edge {
                claim::Edge::Stutter {} => require(a == b)?,
                claim::Edge::Real { occurrence } => {
                    let (label, target) = s.witness_edge(
                        &states[a as usize],
                        &expected[b as usize],
                        occurrence,
                        i as u64 + 1,
                    )?;
                    // a closing edge must not replace the first occurrence of an equal state
                    if b as usize == states.len() {
                        states.push(target.values);
                    }
                    labels.entry((a, b)).or_insert(label);
                }
            }
            let (from, to) = (&states[a as usize], &states[b as usize]);
            let q = t.nodes.get(node.tableau as usize).ok_or_else(mismatch)?;
            require((i != 0 || q.init) && q.succ.contains(&(l.nodes[next].tableau as usize)))?;
            let state = Recorder::eval_state_atoms(s.m, plan, &atoms, from)?;
            let step = Recorder::eval_step_bits(s.m, plan, from, to)?;
            for &raw in &q.lits {
                let lit = Literal::decode(raw);
                require(lit.holds(|k| match lit.site(false, |_| false) {
                    Site::State | Site::Reached => bit(&state, k as usize),
                    Site::Step => bit(&step, k as usize),
                }))?;
            }
            if i >= close {
                cycle.push((state, step));
            }
        }
        for fair in &plan.fair {
            let taken = cycle.iter().any(|(_, e)| bit(e, fair.step));
            let mut enabled = cycle.iter().map(|(state, _)| bit(state, fair.enabled));
            require(
                taken
                    || !(if fair.strong {
                        enabled.any(|v| v)
                    } else {
                        enabled.all(|v| v)
                    }),
            )?;
        }
        match &l.acceptance {
            claim::Acceptance::Unconditional {} => require(t.accept.is_empty())?,
            claim::Acceptance::Sets { witnesses } => {
                require(witnesses.len() == t.accept.len())?;
                for (&i, set) in witnesses.iter().zip(&t.accept) {
                    require(
                        i >= l.close_to && set.contains(&(l.nodes[i as usize].tableau as usize)),
                    )?;
                }
            }
        }
        self.lookups.take().ok_or_else(mismatch)?.verify(s)?;
        // TLC's recovery of the lasso runs Init, Next and the PROPERTIES again, none of which a
        // claim repeats
        s.exec
            .unwalked_recovery()
            .map_err(|r| Fault::unsupported(r.to_string()))?;
        let mut cycle = walk.split_off(close);
        live::normalize_walk(&mut walk, &mut cycle);
        let stem = walk.len();
        walk.extend(cycle);
        if s.prog.plan.view.is_none() {
            plan.attribute(s.m, &states, &walk, stem)?;
        }
        let property = check.property.clone();
        let (lasso, behavior) = live::render_walk(s.m, &property, &states, &walk, stem, |a, b| {
            labels.get(&(a, b))
        })?;
        Ok((Verdict::LivenessViolated { property, lasso }, behavior))
    }
}

impl Search<'_, '_> {
    fn install_counts(&self) {
        self.m.distinct.set(Some(self.stats.distinct));
        self.m.diameter.set(Some(self.stats.depth));
    }

    // decoded values establish equality, but only the matched emission retains TLC's form
    fn witness_state(&self, t: Succ<'_>, level: u64) -> R<WitnessState> {
        let mut key = self.derived_key(State::Held(t), level)?;
        let values = key.state.take().unwrap_or_else(|| t.to_list());
        Ok(WitnessState { values, key })
    }

    fn witness_root(&self, ordinal: usize, want: &[Value]) -> R<WitnessState> {
        let mut next = vec![None; want.len()];
        let mut found = None;
        let mut pos = 0;
        let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| {
            if pos == ordinal {
                require(replay_matches(
                    Budget::outside_eval(self.prog.integers),
                    t.iter(),
                    want,
                )?)?;
                require(matches!(
                    self.in_model(None, t.st(), 1, &Known::NONE)?,
                    InModel::Kept
                ))?;
                found = Some(self.witness_state(t, 1)?);
                return Ok(false);
            }
            pos += 1;
            Ok(true)
        };
        self.m.level.set(0);
        enumerate_init(
            self.m,
            self.init,
            &mut next,
            &mut Sink::new(&mut emit),
            None,
        )
        .map_err(|_| mismatch())?;
        let state = found.ok_or_else(mismatch)?;
        let t = St::Full(&state.values);
        require(self.invariants(t, 1)?.is_none() && self.init_properties(t)?.is_none())?;
        Ok(state)
    }

    fn witness_edge(
        &self,
        from: &[Value],
        want: &[Value],
        occurrence: &claim::Occurrence,
        level: u64,
    ) -> R<(Label, WitnessState)> {
        let mut next = vec![None; from.len()];
        let mut cursor = Cursor::default();
        let mut found = None;
        let mut emit = |t: Succ<'_>, act: &crate::action::Act, known: &Known| {
            if !cursor.matches(act.split(), occurrence)? {
                return Ok(true);
            }
            require(replay_matches(
                Budget::outside_eval(self.prog.integers),
                t.iter(),
                want,
            )?)?;
            require(matches!(
                self.in_model(Some(from), t.st(), level + 1, known)?,
                InModel::Kept
            ))?;
            let state = self.witness_state(t, level + 1)?;
            let kept = St::Full(&state.values);
            require(
                self.invariants(kept, level + 1)?.is_none()
                    && self.action_properties(from, kept, level)?.is_none(),
            )?;
            found = Some((act.label(), state));
            Ok(false)
        };
        self.m.level.set(level);
        enumerate_named(self.m, from, &mut next, &mut Sink::new(&mut emit))
            .map_err(|_| mismatch())?;
        found.ok_or_else(mismatch)
    }

    fn witness_expansion(&mut self, stem: Stem) -> R<(Verdict, Option<Trace>)> {
        let mut parent = None;
        for (i, expected) in stem.states.into_iter().enumerate() {
            let (label, state) = if let Some(id) = parent {
                let from = &self.nodes[id as usize].state;
                let occurrence = stem.edges.get(i - 1).ok_or_else(mismatch)?;
                let (label, state) = self.witness_edge(from, &expected, occurrence, i as u64)?;
                (Some(label), state)
            } else {
                (None, self.witness_root(stem.ordinal, &expected)?)
            };
            parent = Some(self.witness_node(state, parent.zip(label))?);
        }
        let id = parent.ok_or_else(mismatch)?;
        let depth = self.nodes[id as usize].level;
        self.stats.generated = depth;
        *self.m.init_regs.borrow_mut() = Some(self.m.regs.borrow().clone());
        if let Some(w) = self.replay.as_deref()
            && let claim::Search::Dfid { bound, .. } = w.claim.request().search
        {
            return self
                .dfid_parent(id, depth, depth + 1 < bound.get())?
                .ok_or_else(mismatch);
        }
        self.expand_parent_seq(
            0,
            1,
            id,
            depth,
            &mut vec![None; self.prog.hir.vars.len()],
            &mut BudgetedVec::new(),
        )?
        .ok_or_else(mismatch)
    }
}

/// The path of a finite temporal counterexample, over the witness's own nodes
struct FinitePath {
    property: String,
    nodes: Vec<u32>,
    /// The action of each step
    actions: Vec<Label>,
}

impl Search<'_, '_> {
    /// The claimed finite counterexample to a temporal PROPERTY, checked step by step against
    /// Init, Next and the tableau of its safety part
    fn witness_safety(&mut self) -> R<(Verdict, Option<Trace>)> {
        let w = self.replay.take().ok_or_else(mismatch)?;
        let path = self.finite_path(&w);
        self.replay = Some(w);
        let path = path?;
        self.m.effects.set(Effects::Run);
        self.safety_temporal(path.property, &path.nodes, Some(&path.actions))
    }

    fn finite_path(&mut self, w: &WireReplay) -> R<FinitePath> {
        let Terminal::SafetyTemporal(exit) = w.terminal()? else {
            return Err(mismatch());
        };
        // the live step reaches the sink through concrete successors, which a graph of views
        // does not keep
        require(self.prog.plan.view.is_none())?;
        let ordinal = usize::try_from(exit.path.initial.ordinal).map_err(|_| mismatch())?;
        let root = self.witness_root(ordinal, &w.decode(&exit.path.initial.state)?)?;
        let mut ids = HashMap::new();
        let mut nodes = Vec::with_capacity(exit.path.steps.len() + 1);
        let mut actions = Vec::with_capacity(exit.path.steps.len());
        let id = self.witness_node(root, None)?;
        ids.insert(exit.path.initial.state.as_slice(), id);
        nodes.push(id);
        for (i, step) in exit.path.steps.iter().enumerate() {
            let from = nodes[i];
            let (label, state) = self.witness_edge(
                &self.nodes[from as usize].state,
                &w.decode(&step.state)?,
                &step.occurrence,
                i as u64 + 1,
            )?;
            let id = match ids.entry(step.state.as_slice()) {
                std::collections::hash_map::Entry::Occupied(known) => *known.get(),
                std::collections::hash_map::Entry::Vacant(new) => {
                    *new.insert(self.witness_node(state, Some((from, label.clone())))?)
                }
            };
            nodes.push(id);
            actions.push(label);
        }
        let plan = &self.live.as_ref().ok_or_else(mismatch)?.plan;
        let index = exit.property.index as usize;
        let check = plan.checks.get(index).ok_or_else(mismatch)?;
        require(exit.property.name.as_str() == check.property)?;
        let states: Vec<&[Value]> = nodes
            .iter()
            .map(|&id| &*self.nodes[id as usize].state)
            .collect();
        require(plan.ends_badly(self.m, index, &states))?;
        // TLC names the first safety part of the solution that met the violation
        let property = plan
            .schedule
            .solutions
            .iter()
            .find(|s| s.safety_checks.contains(&index))
            .and_then(|s| plan.checks.get(*s.safety_checks.first()?))
            .ok_or_else(mismatch)?
            .property
            .clone();
        self.stats = w.stats();
        self.install_counts();
        *self.m.init_regs.borrow_mut() = Some(self.m.regs.borrow().clone());
        w.lookups.take().ok_or_else(mismatch)?.verify(self)?;
        w.verified.set(true);
        Ok(FinitePath {
            property,
            nodes,
            actions,
        })
    }

    /// Keeps a new state of a witness, found from `parent` by its action
    fn witness_node(&mut self, state: WitnessState, parent: Option<(u32, Label)>) -> R<u32> {
        let level = parent
            .as_ref()
            .map_or(1, |(id, _)| self.nodes[*id as usize].level + 1);
        let (parent, action) = parent.unzip();
        self.room(None)?;
        match self.admit(
            State::Built(&state.values),
            state.key,
            parent,
            || action,
            level,
        )? {
            Admitted::New(id) => Ok(id),
            Admitted::Seen(_) => Err(mismatch()),
        }
    }
}

struct Search<'m, 'p> {
    /// Random stream at the start of Init, before any state expansion reseeds it
    init_rng: u64,
    m: &'m Machine<'p>,
    prog: &'p Program,
    props: &'m ResolvedProps<'p>,
    /// The initial predicate
    init: &'p Expr,
    nodes: BudgetedVec<Node>,
    seen: Seen,
    pool: Pool,
    perms: Vec<HashMap<Atom, Value>>,
    stats: Stats,
    limits: Limits,
    start: Instant,
    /// The limit the search passed
    limit: Option<String>,
    /// Whether the search kept as many states as `--slots` allows and met another, and
    /// stopped on it
    full: bool,
    /// Whether the search kept a distinct state past the `--slots` bound, which it checks as
    /// TLC does to the level's end before it stops with `table full` ([`OnFull::EndOfLevel`])
    past_slots: bool,
    /// States kept since the memory the process holds was last read
    since_measured: u32,
    /// The state graph the liveness checks search, recorded when the program has any
    live: Option<Recorder<'p>>,
    /// Why the search records no graph to run TLC's liveness step on, though it checks
    /// temporal PROPERTIES
    unrecorded: Option<Unrecorded<'p>>,
    /// What each phase of the check may do
    exec: crate::uses::ExecutionPlan,
    /// What the search checks
    checks: Checks,
    /// State dump and per-action coverage (`--dump-dot`, `--dump-states`, `--coverage`)
    graph: Option<crate::diag::Graph>,
    /// Failure collector (`--continue`)
    cont: Option<crate::diag::ContinueTracker>,
    /// What a run that finalizes in the interpreter keeps of the trace
    finalizing: Option<Finalizing>,
    replay: Option<Box<WireReplay>>,
    dfid: Option<warpspec_abi::dfid::Traversal<()>>,
}

/// How far the original machine may search
pub(crate) enum SearchInput<T> {
    Full,
    Dfid(std::num::NonZeroU32),
    /// Check Init in order, then stop at the boundary the selected backend cannot cross
    InitialOnly(String),
    Compiled(T),
}

/// Trace finalization and raw rows to verify before ALIAS
pub(crate) struct TraceRequest {
    pub finalizing: Option<Finalizing>,
    pub input: SearchInput<Box<WireReplay>>,
}

/// Who makes TLC's liveness step where the search records no graph for it
enum Unrecorded<'p> {
    /// A second search over every state checks the temporal PROPERTIES (a SYMMETRY without
    /// VIEW)
    Symmetry,
    /// The compiled search a witness replays made it, over the graph only it recorded
    Claimed(Box<Plan<'p>>),
}

struct CompletedDisplay {
    before: usize,
    finalized: Finalized,
    labels: BTreeMap<usize, Label>,
}

#[derive(Default)]
struct RecoveryNotes {
    raised: Option<TlcError>,
    labels: BTreeMap<usize, Label>,
}

pub(crate) struct Finalizing {
    finalizers: Finalizers,
    done: RefCell<Option<CompletedDisplay>>,
    interrupted: Cell<Option<PrintedPrefix>>,
}

/// The exact prefix TLC printed before an error evaluating the last step again ended its walk
#[derive(Clone, Copy)]
struct PrintedPrefix {
    path: usize,
    shown: usize,
}

impl Finalizing {
    /// Finalizing the first trace with `finalizers`
    pub(crate) fn new(finalizers: Finalizers) -> Self {
        Finalizing {
            finalizers,
            done: RefCell::new(None),
            interrupted: Cell::new(None),
        }
    }
}

/// What a run that finalizes in the interpreter left its finalizers once the search ended
pub(crate) enum Ending {
    /// The finalizers ran on the failure the search printed
    Failure(Finalized),
    /// A temporal property's lasso, which TLC's liveness checker prints once the search is
    /// done
    Lasso(LassoStates),
    /// The search printed no trace
    NoTrace { initial: u64 },
}

/// What a search checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Checks {
    /// What the cfg asks: the invariants, deadlock and every PROPERTY, the temporal ones over
    /// the graph `live` records
    All,
    /// Only the temporal PROPERTIES, over every state of a spec whose SYMMETRY a search by
    /// orbits has checked the rest under. TLC never meets the states of an orbit that do not
    /// stand for it, so whatever fails on one is not TLC's to report, and the search declines
    Temporal,
}

/// The id of the node at `index` of the search's nodes, refused past what a `u32` numbers
/// rather than wrapped onto a node already kept
fn node_id(index: usize) -> R<u32> {
    u32::try_from(index).map_err(|_| {
        Fault::unsupported(format!(
            "more than {} distinct states, past the interpreter's node ids",
            u64::from(u32::MAX) + 1
        ))
    })
}

/// Checks `prog` on a thread whose stack is `stack` bytes deep, giving up past `limits`
pub(crate) fn run<'p, F: FnMut(Progress)>(
    prog: &'p Program,
    authority: crate::capability::Authority<'p>,
    limits: Limits,
    stack: usize,
    progress: impl FnOnce(&[Vec<String>], Option<&UnderSymmetry>) -> F,
) -> Result<Report, Stop> {
    let cutoff = Cutoff {
        deadline: Cell::new(limits.max_elapsed.map(|d| Instant::now() + d)),
        cancel: limits.cancel.clone(),
    };
    let m = Machine::with_limits(prog, authority, cutoff, limits.memory, stack);
    let mut notes = prog.notes.clone();
    let r = run_with(&m, prog, limits.clone(), &mut notes, progress);
    conclude(&m, prog, &limits, notes, r).map(|(mut report, finalized)| {
        report.finalized = finalized;
        report
    })
}

/// The report of a check on `m` that ended with `r`, the search's findings and what followed
/// them, once nothing after can stop it
pub(crate) fn conclude<T>(
    m: &Machine<'_>,
    prog: &Program,
    limits: &Limits,
    notes: Vec<String>,
    r: Result<(Found, T), Stop>,
) -> Result<(Report, T), Stop> {
    let ((verdict, stats, trace, under_symmetry, coverage, dump), after) =
        settle_result(m, limits, r)?;
    // the finalizers' writes follow the trace TLC printed, once each
    let searched = m
        .pending_writes
        .borrow()
        .iter()
        .any(crate::java::PendingWrite::by_search);
    if searched && !matches!(verdict, Verdict::Passed) {
        return Err(after_startup(
            m,
            Stop::Unsupported("runtime file writes with a trace that TLC may reconstruct".into()),
        ));
    }
    let regs = m
        .regs
        .borrow()
        .iter()
        .filter_map(|(k, v)| match k {
            crate::eval::Register::Index(id) => {
                let mut s = String::new();
                v.write_tla(&mut s);
                Some((*id, s))
            }
            crate::eval::Register::Named(_) => None,
        })
        .collect();
    let report = Report {
        messages: m.messages.take(),
        pending_writes: m.prepare_writes().map_err(|f| after_startup(m, stop(f)))?,
        verdict,
        stats,
        trace,
        startup_prints: m.startup_prints(),
        init_end: m.init_end.get(),
        prints: m.prints.take(),
        notes,
        changed_world: m.changed_world.get(),
        under_symmetry,
        draws: m.draws.get(),
        init_diagnostic: m.init_diagnostic.take(),
        liveness_prints: m.liveness_prints.take(),
        replay_inputs: m.take_replay_inputs(),
        coverage,
        dump,
        possible: prog.possible.then(|| possible_registers(m)),
        regs,
        finalized: None,
    };
    Ok((report, after))
}

/// Keep only the committed startup prefix. Capacity stops with a full table own their output
pub(crate) fn after_startup(m: &Machine<'_>, e: Stop) -> Stop {
    let n = m.startup_prints();
    let messages = m.messages.borrow();
    if (n == 0 && messages.constant_invariants.is_empty())
        || matches!(e, Stop::TableFull(_) | Stop::Startup { .. })
        || matches!(m.authority, crate::capability::Authority::NoEffects(_))
    {
        return e;
    }
    Stop::Startup {
        stop: Box::new(e),
        prints: m.prints.borrow()[..n].to_vec(),
        warned: messages.constant_invariants.clone(),
    }
}

/// Normalize resource failures before attaching any output, for every execution mode
pub(crate) fn settle_result<T>(
    m: &Machine<'_>,
    limits: &Limits,
    result: Result<T, Stop>,
) -> Result<T, Stop> {
    if let Some(why) = m.memory.stopped()
        && !matches!(result, Err(Stop::TableFull(_) | Stop::Fault(_)))
    {
        return Err(after_startup(m, Stop::Memory(why)));
    }
    result.map_err(|e| {
        let reason = match e {
            Stop::Unsupported(_) | Stop::MaybeEval(_) if m.expired() => {
                Stop::Limit(limits.passed())
            }
            Stop::MaybeEval(why) if m.draws.get() != Draws::None => Stop::Unsupported(why),
            e => e,
        };
        after_startup(m, reason)
    })
}

/// `_POSSIBLE`'s register as `m`'s search left it, and as Init's states did, which a search
/// that stopped before it was done with them left as it is
fn possible_registers(m: &Machine<'_>) -> PossibleRegisters {
    let key = crate::eval::Register::Named(m.prog.interner.atom(POSSIBLE_REGISTER));
    let budget = m.budget();
    let extract = |regs: &HashMap<crate::eval::Register, Value>| -> Result<Option<BTreeMap<String, u64>>, ()> {
        let Some(v) = regs.get(&key) else {
            return Ok(None);
        };
        let Some(entries) = v.graph(budget).ok().flatten() else {
            return Err(());
        };
        let mut counts = BTreeMap::new();
        for (k, val) in entries {
            let (Value::Str(name), Value::Int(n)) = (k, val) else {
                return Err(());
            };
            let Ok(n) = u64::try_from(n) else {
                return Err(());
            };
            counts.insert(name.as_str().to_string(), n);
        }
        Ok(Some(counts))
    };
    let Ok(explorer) = extract(&m.regs.borrow()) else {
        return PossibleRegisters::Foreign;
    };
    let idle = match &*m.init_regs.borrow() {
        Some(regs) => match extract(regs) {
            Ok(m) => m,
            Err(()) => return PossibleRegisters::Foreign,
        },
        None => explorer.clone(),
    };
    PossibleRegisters::Counts { explorer, idle }
}

pub(crate) type Found = (
    Verdict,
    Stats,
    Option<Trace>,
    Option<UnderSymmetry>,
    Option<crate::diag::CoverageReport>,
    Option<crate::diag::DumpReport>,
);

/// Keep operational failures distinct when an evaluation cannot supply a verdict
pub(crate) fn stop_without_verdict(f: Fault) -> Stop {
    if f.is_refusal() {
        stop(f)
    } else {
        Stop::Unsupported(f.message().to_string())
    }
}

/// An error outside the search's own handling: one the interpreter cannot rank as TLC does
pub(crate) fn stop(f: Fault) -> Stop {
    match f {
        Fault::Internal(w) => Stop::Fault(w),
        Fault::MaybeEval(w) => Stop::MaybeEval(w),
        Fault::EffectRequired => Stop::Unsupported(f.to_string()),
        Fault::Unsupported(w) => Stop::Unsupported(w),
        Fault::Eval(w)
        | Fault::Method(w)
        | Fault::Sourced(w)
        | Fault::Undefined(w)
        | Fault::Module(w)
        | Fault::Arithmetic(_, w)
        | Fault::EmptySequence(w)
        | Fault::Overflow(w)
        | Fault::Assert(w) => Stop::MaybeEval(format!("an evaluation error outside a state: {w}")),
    }
}

fn run_with<'a, F: FnMut(Progress)>(
    m: &Machine<'a>,
    prog: &'a Program,
    limits: Limits,
    notes: &mut Vec<String>,
    progress: impl FnOnce(&[Vec<String>], Option<&UnderSymmetry>) -> F,
) -> Result<(Found, Option<Finalized>), Stop> {
    let start = Instant::now();
    let finalizers = match prog.finalizes {
        true => Finalizers::of(prog),
        false => None,
    };
    let failed = |verdict, under_symmetry| {
        let finalized = finalizers.as_ref().map(|f| Finalized::nothing(f.not_run()));
        Ok((
            (
                verdict,
                Stats::default(),
                None,
                under_symmetry,
                None,
                crate::diag::empty_dump(prog, &m.authority).map_err(stop)?,
            ),
            finalized,
        ))
    };
    let started = match run_startup(m, notes)? {
        Begun::Searching(started) => *started,
        Begun::Settled {
            verdict,
            under_symmetry,
        } => return failed(verdict, under_symmetry),
    };
    let finalizing = finalizers.map(Finalizing::new);
    let (found, ending) = run_started(
        m,
        prog,
        started,
        limits,
        start,
        progress,
        TraceRequest {
            finalizing,
            input: SearchInput::Full,
        },
    )?;
    let finalized = ending
        .map(|ending| finish_search(m, &found.0, &found.1, ending))
        .transpose()?;
    Ok((found, finalized))
}

/// The search that follows a startup that left it `started`, timed from `start`, when the
/// check began, with the trace `finalizing` asks it to keep
pub(crate) fn run_started<'a, F: FnMut(Progress)>(
    m: &Machine<'a>,
    prog: &'a Program,
    started: Started<'a>,
    limits: Limits,
    start: Instant,
    progress: impl FnOnce(&[Vec<String>], Option<&UnderSymmetry>) -> F,
    request: TraceRequest,
) -> Result<(Found, Option<Ending>), Stop> {
    // the interpreter cannot merge a continued violation list and a temporal verdict
    // a bound temporal witness has already excluded earlier violations
    let (replay, decline, dfid) = match request.input {
        SearchInput::Full => (None, None, None),
        SearchInput::Dfid(n) => (
            None,
            None,
            Some(warpspec_abi::dfid::Traversal::new(n.get().into())),
        ),
        SearchInput::InitialOnly(why) => (None, Some(why), None),
        SearchInput::Compiled(w) => (Some(w), None, None),
    };
    if replay.is_none() && prog.continue_search.is_some() && started.plan.is_some() {
        return Err(Stop::Unsupported(
            "--continue does not check temporal liveness PROPERTIES; rerun with --skip-liveness"
                .into(),
        ));
    }
    let Started {
        init,
        props,
        plan,
        exec,
        under_symmetry,
        perms,
    } = started;
    use warpspec_abi::check_order::TemporalGraph;
    let (live, unreduced) = match plan {
        None => (None, None),
        Some(p) => {
            match TemporalGraph::select(!perms.is_empty(), prog.plan.view.is_some())
                .map_err(|why| Stop::Unsupported(why.into()))?
            {
                TemporalGraph::Direct => (
                    Some(Recorder::new(
                        p,
                        prog.plan.view.is_some(),
                        exec.counters.clone(),
                    )),
                    None,
                ),
                TemporalGraph::FullStates => (None, Some(p)),
            }
        }
    };
    let cont = prog.continue_search.map(crate::diag::ContinueTracker::new);
    // a claim's own history gives the graph, which its last expansion alone cannot
    let graph = match &replay {
        None => crate::diag::Graph::new(m).map_err(stop)?,
        Some(_) => None,
    };
    // what TLC computes once at startup is done; what follows it computes for each state
    m.enter_stage(crate::eval::Stage::Search);
    m.distinct.set(Some(0));
    let mut s = Search {
        init_rng: m.rng_state(),
        m,
        prog,
        props: &props,
        init,
        nodes: BudgetedVec::new(),
        seen: Seen::default(),
        pool: Pool::default(),
        perms,
        stats: Stats::default(),
        limits: limits.clone(),
        start,
        limit: None,
        full: false,
        past_slots: false,
        since_measured: 0,
        live,
        unrecorded: unreduced.is_some().then_some(Unrecorded::Symmetry),
        exec: exec.clone(),
        checks: Checks::All,
        graph,
        cont,
        finalizing: request.finalizing,
        replay,
        dfid,
    };
    if s.replay.is_some() {
        // verification cannot publish a search effect
        m.effects.set(Effects::Deferred(Deferral::Verification));
    }
    let mut publish = progress(&m.prints.borrow(), under_symmetry.as_ref());
    let r = match s.replay.as_deref() {
        None => match decline {
            Some(why) => s.initial_failure(&mut publish, Fault::unsupported(why)),
            None => s.search(&mut publish),
        },
        Some(w) if matches!(w.terminal(), Ok(Terminal::Cycle(_))) => {
            let Terminal::Cycle(exit) = w.terminal().map_err(stop)? else {
                unreachable!();
            };
            if w.continued.is_some() {
                require(w.events().map_err(stop)?.is_empty()).map_err(stop)?;
            }
            let plan = &s.live.as_ref().ok_or_else(|| stop(mismatch()))?.plan;
            s.stats = w.stats();
            let (verdict, states) = w.cycle(&s, plan, exit).map_err(stop)?;
            s.install_counts();
            m.effects.set(Effects::Run);
            s.stats.seconds = start.elapsed().as_secs_f64();
            return Ok((
                (verdict, s.stats, None, under_symmetry, None, None),
                s.finalizing.map(|_| Ending::Lasso(states)),
            ));
        }
        Some(w) if w.continued.is_some() => s.search(&mut publish),
        Some(w) => {
            // the graph limit bounds exploration, not the supplied witness
            s.limits.max_distinct = None;
            match w.terminal().map_err(stop)? {
                Terminal::Expansion(_) | Terminal::TemporalNext(_) => {
                    let stem = w.stem().map_err(stop)?;
                    // the witness holds one path of the graph TLC's liveness step runs over
                    if let Some(g) = s.live.take()
                        && !g.plan.is_vacuous()
                    {
                        s.unrecorded = Some(Unrecorded::Claimed(Box::new(g.plan)));
                    }
                    s.witness_expansion(stem)
                }
                Terminal::SafetyTemporal(_) => s.witness_safety(),
                Terminal::Init(_) => s.initial_failure(&mut publish, mismatch()),
                Terminal::Pass(_) | Terminal::Cycle(_) => return Err(stop(mismatch())),
            }
        }
    };
    // a full table stops the search as the compiled checker's does, which keeps what it
    // printed before then
    if s.full {
        if s.replay.is_some() {
            return Err(stop(mismatch()));
        }
        let startup = m.startup_prints();
        return Err(Stop::TableFull(Printed {
            prints: m.prints.take(),
            startup,
        }));
    }
    // `run` reports a stop short of the memory the search may hold
    if let Some(why) = s.limit.take() {
        s.stats.seconds = start.elapsed().as_secs_f64();
        return Err(Stop::Limit(why));
    }
    let (mut verdict, trace) = r.map_err(stop)?;
    if prog.plan.alias.is_some()
        && let Some(actions) = m.actions.get()
    {
        let mut messages = m.messages.borrow_mut();
        for action in actions {
            let at = prog
                .locations
                .get(&action.predicate().0.id())
                .map(crate::load::SpecLoc::location);
            messages
                .diagnostic_actions
                .entry(action.act.name.to_string())
                .and_modify(|previous| {
                    if *previous != at {
                        *previous = None
                    }
                })
                .or_insert(at);
        }
    } else if (matches!(
        trace.as_ref().and_then(Trace::failure),
        Some(TraceFailure::Liveness | TraceFailure::EvalError(_))
    ) || matches!(
        verdict,
        Verdict::PropertyViolated {
            kind: PropertyKind::SafetyTemporal,
            ..
        }
    )) && let Some([action]) = prog.spec_info.actions.as_deref()
    {
        m.messages
            .borrow_mut()
            .diagnostic_actions
            .insert(action.name.clone(), Some(action.loc.location()));
    }
    if m.queue.get() == crate::eval::Queue::Finished && (s.live.is_some() || unreduced.is_some()) {
        return Err(Stop::Unsupported(
            "liveness on a graph stopped by TLCSet before the next dequeue".into(),
        ));
    }
    let (cov_report, dump_report) = match s.graph.take() {
        Some(graph) => graph.finish(prog, &s.stats).map_err(stop)?,
        None => (None, None),
    };
    // the temporal properties are checked once the search found every state, and nothing
    // else, as TLC checks them
    let finalizing = s.finalizing.take();
    let mut ending = finalizing
        .as_ref()
        .map(|f| match f.done.borrow_mut().take() {
            Some(done) => Ending::Failure(done.finalized),
            None => Ending::NoTrace {
                initial: s.stats.init.map_or(s.stats.generated, |i| i.generated),
            },
        });
    if let (Verdict::Passed, Some(g)) = (&verdict, &s.live) {
        let rp = ViewReplay::new(&s);
        if let Some(found) =
            live::check(m, g, Some(&rp), live::Recovery::Rerun(&s.exec)).map_err(stop)?
        {
            // TLC's liveness printer recovers the lasso between its ALIAS rows, so it is
            // finalized here, while the search that replays it is still held
            let finalizers = finalizing.as_ref().map(|f| &f.finalizers);
            let finalized = found
                .print(m, g, &rp, finalizers, s.stop_counts())
                .map_err(stop)?;
            let live::Violation {
                property, lasso, ..
            } = found;
            verdict = Verdict::LivenessViolated { property, lasso };
            ending = finalized.map(Ending::Failure);
        }
    }
    if let Some(a) = &s.replay {
        if a.continued.is_some() && matches!(a.terminal().map_err(stop)?, Terminal::Pass(Some(_))) {
            require(matches!(verdict, Verdict::Passed | Verdict::Continued(_))).map_err(stop)?;
            a.evidence(&s).map_err(stop)?;
            a.verified.set(true);
        }
        require(a.verified.get()).map_err(stop)?;
        m.effects.set(Effects::Run);
    }
    let mut stats = std::mem::take(&mut s.stats);
    drop(s);
    if let (Verdict::Passed, Some(plan)) = (&verdict, unreduced)
        && let Some((property, lasso, states)) =
            unreduced_liveness(m, &props, init, plan, exec, limits, start)?
    {
        verdict = Verdict::LivenessViolated { property, lasso };
        ending = ending.map(|_| Ending::Lasso(states));
    }
    stats.seconds = start.elapsed().as_secs_f64();
    Ok((
        (
            verdict,
            stats,
            trace,
            under_symmetry,
            cov_report,
            dump_report,
        ),
        ending,
    ))
}

/// The temporal PROPERTIES of `plan` checked over every state of a spec whose search by
/// orbits passed: a second search, with no SYMMETRY, that records the graph and makes no
/// other check, under the first one's limits from `start`. It runs no effect, as it expands
/// the states a second time, and the counts stay the first search's, as TLC's are
fn unreduced_liveness<'p>(
    m: &Machine<'p>,
    props: &ResolvedProps<'p>,
    init: &'p Expr,
    plan: Plan<'p>,
    exec: crate::uses::ExecutionPlan,
    limits: Limits,
    start: Instant,
) -> Result<Option<(String, Lasso, LassoStates)>, Stop> {
    let prog = m.prog;
    let mut s = Search {
        init_rng: m.rng_state(),
        m,
        prog,
        props,
        init,
        nodes: BudgetedVec::new(),
        seen: Seen::default(),
        pool: Pool::default(),
        perms: Vec::new(),
        stats: Stats::default(),
        limits,
        start,
        limit: None,
        full: false,
        past_slots: false,
        since_measured: 0,
        live: Some(Recorder::new(plan, false, exec.counters.clone())),
        unrecorded: None,
        exec,
        checks: Checks::Temporal,
        graph: None,
        cont: None,
        finalizing: None,
        replay: None,
        dfid: None,
    };
    let was = m.effects.replace(crate::eval::Effects::Deferred(
        crate::eval::Deferral::Unreduced,
    ));
    let was_distinct = m.distinct.replace(None);
    let regs = m.regs.borrow().clone();
    let prev_diameter = m.diameter.replace(None);
    m.level.set(0);
    let r = s.search(&mut |_| {});
    *m.regs.borrow_mut() = regs;
    m.distinct.set(was_distinct);
    m.diameter.set(prev_diameter);
    m.effects.set(was);
    if let Some(why) = s.limit.take() {
        return Err(Stop::Limit(why));
    }
    let met = match r.map_err(stop)?.0 {
        Verdict::Passed => None,
        Verdict::NextError { message, .. } => Some(format!("computing a successor, {message}")),
        Verdict::InitError { message, .. } => Some(format!("computing Init, {message}")),
        v => Some(format!("{v:?}")),
    };
    if let Some(met) = met {
        return Err(Stop::Unsupported(format!(
            "under the SYMMETRY, the search over every state for the temporal PROPERTIES met \
             an error on a state the search by orbits did not stand for, which TLC never \
             reaches: {met}"
        )));
    }
    let g = s.live.as_ref().expect("the search records the graph");
    // with no replay the graph keeps no lasso walk to recover, and the check refuses a
    // lasso whose recovery could print or write a register
    let found = live::check(m, g, None, live::Recovery::Rerun(&s.exec)).map_err(stop)?;
    Ok(found.map(|f| (f.property, f.lasso, f.states)))
}

/// Result of canonicalizing a state under `SYMMETRY`
#[derive(Debug, PartialEq)]
pub(crate) struct Orbit {
    /// The least permutation in TLC's `compareTo` order
    pub(crate) state: List<Value>,
    /// Whether some permutation strictly improved on the original state (`minvals != this.values`
    /// in TLC, which decides whether `VIEW` evaluates on a fresh `TLCStateMut(minvals)` at level
    /// 1 with a singleton `Trace`, or on `this`)
    pub(crate) changed: bool,
    /// Per variable index, whether any permutation in `perms` moved this variable's value
    pub(crate) moved: Vec<bool>,
}

/// Whether every permutation in `perms` preserves `model_type` on every atom it moves
fn perms_change_model_type(perms: &[HashMap<Atom, Value>]) -> bool {
    perms.iter().any(|p| {
        p.iter().any(|(a, v)| match v {
            Value::Model(b) => value::model_type(a) != value::model_type(b),
            _ => true,
        })
    })
}

/// Coarse TLC comparability shape for a `Value`, analogous to `StrictShape` in `warpspec-gen`:
/// when a function's values under moved keys unify without `Bad`, any two permuted images of
/// that value are guaranteed pairwise comparable in TLC without running an O(|G|^2) pairwise scan
#[derive(Clone, PartialEq)]
enum ValShape {
    Any,
    Bool,
    Int,
    Str,
    Model(char),
    DomModel,
    Set(Box<ValShape>),
    Seq(BTreeMap<usize, Vec<ValShape>>),
    Rec(BTreeMap<Vec<Atom>, BTreeMap<Atom, ValShape>>),
    Fun(BTreeMap<usize, (ValShape, ValShape)>),
    Bad,
}

impl ValShape {
    fn of(v: &Value) -> Self {
        match v {
            Value::Bool(_) => Self::Bool,
            Value::Int(_) => Self::Int,
            Value::Str(_) => Self::Str,
            Value::Model(m) => value::model_type(m).map_or(Self::Any, Self::Model),
            Value::Seq(xs, _) => {
                let mut m = BTreeMap::new();
                m.insert(xs.len(), xs.iter().map(Self::of).collect());
                Self::Seq(m)
            }
            Value::Rec(fs, _) => {
                let names: Vec<Atom> = fs.iter().map(|(n, _)| n.clone()).collect();
                let fields = fs.iter().map(|(n, x)| (n.clone(), Self::of(x))).collect();
                let mut m = BTreeMap::new();
                m.insert(names, fields);
                Self::Rec(m)
            }
            Value::Fun(kv, _) => {
                let dom = kv.iter().fold(Self::Any, |a, (k, _)| {
                    let ks = match k {
                        Value::Model(n) if value::model_type(n).is_none() => Self::DomModel,
                        _ => Self::of(k),
                    };
                    a.unify(ks)
                });
                if dom.bad() {
                    return Self::Bad;
                }
                let val = Self::all(kv.iter().map(|(_, x)| x));
                let mut m = BTreeMap::new();
                m.insert(kv.len(), (dom, val));
                Self::Fun(m)
            }
            Value::Set(xs) => Self::Set(Box::new(Self::all(xs.iter()))),
            Value::Lazy(_) | Value::LazyFun(_) => Self::Bad,
        }
    }

    fn all<'a>(xs: impl Iterator<Item = &'a Value>) -> Self {
        xs.fold(Self::Any, |a, x| a.unify(Self::of(x)))
    }

    fn unify(self, o: Self) -> Self {
        match (self, o) {
            (Self::Any, x) | (x, Self::Any) => x,
            (Self::Set(a), Self::Set(b)) => Self::Set(Box::new(a.unify(*b))),
            (Self::Seq(mut m1), Self::Seq(m2)) => {
                for (len, v2) in m2 {
                    match m1.remove(&len) {
                        Some(v1) => {
                            let merged = v1.into_iter().zip(v2).map(|(a, b)| a.unify(b)).collect();
                            m1.insert(len, merged);
                        }
                        None => {
                            m1.insert(len, v2);
                        }
                    }
                }
                Self::Seq(m1)
            }
            (Self::Rec(mut m1), Self::Rec(m2)) => {
                for (names, f2) in m2 {
                    match m1.remove(&names) {
                        Some(mut f1) => {
                            for (k, x) in f2 {
                                let y = match f1.remove(&k) {
                                    Some(y) => y.unify(x),
                                    None => x,
                                };
                                f1.insert(k, y);
                            }
                            m1.insert(names, f1);
                        }
                        None => {
                            m1.insert(names, f2);
                        }
                    }
                }
                Self::Rec(m1)
            }
            (Self::Fun(mut m1), Self::Fun(m2)) => {
                for (len, (d2, v2)) in m2 {
                    match m1.remove(&len) {
                        Some((d1, v1)) => {
                            m1.insert(len, (d1.unify(d2), v1.unify(v2)));
                        }
                        None => {
                            m1.insert(len, (d2, v2));
                        }
                    }
                }
                Self::Fun(m1)
            }
            (a, b) if a == b && a != Self::Bad => a,
            _ => Self::Bad,
        }
    }

    fn bad(&self) -> bool {
        match self {
            Self::Bad => true,
            Self::Set(x) => x.bad(),
            Self::Seq(m) => m.values().any(|xs| xs.iter().any(Self::bad)),
            Self::Rec(m) => m.values().any(|fs| fs.values().any(Self::bad)),
            Self::Fun(m) => m.values().any(|(d, v)| d.bad() || v.bad()),
            _ => false,
        }
    }
}

/// O(|v|) check that every two permutations of `v` under a type-preserving symmetry group are
/// guaranteed pairwise comparable in TLC. When this returns `true` (all ordinary TLA+ states),
/// `min_orbit` avoids the O(|G|^2) pairwise orbit-image scan completely.
fn value_orbit_safe(v: &Value, type_changing: bool) -> bool {
    if !v.has_model() {
        return true;
    }
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) => true,
        Value::Model(_) => !type_changing,
        Value::Set(xs) => !type_changing && !ValShape::all(xs.iter()).bad(),
        Value::Seq(xs, _) => xs.iter().all(|x| value_orbit_safe(x, type_changing)),
        Value::Rec(fs, _) => fs.iter().all(|(_, x)| value_orbit_safe(x, type_changing)),
        Value::Fun(kv, _) => {
            let keys_move = kv.iter().any(|(k, _)| k.has_model());
            if keys_move && (type_changing || ValShape::all(kv.iter().map(|(_, x)| x)).bad()) {
                return false;
            }
            kv.iter().all(|(_, x)| value_orbit_safe(x, type_changing))
        }
        Value::Lazy(_) | Value::LazyFun(_) => false,
    }
}

/// The least permutation of state `built` under `perms` in TLC's `compareTo` order
/// (`TLCStateMut.fingerPrint`), checking all variables so an incomparable variable whose
/// reachability depends on SANY's internal `Hashtable` variable order or TLC's permutation
/// order is refused rather than silently short-circuited or failed differently from TLC
pub(crate) fn min_orbit(
    built: &List<Value>,
    perms: &[HashMap<Atom, Value>],
    budget: Budget<'_>,
) -> R<Orbit> {
    let n = built.len();
    let mut best: Vec<Value> = built.iter().cloned().collect();
    let mut changed = false;
    let mut moved = vec![false; n];
    let mut cmp_err: Option<(usize, Fault)> = None;
    let mut temp: Vec<Value> = Vec::with_capacity(n);
    for p in perms {
        temp.clear();
        for i in 0..n {
            temp.push(permute(&built[i], p, budget)?);
        }
        let mut ord = Ordering::Equal;
        for i in 0..n {
            let c = if temp[i].identical(&best[i]) {
                Ok(Ordering::Equal)
            } else {
                value::cmp(&temp[i], &best[i], budget)
            };
            match c {
                Ok(Ordering::Equal) => {}
                Ok(o) => {
                    moved[i] = true;
                    if ord == Ordering::Equal {
                        ord = o;
                    }
                }
                Err(f) => {
                    moved[i] = true;
                    if cmp_err.is_none() {
                        cmp_err = Some((i, f));
                    }
                }
            }
        }
        if cmp_err.is_none() && ord == Ordering::Less {
            std::mem::swap(&mut best, &mut temp);
            changed = true;
        }
    }
    let moved_count = moved.iter().filter(|&&m| m).count();
    if let Some((err_var, f)) = cmp_err {
        if moved_count > 1 {
            return Err(Fault::unsupported(format!(
                "SYMMETRY on a state with multiple moving variables where variable #{err_var} \
                 fails TLC's comparison, whose outcome depends on SANY's internal variable order"
            )));
        }
        return Err(f);
    }
    // Only when a moving variable's shape admits incomparable permuted images (the rare
    // heterogeneous case), check all distinct orbit images pairwise so neither SANY's
    // Hashtable variable order nor TLC's permutation order can expose an error we missed
    if moved_count > 0 {
        let type_changing = perms_change_model_type(perms);
        for (i, &is_moved) in moved.iter().enumerate() {
            if !is_moved || value_orbit_safe(&built[i], type_changing) {
                continue;
            }
            let mut distinct_imgs: Vec<Value> = vec![built[i].clone()];
            for p in perms {
                let v = permute(&built[i], p, budget)?;
                let mut seen = false;
                for u in &distinct_imgs {
                    if v.identical(u) {
                        seen = true;
                        break;
                    }
                    match value::cmp(&v, u, budget) {
                        Ok(Ordering::Equal) => {
                            seen = true;
                            break;
                        }
                        Ok(_) => {}
                        Err(_) => {
                            return Err(Fault::unsupported(format!(
                                "SYMMETRY on a state whose permuted images of variable #{i} fail \
                                 TLC's comparison under another variable or permutation order"
                            )));
                        }
                    }
                }
                if !seen {
                    distinct_imgs.push(v);
                }
            }
        }
    }
    let state = if !changed {
        built.clone()
    } else {
        List::try_from_slice(&best)
            .ok_or_else(|| Fault::unsupported("state wider than the interpreter holds"))?
    };
    Ok(Orbit {
        state,
        changed,
        moved,
    })
}

/// Validates that a `VIEW` + `SYMMETRY` orbit choice and lazy filter listing do not depend on
/// SANY's internal `Hashtable` variable order
pub(crate) fn check_view_symmetry_order(
    prog: &Program,
    built: &List<Value>,
    orbit: &Orbit,
) -> R<()> {
    let moved_count = orbit.moved.iter().filter(|&&m| m).count();
    if moved_count > 1 && !prog.view_projection.order_independent(&orbit.moved) {
        return Err(Fault::unsupported(
            "VIEW with SYMMETRY that can distinguish orbit representatives chosen in \
             SANY's internal variable order",
        ));
    }
    for (i, v) in built.iter().enumerate() {
        if par::value_holds_filter(v) {
            let other_moved = orbit.moved.iter().enumerate().any(|(j, &m)| j != i && m);
            if other_moved {
                return Err(Fault::unsupported(
                    "VIEW with SYMMETRY on a state holding a lazy filter beside a permuted \
                     variable, where whether TLC lists the filter depends on SANY's internal \
                     variable order",
                ));
            }
            value::fingerprinted(v);
        }
    }
    Ok(())
}

/// The functions a SYMMETRY lists. TLC checks Java classes before it compares the set's size with
/// its written operands (`Tool.getSymmetryPerms`) and stops where one is wrong, so a set it would
/// go on to ignore is refused too. It takes only a set enumeration of `FcnRcdValue`s, never a lazy
/// set such as `[S -> S]`, nor a tuple or a record
fn symmetry_members(m: &Machine<'_>, set: &Value) -> R<Items<Value>> {
    if set.runtime_class() != RuntimeClass::SetEnum {
        return Err(Fault::unsupported(
            "a SYMMETRY that is not an enumerated set of functions",
        ));
    }
    let members = set.members(m.budget())?;
    let function = |p: &Value| p.runtime_class() == RuntimeClass::FcnRcd;
    if !members.iter().all(function) {
        return Err(Fault::unsupported(
            "a SYMMETRY whose members are not functions",
        ));
    }
    Ok(members)
}

/// The permutations of the SYMMETRY that `op` defines, each a map of model values; none for a set
/// TLC warns "contains less than two elements" and checks without symmetry, though its members
/// may be permutations other than the identity. That is one of no more members than `op` is
/// written with operands, so a set whose members are listed one by one never reduces
pub(crate) fn permutations<'a>(m: &Machine<'a>, op: &'a OpDef) -> R<Vec<HashMap<Atom, Value>>> {
    let set = m.eval(&op.body, &None, &Ctx::CONSTANT)?;
    let members = symmetry_members(m, &set)?;
    match op.written_operands {
        // TLC crashes casting such a body to an operator application (exit 255)
        None => {
            return Err(Fault::unsupported(
                "a SYMMETRY whose definition is not an operator application, such as a LET",
            ));
        }
        Some(operands) if operands > 0 && members.len() <= operands => return Ok(Vec::new()),
        // with no operand to set the set aside by, TLC crashes sizing the group (exit 255)
        Some(_) if members.len() < 2 => {
            return Err(Fault::unsupported(
                "a SYMMETRY of fewer than two functions written without operands, such as {}",
            ));
        }
        Some(_) => {}
    }
    let mut out = Vec::new();
    for p in members.iter() {
        let mut map = HashMap::new();
        let graph = p
            .graph(m.budget())?
            .expect("a SYMMETRY member is a function");
        for (k, v) in graph.iter() {
            match (k, v) {
                (Value::Model(a), Value::Model(_)) => {
                    map.insert(a.clone(), v.clone());
                }
                _ => {
                    return Err(Fault::unsupported(
                        "a SYMMETRY that permutes values other than model values",
                    ));
                }
            }
        }
        // TLC takes a member that merges or leaves its domain as given, and then finds
        // orbits that are not ones, so only a bijection of the domain onto itself is taken
        // (`Value::Lazy`'s `Listed` cell is excluded from `Eq`/`Hash`)
        #[allow(clippy::mutable_key_type)]
        let image: HashSet<&Value> = map.values().collect();
        let onto = map.values().all(|v| match v {
            Value::Model(b) => map.contains_key(b),
            _ => false,
        });
        if image.len() != map.len() || !onto {
            return Err(Fault::unsupported(format!(
                "a SYMMETRY member, {p}, that is not a permutation of its domain"
            )));
        }
        out.push(map);
    }
    group(out, &|| m.past_deadline())
}

/// The most permutations a SYMMETRY's group may have, as the generator takes
const MAX_GROUP: usize = 40_320;

/// The group the permutations `ps` generate, as TLC closes a SYMMETRY set
/// (`MVPerms.permutationSubgroup`), less the identity: over a group every state of an orbit
/// has the same images, so the least of them names the orbit whatever the order, as TLC's
/// least fingerprint does
fn group(
    ps: Vec<HashMap<Atom, Value>>,
    past_deadline: &dyn Fn() -> bool,
) -> R<Vec<HashMap<Atom, Value>>> {
    // a permutation as the atoms it moves, so ones written over different domains compare
    type Moves = BTreeMap<Atom, Atom>;
    let moves = |p: &HashMap<Atom, Value>| -> Moves {
        p.iter()
            .filter_map(|(a, v)| match v {
                Value::Model(b) if b != a => Some((a.clone(), b.clone())),
                _ => None,
            })
            .collect()
    };
    // p after q, over every atom either moves
    let after = |p: &Moves, q: &Moves| -> Moves {
        q.keys()
            .chain(p.keys())
            .filter_map(|a| {
                let b = q.get(a).unwrap_or(a);
                let c = p.get(b).unwrap_or(b);
                (c != a).then(|| (a.clone(), c.clone()))
            })
            .collect()
    };
    let mut seen: HashSet<Moves> = HashSet::with_capacity(ps.len());
    let mut all: Vec<Moves> = Vec::with_capacity(ps.len());
    for m in ps.iter().map(moves).filter(|m| !m.is_empty()) {
        if seen.insert(m.clone()) {
            if seen.len() > MAX_GROUP {
                return Err(Fault::unsupported(format!(
                    "a SYMMETRY whose group has more than {MAX_GROUP} permutations"
                )));
            }
            all.push(m);
        }
    }
    let to = |m: Moves| m.into_iter().map(|(a, b)| (a, Value::Model(b))).collect();
    // every permutation of the atoms they move, as `Permutations(S)` gives, is a group
    // already, whose closure would compose each pair for nothing
    let moved: BTreeSet<&Atom> = all.iter().flat_map(|m| m.keys()).collect();
    let whole = (1..=moved.len()).try_fold(1usize, |n, k| n.checked_mul(k));
    if whole == Some(all.len() + 1) {
        return Ok(all.into_iter().map(to).collect());
    }
    let gens = all.clone();
    let mut frontier = all.clone();
    while !frontier.is_empty() {
        let mut next = Vec::new();
        for p in &frontier {
            if past_deadline() {
                return Err(Fault::unsupported(
                    "closing the SYMMETRY passed the time limit",
                ));
            }
            for g in &gens {
                let pg = after(g, p);
                if !pg.is_empty() && seen.insert(pg.clone()) {
                    if seen.len() > MAX_GROUP {
                        return Err(Fault::unsupported(format!(
                            "a SYMMETRY whose group has more than {MAX_GROUP} permutations"
                        )));
                    }
                    all.push(pg.clone());
                    next.push(pg);
                }
            }
        }
        frontier = next;
    }
    Ok(all.into_iter().map(to).collect())
}

/// `v` with each model value replaced as `p` maps it
fn permute(v: &Value, p: &HashMap<Atom, Value>, budget: Budget<'_>) -> R<Value> {
    // a part without a model value is its own image, however large
    if !v.has_model() {
        return Ok(v.clone());
    }
    Ok(match v {
        Value::Model(a) => p.get(a).cloned().unwrap_or_else(|| v.clone()),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) => v.clone(),
        Value::Set(xs) => Value::set(
            budget.try_collect(xs.iter().map(|x| permute(x, p, budget)))?,
            budget,
            false,
        )?,
        // a permutation keeps the form a function's domain was built in, as TLC's does
        Value::Seq(xs, dom) => Value::Seq(
            budget.items(budget.try_collect(xs.iter().map(|x| permute(x, p, budget)))?)?,
            *dom,
        ),
        Value::Rec(fs, form) => Value::Rec(
            budget.items(
                budget.try_collect(
                    fs.iter()
                        .map(|(n, x)| Ok((n.clone(), permute(x, p, budget)?))),
                )?,
            )?,
            *form,
        ),
        Value::Fun(kv, dom) => Value::fun(
            budget.try_collect(
                kv.iter()
                    .map(|(k, x)| Ok((permute(k, p, budget)?, permute(x, p, budget)?))),
            )?,
            *dom,
            budget,
        )?,
        Value::LazyFun(id) => {
            let mat = budget.lazy_eval()?.fun_materialize(*id)?;
            permute(&mat, p, budget)?
        }
        // an interval holds no model value, and a state keeps it as written
        Value::Lazy(l) if matches!(**l, Lazy::Interval(..)) => v.clone(),
        // TLC permutes the set enumeration it lists any other set to
        Value::Lazy(_) => {
            let xs = fingerprint::listed_members(v, budget)?;
            permute(&Value::set_sorted(xs), p, budget)?
        }
    })
}

/// Outcome of committing one parallel BFS window
enum ParStep {
    Continue,
    Done(Box<(Verdict, Option<Trace>)>),
    FallbackSeq,
}

/// The failure that stops the search, met in TLC's order: a single worker's, which expands
/// the states in the order it found them and checks each successor as it generates it
enum Failure {
    Deadlock(u32),
    /// The index of the invariant that fails, where, and how
    Invariant(usize, At, Breach),
    /// A kept state whose successors failed to compute
    Next(Broken),
    /// The index of the PROPERTY part that fails, into the program's list of its kind
    Property(PropertyKind, usize, At),
    /// Evaluating the PROPERTY state predicate at this index into the program's list raised
    /// an error TLC raises too, on an initial state
    InitPropertyError {
        k: usize,
        at: At,
        message: CheckError,
        raised: Raised,
    },
    /// Evaluating the `[][A]_v` action property at this index into `prog.action_props` raised
    /// an error TLC raises too, on a step
    ActionPropertyError {
        k: usize,
        at: At,
        message: CheckError,
        raised: Raised,
    },
    /// TLC's liveness step on kept state `from` raised an error evaluating `atom`
    Liveness {
        from: u32,
        atom: String,
        error: TlcError,
        stacked: bool,
    },
}

impl Failure {
    /// Whether TLC records it with `keepCallStack` set, so that its liveness step on the
    /// state it was expanding decides whether TLC replays that state ([`KeepCallStack`]): an
    /// error computing a successor or in a constraint, or an invariant's. A violation, a
    /// deadlock or a successor left incomplete is not
    fn keeps_call_stack(&self) -> bool {
        match self {
            Failure::Next(b) => b.cause != NextCause::Incomplete,
            Failure::Invariant(_, _, Breach::Error { .. })
            | Failure::InitPropertyError { .. }
            | Failure::ActionPropertyError { .. } => true,
            Failure::Invariant(_, _, Breach::False)
            | Failure::Deadlock(_)
            | Failure::Property(..)
            | Failure::Liveness { .. } => false,
        }
    }

    /// The state it was met at when the search kept it, a new successor TLC never queues
    fn kept(&self) -> Option<u32> {
        match self {
            Failure::Invariant(_, At::Kept(id), _)
            | Failure::Property(_, _, At::Kept(id))
            | Failure::InitPropertyError {
                at: At::Kept(id), ..
            }
            | Failure::ActionPropertyError {
                at: At::Kept(id), ..
            } => Some(*id),
            _ => None,
        }
    }
}

/// Computing the successors of kept state `from` failed
struct Broken {
    from: u32,
    /// The action TLC names it in
    action: Option<Rc<str>>,
    message: CheckError,
    cause: NextCause,
    /// The successor TLC traces after `from`, `None` where Next left a variable unassigned,
    /// with its action; none for an error evaluating Next itself
    successor: Option<(Rc<[Option<Value>]>, Label)>,
    /// TLC checks `from` for a deadlock once the error returns ([`Search::raised_first`])
    then_deadlocked: bool,
}

impl Broken {
    /// The class a compiled run's claim gives this error: TLC's undefined identifier error
    /// keeps a class of its own there, though it exits as any other core error does
    fn raised(&self) -> RaisedKind {
        match &self.message {
            CheckError::Raised(TlcError::Undefined(_)) => RaisedKind::Undefined,
            _ => self.cause.raised(),
        }
    }
}

/// What checking an initial state found
enum Initial {
    /// The failure that stops the search there, if any
    Checked(Option<Failure>),
    /// An error TLC raises checking it, in TLC's words, and its kind
    Raised(CheckError, Raised),
    /// An error fingerprinting a state whose variable holds an unsorted set enumeration that
    /// TLC also fails to print (`errState.toString()` throws uncaught, exit 255)
    Unprintable(String),
    /// An error evaluating a temporal PROPERTY's tableau state predicate on this initial state
    /// (`LiveCheck.addInitState`), which triggers TLC's second pass over Init
    LiveError(InitAtomError),
}

impl Initial {
    fn failure(&self) -> Option<(InitialSite, &CheckError, Raised, bool)> {
        match self {
            Self::Raised(fault, raised) => Some((InitialSite::Admission, fault, *raised, false)),
            Self::Checked(Some(Failure::Invariant(k, at, Breach::Error { message, raised }))) => {
                Some((
                    InitialSite::Invariant(*k),
                    message,
                    *raised,
                    matches!(at, At::Kept(_)),
                ))
            }
            Self::Checked(Some(Failure::InitPropertyError {
                k,
                at,
                message,
                raised,
            })) => Some((
                InitialSite::Property(*k),
                message,
                *raised,
                matches!(at, At::Kept(_)),
            )),
            _ => None,
        }
    }
}

/// How a successor fares with the CONSTRAINTs and ACTION_CONSTRAINTs
pub(crate) enum InModel {
    Kept,
    Pruned,
    /// One is not a Boolean, with TLC's words for it
    NotBoolean(Pruner, CheckError),
}

impl<'m, 'p> Search<'m, 'p> {
    /// The key state `t`, at TLC level `level`, is told apart by, and the state TLC keeps
    /// ([`fingerprint::state_key`])
    fn derived_key(&self, t: State<'_>, level: u64) -> R<StateKey> {
        fingerprint::state_key(self.m, self.prog, &self.perms, t, level)
    }

    /// The whole key built state `t` at TLC level `level` is told apart by (its
    /// [`Self::derived_key`] or the state itself), together with the effective
    /// (fingerprint-normalized) state stored by [`Self::admit`] when fingerprinting normalized
    /// lazy values inside `t`
    fn key_and_state(&self, t: &List<Value>, level: u64) -> R<(Value, Option<List<Value>>)> {
        let dk = self.derived_key(State::Built(t), level)?;
        let key = match dk.key {
            Some(k) => k.into_value(),
            // one entry a variable
            None => Value::tuple(Items::small_shared(
                dk.state.clone().unwrap_or_else(|| t.clone()),
            )),
        };
        Ok((key, dk.state))
    }

    /// The kept state `t`, at TLC level `level`, is by its key, or None where the search
    /// kept none with its key
    fn kept_id(&self, t: &List<Value>, level: u64) -> R<Option<u32>> {
        let held = State::Built(t);
        let derived = self.derived_key(held, level)?;
        let effective = derived.effective(held);
        let hash = derived.hash(held);
        let (nodes, seen) = (&self.nodes, &self.seen);
        let found = match &derived.key {
            Some(k) => seen.table.find(hash, |&j| seen.keys[j as usize] == **k),
            None => seen
                .table
                .find(hash, |&j| effective.same_as(&nodes[j as usize].state)),
        };
        Ok(found.copied())
    }

    /// Keeps state `t` at TLC level `level`, keyed by `derived` ([`Self::derived_key`]),
    /// reached from `parent` by the action `action` gives, unless a state with its key is
    /// kept already. [`Self::room`] has made room for it
    fn admit(
        &mut self,
        t: State<'_>,
        derived: StateKey,
        parent: Option<u32>,
        action: impl FnOnce() -> Option<Label>,
        level: u64,
    ) -> R<Admitted> {
        let effective = derived.effective(t);
        let hash = derived.hash(t);
        let (nodes, seen) = (&self.nodes, &self.seen);
        let found = match &derived.key {
            Some(k) => seen.table.find(hash, |&j| seen.keys[j as usize] == **k),
            None => seen
                .table
                .find(hash, |&j| effective.same_as(&nodes[j as usize].state)),
        };
        if let Some(&j) = found {
            if self.dfid.is_some()
                && self.prog.plan.view.is_some()
                && !effective.same_as(&nodes[j as usize].state)
            {
                return Err(Fault::unsupported(
                    "--dfid under the cfg's VIEW merged distinct states, whose representative depends on TLC's discovery order",
                ));
            }
            return Ok(Admitted::Seen(j));
        }
        let state = self.pool.state(effective);
        let id = self.keep(Node {
            state,
            parent,
            action: action(),
            level,
        })?;
        if let Some(k) = derived.key {
            self.seen.keys.push_within_capacity(k.into_value());
        }
        let Search { nodes, seen, .. } = self;
        let Seen { table, keys } = seen;
        table.insert_unique(hash, id, |&j| Seen::hash_of(keys, nodes, j));
        if self.prog.uses_pick_successor
            && self.prog.plan.view.is_none()
            && self.prog.plan.symmetry.is_none()
        {
            let n = self.nodes[id as usize].state.len();
            let bytes = n
                .saturating_mul(std::mem::size_of::<Value>())
                .saturating_add(64) as u64;
            self.m
                .memory
                .admit(bytes, || "PickSuccessor seen-state set".into())?;
            let vals: Vec<Value> = self.nodes[id as usize].state.iter().cloned().collect();
            self.m.seen_states.borrow_mut().insert(vals);
            self.m.memory.record_growth(bytes);
        }
        Ok(Admitted::New(id))
    }

    /// The first invariant `t`, a state at TLC level `level`, fails, as a code, with why when
    /// it fails to evaluate
    fn invariants(&self, t: St<'_>, level: u64) -> R<Option<(usize, Breach)>> {
        self.m.level.set(level);
        first_invariant(self.m, self.props, t)
    }

    fn init_properties(&self, t: St<'_>) -> R<Option<(usize, Breach)>> {
        self.m.init_properties(self.props, t)
    }

    fn action_properties(&self, s: &[Value], t: St<'_>, level: u64) -> R<Option<(usize, Breach)>> {
        self.m.action_properties(self.props, s, t, level)
    }

    /// Whether `t`, a state at TLC level `level`, passes the CONSTRAINTs and, from `s`, the
    /// ACTION_CONSTRAINTs; `known` is what the enumeration asked of its CONSTRAINT already
    fn in_model(&self, s: Option<&[Value]>, t: St<'_>, level: u64, known: &Known) -> R<InModel> {
        self.m
            .judge(s, t, level, known, self.checks)
            .map_err(|(_, f)| f)
    }
}

impl<'p> Machine<'p> {
    /// The first state predicate of a PROPERTY that initial state `t` fails, as a code, with
    /// why when it fails to evaluate. TLC checks them right after the invariants, in the same
    /// step of `DoInitFunctor.addElement`, so an error evaluating one stops Init as an
    /// invariant's does and closes with the totals of the same second pass over Init
    pub(crate) fn init_properties(
        &self,
        props: &ResolvedProps<'p>,
        t: St<'_>,
    ) -> R<Option<(usize, Breach)>> {
        self.level.set(1);
        let cx = Ctx::succ(None, t);
        for (k, p) in props.init_props.iter().enumerate() {
            let breach = match self.eval(p.expr, &p.env, &cx) {
                Ok(Value::Bool(true)) => continue,
                Ok(Value::Bool(false)) => Breach::False,
                Ok(_) => {
                    return Err(Fault::unsupported(format!(
                        "a state predicate of the PROPERTY {} that is not a Boolean, which TLC \
                         words its own way",
                        p.property
                    )));
                }
                Err(f) => Breach::raised(f)?,
            };
            return Ok(Some((k, breach)));
        }
        Ok(None)
    }

    /// The first `[][A]_v` of a PROPERTY that fails on the step from `s` to `t`, at TLC level
    /// `level`, `s`'s, with why when it fails to evaluate
    pub(crate) fn action_properties(
        &self,
        props: &ResolvedProps<'p>,
        s: &[Value],
        t: St<'_>,
        level: u64,
    ) -> R<Option<(usize, Breach)>> {
        let (parts, cx) = (&props.action_props, Ctx::succ(Some(s), t));
        self.level.set(level);
        for (k, prop) in parts.iter().enumerate() {
            let breach = match self.eval(prop.expr, &prop.env, &cx) {
                Ok(Value::Bool(true)) => continue,
                Ok(Value::Bool(false)) => Breach::False,
                Ok(_) => {
                    return Err(Fault::unsupported(format!(
                        "an action property {} that is not a Boolean, which TLC words its own way",
                        prop.name
                    )));
                }
                Err(f) => Breach::raised(f)?,
            };
            return Ok(Some((k, breach)));
        }
        Ok(None)
    }

    /// Evaluate the remaining constraints and identify the check that raised an error
    pub(crate) fn judge(
        &self,
        s: Option<&[Value]>,
        t: St<'_>,
        level: u64,
        known: &Known,
        checks: Checks,
    ) -> Result<InModel, (Pruner, Fault)> {
        let holds =
            |c: &'p Expr, cx: &Ctx, by: Pruner| -> Result<Option<InModel>, (Pruner, Fault)> {
                Ok(match self.eval(c, &None, cx).map_err(|f| (by, f))? {
                    Value::Bool(true) => None,
                    Value::Bool(false) => Some(InModel::Pruned),
                    _ => Some(InModel::NotBoolean(
                        by,
                        CheckError::predicate(self.prog, c, "ACTION_CONSTRAINT"),
                    )),
                })
            };
        // the conjuncts the enumeration asked hold, and the one after them gives its verdict
        // as TLC's would, which the enumeration kept for this successor
        match &known.decided {
            Some(Decided::False) => return Ok(InModel::Pruned),
            Some(Decided::NotBoolean(_)) => {
                let decided = &self.constraints().conjuncts(Asked::All)[known.held];
                let expr = decided.at.expr(self.prog);
                return Ok(InModel::NotBoolean(
                    Pruner::Constraint,
                    CheckError::predicate(self.prog, expr, "CONSTRAINT"),
                ));
            }
            Some(Decided::Failed(f)) => return Err((Pruner::Constraint, f.clone())),
            None => {}
        }
        // the unreduced symmetry liveness pass checks only real pruners, never `_Possible!_Track`
        let asked = match checks {
            Checks::Temporal => Asked::Cfg,
            Checks::All => Asked::All,
        };
        let conjuncts = self.constraints().conjuncts(asked);
        self.level.set(level);
        let cx = Ctx::succ(None, t);
        for c in &conjuncts[known.held.min(conjuncts.len())..] {
            match early::holds(self, c.at, &cx).map_err(|f| (Pruner::Constraint, f))? {
                Ok(true) => {}
                Ok(false) => return Ok(InModel::Pruned),
                Err(_) => {
                    return Ok(InModel::NotBoolean(
                        Pruner::Constraint,
                        CheckError::predicate(self.prog, c.at.expr(self.prog), "CONSTRAINT"),
                    ));
                }
            }
        }
        if let Some(s) = s {
            // TLC evaluates a step's ACTION_CONSTRAINT at the level of the state it leaves,
            // as it evaluates Next, and with `Trace` ending at the source state `s`
            let popped = if self.prog.uses_trace {
                self.trace_prefix.borrow_mut().as_mut().and_then(Vec::pop)
            } else {
                None
            };
            self.level.set(level.saturating_sub(1));
            let cx = Ctx::succ(Some(s), t);
            let mut out = None;
            for c in self.action_constraints(asked) {
                match holds(c, &cx, Pruner::ActionConstraint) {
                    Ok(Some(res)) => {
                        out = Some(Ok(res));
                        break;
                    }
                    Ok(None) => {}
                    Err(e) => {
                        out = Some(Err(e));
                        break;
                    }
                }
            }
            if let Some(rec) = popped
                && let Some(p) = self.trace_prefix.borrow_mut().as_mut()
            {
                p.push(rec);
            }
            if let Some(res) = out {
                return res;
            }
        }
        Ok(InModel::Kept)
    }
}

impl<'m, 'p> Search<'m, 'p> {
    /// Keeps `node`, a distinct state. Where `--slots` has no slot left for it, the compiled
    /// checker's fixed table is full: the search stops at once ([`OnFull::Stop`]), or keeps
    /// the state, which the level's end never expands, to check the level in TLC's order
    /// ([`OnFull::EndOfLevel`])
    fn keep(&mut self, node: Node) -> R<u32> {
        let index = self.nodes.len();
        if let Some(bound) = self.prog.slots
            && self.props.bounded_by_slots()
            && index as u64 >= bound.max
        {
            // the table the search by orbits filled no further is the compiled checker's,
            // whose liveness pass keeps the states of every orbit apart from it
            if self.checks == Checks::Temporal {
                return Err(Fault::unsupported(
                    "--slots with temporal PROPERTIES under a SYMMETRY, whose search over every \
                     state keeps more states than the table holds",
                ));
            }
            match bound.on_full {
                OnFull::Stop => return Err(self.table_full()),
                OnFull::EndOfLevel => self.past_slots = true,
            }
        }
        let id = node_id(index)?;
        let node_level = node.level;
        self.nodes.push_within_capacity(node);
        self.stats.distinct = self.nodes.len() as u64;
        if self.checks == Checks::All {
            self.m.distinct.set(Some(self.stats.distinct));
            let d = self.m.diameter.get().unwrap_or(1).max(node_level);
            self.m.diameter.set(Some(d));
        }
        Ok(id)
    }

    /// Stops the search with `table full`
    fn table_full(&mut self) -> Fault {
        self.full = true;
        Fault::Unsupported("table full".into())
    }

    /// Stops the search with `table full` at the end of a level, Init's included, that kept
    /// a state past the `--slots` bound and found no failure
    fn end_of_level(&mut self) -> R<()> {
        match self.past_slots {
            true => Err(self.table_full()),
            false => Ok(()),
        }
    }

    /// Makes room to keep one more state in the search's budgeted tables and in `queue`, where
    /// the state is queued, or stops the search where that would pass the memory it may hold:
    /// it reads what the process holds every [`MEASURE_EVERY`] states and before any budgeted
    /// container grows, leaving an eighth of each limit for what evaluating the states between
    /// two readings allocates, and stops on an allocation that fails rather than abort
    fn room(&mut self, mut queue: Option<&mut BudgetedVec<u32>>) -> R<()> {
        let keyed = self.prog.plan.view.is_some() || !self.perms.is_empty();
        let vars = self.prog.hir.vars.len();
        let growth = self
            .nodes
            .projected_growth(1)
            .saturating_add(self.seen.table.projected_growth(1))
            .saturating_add(if keyed {
                self.seen.keys.projected_growth(1)
            } else {
                0
            })
            .saturating_add(self.pool.table.projected_growth(vars))
            .saturating_add(queue.as_ref().map_or(0, |q| q.projected_growth(1)));
        self.since_measured += 1;
        let kept = self.nodes.len();
        if growth > 0 || self.since_measured >= MEASURE_EVERY {
            self.since_measured = 0;
            self.m
                .memory
                .admit(growth, || format!("{kept} distinct states kept"))?;
        }
        let Search {
            nodes,
            seen,
            pool,
            m,
            ..
        } = self;
        let Seen { table, keys } = seen;
        let gate = &m.memory;
        if nodes.try_reserve_admitted(1, gate).is_err()
            || table
                .try_reserve_admitted(1, |&j| Seen::hash_of(keys, nodes, j), gate)
                .is_err()
            || (keyed && keys.try_reserve_admitted(1, gate).is_err())
            || pool
                .table
                .try_reserve_admitted(vars, Value::hash64, gate)
                .is_err()
            || queue
                .as_mut()
                .is_some_and(|q| q.try_reserve_admitted(1, gate).is_err())
        {
            return Err(gate.refuse(format!(
                "allocating its tables for {} distinct states failed",
                kept + 1
            )));
        }
        Ok(())
    }

    /// The depth TLC reports: 0 when nothing was generated, else the level of the last state
    /// kept, the deepest in a breadth-first search, and at least 1
    fn depth(&self) -> u64 {
        if self.stats.generated == 0 {
            return 0;
        }
        self.nodes.last().map_or(1, |n| n.level.max(1))
    }

    /// Whether the search ran past its time limit, or was given up
    fn out_of_time(&self) -> bool {
        self.limits
            .max_elapsed
            .is_some_and(|d| self.start.elapsed() > d)
            || self.limits.cancel.as_ref().is_some_and(Cancel::cancelled)
    }

    /// Whether TLC checks a state for a deadlock once the error expanding it returns: with
    /// deadlock checking, where Next generated none of its `count` successors before the
    /// error (`Worker.run` compares `statesGenerated` after `doNextFailed`). An incomplete
    /// successor or a constraint's error comes after TLC generated the successor
    fn raised_first(&self, count: u64, cause: NextCause) -> bool {
        count == 0
            && self.prog.check_deadlock
            && self.checks == Checks::All
            && cause.pruner().is_none()
            && cause != NextCause::Incomplete
    }

    /// Stops the search past its time limit or once its caller gave it up
    fn within_time(&mut self) -> R<()> {
        if !self.out_of_time() {
            return Ok(());
        }
        let why = self.limits.passed();
        self.limit = Some(why.clone());
        Err(Fault::Unsupported(why))
    }

    /// Whether a limit or the memory gate stopped the search, so no count it reached is TLC's
    fn stopped_short(&self) -> bool {
        self.limit.is_some() || self.m.memory.stopped().is_some()
    }

    /// Stops the search past its limits
    fn within_limits(&mut self) -> R<()> {
        let why = match self.limits.max_distinct {
            Some(n) if self.nodes.len() as u64 > n => format!("more than {n} distinct states"),
            _ if self.out_of_time() => self.limits.passed(),
            _ => return Ok(()),
        };
        self.limit = Some(why.clone());
        Err(Fault::Unsupported(why))
    }

    /// The search, its counts left where it stopped
    fn search(&mut self, progress: &mut dyn FnMut(Progress)) -> R<(Verdict, Option<Trace>)> {
        let r = if self.dfid.is_some() {
            self.initial_then(progress, Self::deepen)
        } else {
            self.levels(progress)
        };
        // an initial invariant violation has no totals and keeps depth zero, as
        // the compiled pipeline reports it
        let at_init = matches!(&r, Ok((Verdict::Violated { .. }, Some(t)))
            if t.failure() == Some(TraceFailure::Invariant(InvariantSite::InitialState)));
        self.stats.depth = if at_init { 0 } else { self.depth() };
        r
    }

    fn counts(&self, depth: u64, queue: u64, workers: u32) -> Progress {
        Progress {
            depth,
            generated: self.stats.generated,
            distinct: self.stats.distinct,
            queue,
            workers,
        }
    }

    fn initial_failure(
        &mut self,
        progress: &mut dyn FnMut(Progress),
        past_init: Fault,
    ) -> R<(Verdict, Option<Trace>)> {
        let result = self.initial_then(progress, |_, _, _, _| Err(past_init))?;
        self.stats.depth = if matches!(result.0, Verdict::Violated { .. }) {
            0
        } else {
            self.depth()
        };
        Ok(result)
    }

    fn levels(&mut self, progress: &mut dyn FnMut(Progress)) -> R<(Verdict, Option<Trace>)> {
        self.initial_then(progress, Self::expand_levels)
    }

    /// Whether the check deepens iteratively, on its own or in the claim it replays, so that TLC
    /// computes every initial state before checking the first
    fn deepens(&self) -> bool {
        self.dfid.is_some()
            || self
                .replay
                .as_ref()
                .is_some_and(|w| matches!(w.claim.request().search, claim::Search::Dfid { .. }))
    }

    fn initial_then(
        &mut self,
        progress: &mut dyn FnMut(Progress),
        expand: impl FnOnce(
            &mut Self,
            &mut dyn FnMut(Progress),
            BudgetedVec<u32>,
            Option<ParPool>,
        ) -> R<(Verdict, Option<Trace>)>,
    ) -> R<(Verdict, Option<Trace>)> {
        let mut found: Option<Failure> = None;
        let mut level: BudgetedVec<u32> = BudgetedVec::new();

        // Init's states, each checked as it is generated, as TLC's TLCGet and TLCSet see them;
        // TLC counts every state Init gives as generated, a repeat too, runs the CONSTRAINT
        // on each, a repeat too, and checks each distinct one it keeps once.
        // TLCGet("level") is 0 computing Init and 1 checking an initial state
        let (m, prog, init) = (self.m, self.prog, self.init);
        let mut next = vec![None; prog.hir.vars.len()];
        let before = m.prints.borrow().len();
        let mut tableau_prints = Vec::new();
        let mut replay_check = None;
        m.level.set(0);
        // Init's first choice may be walked on the workers, its states taken here in order;
        // the pool it starts searches Next too unless a worker gave a member up
        let mut init_pool: Option<ParPool> = None;
        let invariants_hold = Cell::new(false);
        let batch = self.deepens();
        let mut fan = (!batch
            && self.replay.is_none()
            && self.checks == Checks::All
            && self.prog.plan.view.is_none()
            && self.perms.is_empty()
            && self.graph.is_none()
            && self.cont.is_none()
            && par::can_parallelize(self.m, &self.limits, self.live.as_ref()))
        .then(|| InitFan {
            m,
            prog,
            perms: self.perms.clone(),
            limits: self.limits.clone(),
            check_invs: !par::inv_uses_level(prog),
            started: None,
            pool: &mut init_pool,
            hint: &invariants_hold,
            no_pool: false,
            gave_up: false,
        });
        // an error fingerprinting an initial state whose variable holds an unsorted set that
        // TLC also fails to print (uncaught RuntimeException, exit 255, no totals)
        let mut unprintable: Option<String> = None;
        // an error evaluating a temporal PROPERTY's tableau state predicate during Init
        // (`LiveCheck.addInitState`), which triggers TLC's second pass over Init
        let mut live_init_err = None;
        // DFID finishes Init before the first constraint or invariant can fail
        let initial = if batch {
            let mut all = dfid::Batch::default();
            m.enter_stage(crate::eval::Stage::Ordered);
            let built = enumerate_init(
                m,
                init,
                &mut next,
                &mut Sink::Batch(&mut |vars, act| all.collect(m, vars, act)),
                None,
            );
            m.enter_stage(crate::eval::Stage::Search);
            if let Err(f) = generation_result(built)? {
                if self.replay.is_some() {
                    return Err(mismatch());
                }
                return Ok((
                    Verdict::InitError {
                        message: CheckError::raised(f.fault)?,
                        at: InitStep::State(InitTotals::SoFar),
                    },
                    None,
                ));
            }
            let all = all.states();
            self.stats.generated = all.len() as u64;
            Some(all)
        } else {
            None
        };
        let res = {
            let this = &mut *self;
            let (found, level, unprintable, live_init_err) =
                (&mut found, &mut level, &mut unprintable, &mut live_init_err);
            let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
                // what a worker found of this state's invariants, and of no later one
                let hold = invariants_hold.replace(false);
                if !batch {
                    this.stats.generated += 1;
                }
                let checked = match this.initial(t.to_list(), level, hold, &mut tableau_prints) {
                    Ok(c) => c,
                    Err(f) => match Raised::of(&f) {
                        Some(raised) => Initial::Raised(CheckError::raised(f)?, raised),
                        None => return Err(f),
                    },
                };
                // TLC prints the error and places it with a second pass over Init, whose
                // totals it closes with, counting from 0 again. A compiled claim ends where
                // this pass does, and the same second pass places its error
                if let Some((site, fault, raised, stored)) = checked.failure() {
                    let context = if raised.at_state() {
                        let (text, vars, tla) = show_state(prog, t.iter().map(Some))?;
                        InitialContext::AtState(ShownState { text, vars, tla })
                    } else {
                        InitialContext::Predicate
                    };
                    let fault = fault.clone();
                    this.m.level.set(0);
                    let claimed = match checked {
                        Initial::Checked(f) => f,
                        _ => None,
                    };
                    replay_check = Some((
                        InitReplay::Check {
                            site,
                            stored,
                            fault,
                            context: Box::new(context),
                        },
                        claimed,
                    ));
                    return Ok(false);
                }
                *found = match checked {
                    Initial::Checked(f) => f,
                    Initial::Unprintable(message) => {
                        *unprintable = Some(message);
                        this.m.level.set(0);
                        return Ok(false);
                    }
                    Initial::LiveError(error) => {
                        *live_init_err = Some(error);
                        this.m.level.set(0);
                        return Ok(false);
                    }
                    Initial::Raised(..) => unreachable!("initial error scheduled for replay"),
                };
                this.m.level.set(0);
                // the limits hold within Init, which may give more states than they allow
                if found.is_none() {
                    this.within_limits()?;
                    if this.stats.generated == 1 || this.stats.generated.is_multiple_of(256) {
                        progress(this.counts(0, level.len() as u64, 1));
                    }
                }
                Ok(found.is_none())
            };
            if let Some(states) = initial {
                let mut out = Ok(());
                for (values, act) in states {
                    let Some(t) = Succ::complete(&values) else {
                        out = Err(crate::action::NextFault {
                            fault: Fault::eval("current state is not a legal state"),
                            action: Some(act.name.clone()),
                            split: Some(act.split()),
                            partial: Some(Box::new(crate::action::Partial {
                                vars: values,
                                label: act.label(),
                            })),
                            extra_generated: 0,
                            in_compose: false,
                        });
                        break;
                    };
                    if !emit(t, &act, &Known::NONE)? {
                        break;
                    }
                }
                out
            } else {
                let mut sink = Sink::new(&mut emit);
                let fork = fan
                    .as_mut()
                    .map(|f| crate::action::Fork::Fan(f as &mut dyn crate::action::Fanout));
                m.enter_stage(crate::eval::Stage::Ordered);
                let out = enumerate_init(m, init, &mut next, &mut sink, fork);
                m.enter_stage(crate::eval::Stage::Search);
                out
            }
        };
        let reuse = fan.is_some_and(|f| !f.gave_up);
        // TLC queues each initial state it keeps as it keeps it, before checking it
        self.stats.queue = if batch { 0 } else { level.len() as u64 };
        match generation_result(res)? {
            Ok(_) => {}
            Err(f) => match f.fault {
                // Init's own error stops TLC's first pass, before a second one could place it
                Fault::Eval(message)
                | Fault::Method(message)
                | Fault::Sourced(message)
                | Fault::Undefined(message)
                    if f.partial.is_some() =>
                {
                    let partial = f.partial.unwrap();
                    if let Some(a) = self.replay.as_deref() {
                        let Terminal::Init(i) = a.terminal()? else {
                            return Err(mismatch());
                        };
                        require(
                            matches!(&i.failure,claim::InitFault::Incomplete(p) if a.partial_matches(&partial.vars,p)?),
                        )?;
                        // the wire counts the incomplete emission, the diagnostic excludes it
                        let mut counts = crate::finalize::search_counts(self.m, &self.stats);
                        if !batch {
                            counts.generated =
                                counts.generated.checked_add(1).ok_or_else(mismatch)?;
                            counts.initial = counts.generated;
                        }
                        a.evidence_at(self, counts)?;
                        a.verified.set(true);
                    }
                    let last = (Rc::from(partial.vars), None, false);
                    let t = self.render_with(&[], Some(&last), Head::InitIncomplete)?;
                    if self.cont.as_ref().is_some_and(|c| !c.is_empty()) {
                        let mut snap = self.stats.clone();
                        snap.depth = self.depth();
                        let mut cont = self.cont.take().expect("checked Some");
                        cont.record(
                            crate::diag::ContinueKind::InitIncomplete { message },
                            1,
                            (0, self.stats.generated, 0),
                            Some(snap),
                            Some(t),
                            self.take_display(),
                        );
                        return Ok((Verdict::Continued(cont.finish()), None));
                    }
                    return Ok((
                        Verdict::InitError {
                            message: CheckError::Incomplete(message),
                            at: InitStep::Incomplete,
                        },
                        Some(t),
                    ));
                }
                fault if fault.is_tlc_error() => {
                    if let Some(a) = self.replay.as_deref() {
                        let Terminal::Init(exit) = a.terminal()? else {
                            return Err(mismatch());
                        };
                        require(matches!(&exit.failure,claim::InitFault::Generation(site)
                            if site.site==0 && Raised::of(&fault).and_then(Raised::claimed)==Some(site.raised)))?;
                        a.evidence(self)?;
                        a.verified.set(true);
                        // the claim stands, so TLC's second pass may make its effects
                        self.m.effects.set(Effects::Run);
                    }
                    let fault = fault.into_deferred().map_err(|r| r.into_fault())?;
                    let result = self.replay_init(InitReplay::Evaluation(fault), &mut level)?;
                    return self.initial_result(result);
                }
                u => return Err(u),
            },
        }
        if let Some((cause, claimed)) = replay_check {
            if let Some(a) = self.replay.as_deref() {
                if a.view_failure.is_some() {
                    require(claimed.is_none())?;
                    a.evidence(self)?;
                    a.verified.set(true);
                } else {
                    a.failure(self, &claimed.ok_or_else(mismatch)?)?;
                }
                self.m.effects.set(Effects::Run);
            }
            let result = self.replay_init(cause, &mut level)?;
            return self.initial_result(result);
        }
        if let Some(message) = unprintable {
            if self.cont.is_some() {
                return Err(Fault::unsupported(format!(
                    "fingerprinting an initial state that TLC cannot print under --continue: \
                     {message}"
                )));
            }
            return Ok((
                Verdict::InitError {
                    message: CheckError::Unprintable(message),
                    at: InitStep::Unprintable,
                },
                None,
            ));
        }
        if let Some(error) = live_init_err {
            if let Some(a) = self.replay.as_deref() {
                a.initial_atom(self, &error)?;
                self.m.effects.set(Effects::Run);
            }
            return self.replay_init(
                InitReplay::Live {
                    error,
                    first: before,
                    tableau_prints,
                },
                &mut level,
            );
        }
        if let Some(f) = found {
            return self.failed(f);
        }
        self.end_of_level()?;
        self.stats.init = Some(InitCount {
            generated: self.stats.generated,
            distinct: self.stats.distinct,
        });
        if self.checks == Checks::All {
            self.m.init_end.set(Some(self.m.prints.borrow().len()));
            *self.m.init_regs.borrow_mut() = Some(self.m.regs.borrow().clone());
        }
        if let Some(g) = &mut self.graph {
            let states = level.iter().map(|&id| &*self.nodes[id as usize].state);
            g.init(self.m, self.stats.generated, states)?;
        }
        self.within_limits()?;

        expand(self, progress, level, init_pool.filter(|_| reuse))
    }

    fn expand_levels(
        &mut self,
        progress: &mut dyn FnMut(Progress),
        mut level: BudgetedVec<u32>,
        init_pool: Option<ParPool>,
    ) -> R<(Verdict, Option<Trace>)> {
        let m = self.m;
        // ModelChecker tests the actual split after Init, before a deadlock check
        if !level.is_empty() && m.actions.get().is_some_and(Vec::is_empty) {
            return Ok((Verdict::NoNextAction, None));
        }
        let mut buf = vec![None; self.prog.hir.vars.len()];
        let mut depth = 0;
        let mut par_eligible = self.replay.is_none()
            && self.checks == Checks::All
            && self.graph.is_none()
            && self.cont.is_none()
            && par::can_parallelize(self.m, &self.limits, self.live.as_ref());
        let check_invs_on_kept = self.prog.plan.view.is_none()
            && self.perms.is_empty()
            && !par::inv_uses_level(self.prog);
        // a pool whose workers interned nothing past the coordinator's atoms searches Next
        let mut pool: Option<ParPool> =
            init_pool.filter(|p| par_eligible && p.base_ranked == self.prog.interner.ranked());

        while !level.is_empty() && m.queue.get() == crate::eval::Queue::Running {
            depth += 1;
            self.stats.widest_level = self.stats.widest_level.max(level.len() as u64);
            let mut next_level: BudgetedVec<u32> = BudgetedVec::new();

            let use_par = par_eligible && level.len() >= par::PAR_THRESHOLD;
            if use_par && pool.is_none() {
                pool = ParPool::new(
                    self.m,
                    self.prog,
                    &self.perms,
                    &self.limits,
                    self.m.deadline(),
                );
                if pool.is_none() {
                    par_eligible = false;
                }
            }

            let mut win_start = 0;
            if use_par && let Some(ref p) = pool {
                while win_start < level.len() {
                    let queue = (level.len() - win_start + next_level.len()) as u64;
                    progress(self.counts(depth, queue, self.prog.workers));
                    let win_end = (win_start + par::WINDOW).min(level.len());
                    match self.expand_window_par(
                        p,
                        &level,
                        win_start,
                        win_end,
                        depth,
                        check_invs_on_kept,
                        &mut next_level,
                        &mut buf,
                    )? {
                        ParStep::Continue => {}
                        ParStep::Done(verdict) => return Ok(*verdict),
                        ParStep::FallbackSeq => {
                            // a worker interned a string, so retry from this window in TLC order
                            par_eligible = false;
                            break;
                        }
                    }
                    win_start = win_end;
                }
            }
            for (at, &i) in level.iter().enumerate().skip(win_start) {
                if at.is_multiple_of(256) {
                    let queue = (level.len() - at + next_level.len()) as u64;
                    progress(self.counts(depth, queue, 1));
                }
                if let Some(done) =
                    self.expand_parent_seq(at, level.len(), i, depth, &mut buf, &mut next_level)?
                {
                    return Ok(done);
                }
                if m.queue.get() == crate::eval::Queue::Finished {
                    break;
                }
            }
            self.end_of_level()?;
            if let Some(g) = &mut self.graph {
                g.level()?;
            }
            level = next_level;
        }
        if m.queue.get() == crate::eval::Queue::Running {
            self.stats.queue = 0;
        }
        if let Some(cont) = self.cont.take()
            && !cont.is_empty()
        {
            return Ok((Verdict::Continued(cont.finish()), None));
        }
        Ok((Verdict::Passed, None))
    }

    /// Expands one parent state sequentially in exact 1-worker TLC order.
    #[allow(clippy::too_many_arguments)]
    fn expand_parent_seq(
        &mut self,
        at: usize,
        level_len: usize,
        i: u32,
        depth: u64,
        buf: &mut Vec<Option<Value>>,
        next_level: &mut BudgetedVec<u32>,
    ) -> R<Option<(Verdict, Option<Trace>)>> {
        let mut found: Option<Failure> = None;
        if let Some(w) = self.replay.as_deref_mut() {
            w.begin_row(i)?;
        }
        let parent_start = self.nodes.len();
        let s = self.nodes[i as usize].state.clone();
        if let Some(g) = &mut self.graph {
            g.expand();
        }
        if self.prog.uses_trace {
            let prefix = self.trace_records(i)?;
            *self.m.trace_prefix.borrow_mut() = Some(prefix);
        }
        let mut count = 0u64;
        let (m, prog) = (self.m, self.prog);
        // TLCGet("level") expanding a state is its level, the depth it was found at
        m.level.set(depth);
        if prog.uses_random_search {
            m.seed_state_rng(&s);
        }
        let res = {
            let this = &mut *self;
            let (found, next_level) = (&mut found, &mut *next_level);
            let mut emit = |t: Succ<'_>, act: &crate::action::Act, known: &Known| -> R<bool> {
                count += 1;
                let saved_rng = prog.uses_random_search.then(|| {
                    let r = m.rng_state();
                    // Give successor checks their own derived RNG state so random draws in
                    // invariants, constraints, or views never perturb Next's replayable stream
                    m.set_rng_state(
                        r.wrapping_mul(0x9e37_79b9_7f4a_7c15)
                            ^ count.wrapping_mul(0xbf58_476d_1ce4_e5b9),
                    );
                    r
                });
                let succ_res = this.successor(
                    i,
                    at as u64,
                    count - 1,
                    &s,
                    t,
                    act,
                    known,
                    depth + 1,
                    next_level,
                );
                if let Some(r) = saved_rng {
                    m.set_rng_state(r);
                }
                *found = succ_res?;
                m.level.set(depth);
                // and within one state's successors, however many it has
                if found.is_none() {
                    this.within_limits()?;
                }
                Ok(found.is_none())
            };
            let mut sink = Sink::new(&mut emit);
            m.enter_stage(crate::eval::Stage::Ordered);
            let result = enumerate_named(m, &s, buf, &mut sink);
            m.enter_stage(crate::eval::Stage::Search);
            result
        };
        let res = generation_result(res)?;
        match &res {
            Ok(extra) => count += *extra,
            Err(f) => {
                count += f.extra_generated;
                // TLC's Worker.addElement increments statesGenerated before checking whether
                // every variable is assigned, so an incomplete successor counts once in
                // generated without entering the distinct set or the queue
                if f.partial.is_some() {
                    count += 1;
                }
            }
        }
        self.record_outdegree(parent_start);
        self.stats.generated += count;
        // TLC's queue holds the rest of this level and the successors kept so far,
        // never a successor that failed, which it queues only once it passes
        // (the scan for that successor runs only on a failure, which ends the search)
        let failed = found
            .as_ref()
            .and_then(Failure::kept)
            .is_some_and(|id| next_level.contains(&id));
        let queued = next_level.len() - usize::from(failed);
        self.stats.queue = (level_len - at - 1 + queued) as u64;
        if let Some(recorded) = self
            .replay
            .as_deref()
            .filter(|w| w.continued.is_none())
            .map(WireReplay::stats)
        {
            require(
                recorded.generated >= self.stats.generated
                    && recorded.distinct >= self.stats.distinct
                    && recorded.depth >= self.depth()
                    && recorded.depth <= depth + 1,
            )?;
            self.stats = recorded;
            self.install_counts();
        }
        buf.iter_mut().for_each(|x| *x = None);
        if let Err(f) = res {
            if let Some(a) = self.replay.as_deref_mut()
                && a.view_failure.is_none()
            {
                a.generation(f.split)?;
            }
            let (message, cause) =
                CheckError::generation(f.fault, f.partial.is_some(), f.in_compose)?;
            let successor = f.partial.map(|p| (Rc::from(p.vars), p.label));
            let then_deadlocked = self.raised_first(count, cause);
            let broken = Failure::Next(Broken {
                from: i,
                action: f.action.clone(),
                message,
                cause,
                successor,
                then_deadlocked,
            });
            // TLC's -continue stops at that deadlock, after the error
            let deadlock_after = self.cont.is_some() && then_deadlocked;
            let decision = self.recover_failure(&broken, count == 0)?;
            let replay = self.liveness_replay(&broken, i)?;
            let replay = self.replay(
                i,
                &s,
                depth,
                buf,
                Diagnostic {
                    failure: &broken,
                    decision: &decision.decided,
                    stack: replay,
                },
            )?;
            if self.cont.is_some() {
                let (Verdict::NextError { message, .. }, trace) =
                    self.failed_after(broken, replay, decision)?
                else {
                    return Err(mismatch());
                };
                let mut snap = self.stats.clone();
                snap.depth = self.depth();
                let deadlocked = match deadlock_after {
                    true => Some(self.render(&self.path(&At::Kept(i)), Head::Deadlock)?),
                    false => None,
                };
                let level = self.nodes[i as usize].level;
                let mut cont = self.cont.take().expect("checked Some");
                // the deadlock TLC stops at takes its totals, recorded after the error
                let mut display = self.take_display();
                let deadlock_display = if deadlock_after {
                    display.as_mut().and_then(|d| {
                        d.repeated.take().map(|first| crate::ContinueDisplay {
                            before: d.before,
                            first,
                            repeated: None,
                        })
                    })
                } else {
                    None
                };
                cont.record(
                    crate::diag::ContinueKind::NextError {
                        message,
                        action: f.action.map(|a| a.to_string()),
                        cause,
                    },
                    level,
                    (depth, at as u64, count),
                    deadlocked.is_none().then(|| snap.clone()),
                    trace,
                    display,
                );
                if let Some(t) = deadlocked {
                    cont.record(
                        crate::diag::ContinueKind::Deadlock,
                        level,
                        (depth, at as u64, 0),
                        Some(snap),
                        Some(t),
                        deadlock_display,
                    );
                }
                return Ok(Some((Verdict::Continued(cont.finish()), None)));
            }
            return self.failed_after(broken, replay, decision).map(Some);
        }
        if let Some(f) = found {
            let decision = self.recover_failure(&f, count == 0)?;
            let stack = self.liveness_replay(&f, i)?;
            let replay = self.replay(
                i,
                &s,
                depth,
                buf,
                Diagnostic {
                    failure: &f,
                    decision: &decision.decided,
                    stack,
                },
            )?;
            // `-continue` exits for an invariant's error on a kept successor with the class it
            // records again, so that error is a continued failure even as the first; one on a
            // pruned successor stops as it does without `-continue`
            if self.cont.is_some()
                && let Failure::Invariant(k, site, Breach::Error { raised, message }) = &f
            {
                use crate::diag::ContinueRaise;
                let own = raised.kind().unwrap_or(RaisedKind::Core);
                let site = match site {
                    At::Kept(_) => ContinueRaise::Kept {
                        own,
                        replay: replay.0,
                    },
                    At::Pruned { .. } => ContinueRaise::Pruned(own),
                    At::Seen { .. } => return Err(mismatch()),
                };
                let name = self.props.invariants[*k].name.clone();
                let message = message.clone();
                if let Some(diagnostic) = replay.1.as_ref() {
                    self.m.messages.borrow_mut().evaluation = Some(Box::new(diagnostic.clone()));
                }
                let (_, trace) = self.failed_after(f, replay, decision)?;
                let mut snap = self.stats.clone();
                snap.depth = self.depth();
                let mut cont = self.cont.take().expect("checked Some");
                cont.record(
                    crate::diag::ContinueKind::InvariantError {
                        name,
                        at: site,
                        message,
                    },
                    depth + 1,
                    (depth, at as u64, count),
                    Some(snap),
                    trace,
                    self.take_display(),
                );
                return Ok(Some((Verdict::Continued(cont.finish()), None)));
            }
            if self.cont.is_some()
                && let Failure::Next(broken) = &f
            {
                let action = broken.action.as_ref().map(|a| a.to_string());
                let cause = broken.cause;
                let message = broken.message.clone();
                let (_, trace) = self.failed_after(f, replay, decision)?;
                let mut snap = self.stats.clone();
                snap.depth = self.depth();
                let mut cont = self.cont.take().expect("checked Some");
                cont.record(
                    crate::diag::ContinueKind::NextError {
                        action,
                        cause,
                        message,
                    },
                    depth + 1,
                    (depth, at as u64, count),
                    Some(snap),
                    trace,
                    self.take_display(),
                );
                return Ok(Some((Verdict::Continued(cont.finish()), None)));
            }
            return self.failed_after(f, replay, decision).map(Some);
        }
        if count == 0 && self.prog.check_deadlock && self.checks == Checks::All {
            // TLC's -continue stops at the first deadlock, so no later queued state runs Next
            // or prints
            if self.cont.is_some() {
                let path = self.path(&At::Kept(i));
                // TLC prints the trace as it meets the deadlock, and where it fails
                // recovering it, stops with that error instead
                let decision = self.recover_failure(&Failure::Deadlock(i), true)?;
                let mut trace = self.render(&path, Head::Deadlock)?;
                trace.recovery = Some(decision);
                let d = self.nodes[i as usize].level;
                let mut snap = self.stats.clone();
                snap.depth = self.depth();
                let mut cont = self.cont.take().expect("checked Some");
                cont.record(
                    crate::diag::ContinueKind::Deadlock,
                    d,
                    (depth, at as u64, 0),
                    Some(snap),
                    Some(trace),
                    self.take_display(),
                );
                return Ok(Some((Verdict::Continued(cont.finish()), None)));
            } else {
                if let Some(g) = &mut self.graph {
                    g.stop();
                }
                let f = Failure::Deadlock(i);
                let decision = self.recover_failure(&f, false)?;
                let replay = self.liveness_replay(&f, i)?;
                return self.failed_after(f, (replay, None), decision).map(Some);
            }
        }
        if let Some(g) = &mut self.graph {
            g.expanded(self.m, &s)?;
        }
        let expansion = match self.claimed_step(i)? {
            Some(raised) => raised,
            None => self.liveness_step(i)?,
        };
        match expansion {
            Expansion::Complete => {}
            Expansion::AtomFault { atom, fault } => {
                if self.cont.is_some() {
                    return Err(Fault::unsupported(
                        "a liveness error during continued search",
                    ));
                }
                let error = TlcError::of(fault.fault()).ok_or_else(|| fault.fault().clone())?;
                if let Some(g) = &mut self.graph {
                    g.stop();
                }
                let f = Failure::Liveness {
                    from: i,
                    atom,
                    error,
                    stacked: matches!(fault, AtomFault::Raised(_)),
                };
                let decision = self.recover_failure(&f, false)?;
                // TLC expands the state again after the trace only to rebuild a call stack, so
                // what that diagnostic expansion prints is not part of the answer, and the check
                // does not repeat it where it can fail where the search did not
                self.exec
                    .diagnostic_expansion()
                    .map_err(|r| Fault::unsupported(r.to_string()))?;
                return self
                    .failed_after(f, (Replay::Quiet, None), decision)
                    .map(Some);
            }
            Expansion::SafetyHit { property, trace } => {
                return self.safety_temporal(property, &trace, None).map(Some);
            }
        }
        self.within_limits()?;
        Ok(None)
    }

    /// TLC's report of a safety part of temporal `property` that the graph's trace `path`
    /// violates: its liveness checker prints the trace as it prints a lasso with no stem,
    /// recovering the states by running Init and Next again between the ALIAS rows, names the
    /// property, then runs the POSTCONDITIONs, with no worker walk of the counterexample.
    /// `claimed` names the action of each step where a claim gives the path, as only the
    /// compiled search has the graph
    fn safety_temporal(
        &mut self,
        property: String,
        path: &[u32],
        claimed: Option<&[Label]>,
    ) -> R<(Verdict, Option<Trace>)> {
        if let Some(g) = &mut self.graph {
            g.stop();
        }
        let m = self.m;
        let Some(g) = self.live.as_ref() else {
            return Err(Fault::unsupported(
                "a safety-temporal violation with no liveness graph",
            ));
        };
        // TLC evaluates the properties again on the trace to name the violated one, which the
        // interpreter does not repeat
        self.exec
            .property_naming()
            .map_err(|r| Fault::unsupported(r.to_string()))?;
        // the trace is the search's own path, so Init and Next run again along it whatever
        // order the graph evaluated its atoms in; a graph of views recovers its concrete
        // states without repeating what they print
        let replayed = !g.view;
        if !replayed {
            self.exec
                .unwalked_recovery()
                .map_err(|r| Fault::unsupported(r.to_string()))?;
        }
        let steps = if g.view {
            ViewReplay::new(self).safety_path(path)?
        } else {
            let mut steps = Vec::with_capacity(path.len());
            for (pos, &sid) in path.iter().enumerate() {
                let node = &self.nodes[sid as usize];
                let label = if pos == 0 {
                    None
                } else if let Some(labels) = claimed {
                    labels.get(pos - 1).cloned()
                } else {
                    g.edge_between(path[pos - 1], sid)
                        .and_then(|e| g.labels[e].clone())
                        .or_else(|| node.action.clone())
                };
                steps.push((node.state.clone(), label, false, None));
            }
            steps
        };
        let states: Vec<List<Value>> = steps.iter().map(|step| step.0.clone()).collect();
        let finalizing = self
            .finalizing
            .as_ref()
            .filter(|f| f.done.borrow().is_none());
        let fin = finalizing.map(|f| &f.finalizers);
        let lasso = finalization::Lasso::safety_prefix(
            states.len(),
            liveness_postconditions(fin, CheckEnd::Answered),
        )
        .ok_or_else(|| Fault::unsupported("an empty safety-temporal trace"))?;
        let actions: Vec<_> = steps.iter().skip(1).map(|step| step.1.clone()).collect();
        let trace = TraceSteps {
            actions: &actions,
            reported: true,
            close: None,
        };
        let rp = ViewReplay::new(self);
        let mut walked;
        let recovery: &mut dyn LivenessRecovery = if replayed {
            walked = WalkReplay::safety(m, g, &rp, path);
            &mut walked
        } else {
            &mut Unreplayed
        };
        let counts = self.stop_counts();
        match finalizing {
            Some(f) => {
                let prints = m.prints.borrow().len();
                let finalized =
                    f.finalizers
                        .print_liveness(m, lasso, (&states, trace), counts, recovery)?;
                *f.done.borrow_mut() = Some(CompletedDisplay {
                    before: prints,
                    finalized,
                    labels: BTreeMap::new(),
                });
            }
            None => recover_liveness(lasso, &states, recovery)?,
        }
        let kind = PropertyKind::SafetyTemporal;
        let trace = self.render(&steps, Head::Property(kind, &property))?;
        Ok((Verdict::PropertyViolated { kind, property }, Some(trace)))
    }

    /// TLC's liveness step on expanded state `from`, with the search to run Next again where
    /// the step revisits a state
    fn liveness_step(&mut self, from: u32) -> R<Expansion> {
        let Some(mut g) = self.live.take() else {
            return Ok(Expansion::Complete);
        };
        let level = self.nodes[from as usize].level;
        let result = g.expanded_schedule(self.m, from, level, &mut Revisit::new(self));
        self.live = Some(g);
        result
    }

    /// The error the claimed search met in TLC's liveness step on `from`, whose expansion the
    /// witness has just run again
    fn claimed_step(&self, from: u32) -> R<Option<Expansion>> {
        let (Some(w), Some(Unrecorded::Claimed(plan))) = (&self.replay, &self.unrecorded) else {
            return Ok(None);
        };
        let Terminal::TemporalNext(exit) = w.terminal()? else {
            return Ok(None);
        };
        let state = &self.nodes[from as usize].state;
        Ok(Some(Expansion::AtomFault {
            atom: exit.raised.atom.name.as_str().to_owned(),
            fault: w.raised_step(self.m, plan, state, &exit.raised)?,
        }))
    }

    /// How the claimed search's liveness step on `from` ended after a failure stopped its
    /// expansion, where the claim says. The claim's own search refuses a safety-temporal
    /// violation there, and no compiled temporal PROPERTY prints or writes
    fn stopped_step(&self, plan: &Plan<'p>, from: u32) -> R<Expansion> {
        let w = self.replay.as_deref().ok_or_else(mismatch)?;
        let Terminal::Expansion(exit) = w.terminal()? else {
            return Err(mismatch());
        };
        let state = &self.nodes[from as usize].state;
        Ok(match &exit.step {
            Some(claim::StoppedStep::Passed) => Expansion::Complete,
            Some(claim::StoppedStep::Raised(raised)) => Expansion::AtomFault {
                atom: raised.atom.name.as_str().to_owned(),
                fault: w.raised_step(self.m, plan, state, raised)?,
            },
            None => {
                return Err(Fault::unsupported(
                    "the liveness step after a stop, which the compiled search did not make",
                ));
            }
        })
    }

    /// TLC's liveness step on kept state `from` after failure `f` stopped its expansion:
    /// `Worker.run` calls `doNextCheckLiveness` after every stop, a false invariant, a
    /// deadlock or a violated `[][A]_v` too, on the successors generated so far and the
    /// stutter, so its prints and writes follow the trace. Only a liveness retry with a call
    /// stack suppresses the earlier failure's replay. After a failure that keeps no call
    /// stack, that retry prints a Java call stack, a diagnostic the answer leaves out, and
    /// evaluates the temporal PROPERTIES again, which the plan must show changes nothing
    fn liveness_replay(&mut self, f: &Failure, from: u32) -> R<Replay> {
        let keeps = match f {
            // the liveness step raised the failure itself
            Failure::Liveness { .. } => return Ok(Replay::Quiet),
            _ if self.cont.is_some() => return Ok(Replay::Quiet),
            f => f.keeps_call_stack(),
        };
        let expanded = match &self.unrecorded {
            // the second search over every state evaluates no liveness step on this one, so
            // whether TLC's step there raises, prints or writes is unknown after any stop
            Some(Unrecorded::Symmetry) => {
                return Err(Fault::unsupported(
                    "the liveness step after a stop under SYMMETRY needs the reduced graph",
                ));
            }
            Some(Unrecorded::Claimed(plan)) => self.stopped_step(plan, from)?,
            None if self.live.is_none() => return Ok(Replay::Quiet),
            None => {
                let m = self.m;
                let before = m.prints.borrow().len();
                let expanded = self.liveness_step(from)?;
                // TLC prints them after the trace and its finalizers, before the call-stack
                // replay
                m.liveness_prints
                    .replace(m.prints.borrow_mut().split_off(before));
                expanded
            }
        };
        Ok(match expanded {
            Expansion::AtomFault {
                fault: AtomFault::Raised(_),
                ..
            } if keeps => Replay::Skipped,
            // TLC prints the call stack of a retry of the step after the trace, which words a
            // diagnostic only, and keeps the first failure's exit; the retry evaluates the
            // temporal PROPERTIES again, which changes nothing where they do nothing observable
            Expansion::AtomFault {
                fault: AtomFault::Raised(_),
                ..
            } if !self.exec.temporal.observable() => Replay::Quiet,
            Expansion::AtomFault {
                fault: AtomFault::Raised(_),
                ..
            } => {
                return Err(Fault::unsupported(
                    "a liveness atom raising after the search stopped, where TLC's retry of \
                     the step evaluates temporal PROPERTIES that print or write again",
                ));
            }
            // TLC reports the violation as a second error after the first one's trace
            Expansion::SafetyHit { .. } => {
                return Err(Fault::unsupported(
                    "a safety-temporal violation the liveness step met after the search \
                     stopped, which TLC reports as a second error",
                ));
            }
            Expansion::Complete
            | Expansion::AtomFault {
                fault: AtomFault::AfterEval(_),
                ..
            } => Replay::Quiet,
        })
    }

    /// Expands `level[win_start..win_end]` in parallel on `pool` and commits results in exact
    /// 1-worker parent/successor order using zero-allocation wire deduplication so already-seen
    /// duplicates are never deserialized.
    #[allow(clippy::too_many_arguments)]
    fn expand_window_par(
        &mut self,
        pool: &ParPool,
        level: &BudgetedVec<u32>,
        win_start: usize,
        win_end: usize,
        depth: u64,
        check_invs_on_kept: bool,
        next_level: &mut BudgetedVec<u32>,
        buf: &mut Vec<Option<Value>>,
    ) -> R<ParStep> {
        let base_ranked = pool.base_ranked;
        let atoms = &pool.base_atoms;
        let vars = self.prog.hir.vars.len();
        let mut fresh_parent = false;
        let mut parents_buf = Vec::with_capacity((win_end - win_start) * 64);
        let mut parent_ranges = Vec::with_capacity(win_end - win_start);
        for &id in &level[win_start..win_end] {
            let r = par::encode_state(
                &mut parents_buf,
                &self.nodes[id as usize].state,
                base_ranked,
                &mut fresh_parent,
            );
            parent_ranges.push(r);
        }
        if fresh_parent {
            return Ok(ParStep::FallbackSeq);
        }

        let mut results =
            pool.expand_window(parents_buf, parent_ranges, depth, check_invs_on_kept)?;

        for r in results.iter().flatten() {
            if r.interned_fresh {
                return Ok(ParStep::FallbackSeq);
            }
            let stops = r.next_error.is_some()
                || r.fault.is_some()
                || (r.count == 0 && self.prog.check_deadlock)
                || r.entries.iter().any(|e| match e {
                    SuccEntry::Kept { act_prop, .. } => !matches!(act_prop, Ok(None)),
                    SuccEntry::Pruned {
                        inv_breach,
                        act_prop,
                        ..
                    } => inv_breach.is_some() || !matches!(act_prop, Ok(None)),
                    SuccEntry::ConstraintBroken { .. } => true,
                });
            if stops {
                break;
            }
        }

        // Phase A2 (VIEW / SYMMETRY / level-dependent invariants): probe dedup in exact order
        // with zero deserialization to identify newly discovered states, then evaluate
        // invariants on them in parallel.
        let mut deferred_invs: HashMap<(usize, usize), InvResult> = HashMap::new();
        if !check_invs_on_kept && !self.props.invariants.is_empty() {
            type KeyEntry = (usize, std::ops::Range<usize>, std::ops::Range<usize>);
            let mut seen_key_slices: HashMap<u64, Vec<KeyEntry>> = HashMap::new();
            let mut seen_state_slices: HashMap<u64, Vec<(usize, std::ops::Range<usize>)>> =
                HashMap::new();
            let mut to_check_meta: Vec<(usize, usize)> = Vec::new();
            let mut inv_buf = Vec::new();
            let mut inv_ranges = Vec::new();
            let mut inv_fresh = false;
            let budget = self.m.budget();

            'probe: for (off, pr_opt) in results.iter().enumerate() {
                let Some(pr) = pr_opt else { break };
                let parent_id = level[win_start + off];
                let parent_state = &self.nodes[parent_id as usize].state;
                for (ei, entry) in pr.entries.iter().enumerate() {
                    match entry {
                        SuccEntry::Kept {
                            state,
                            derived_key,
                            hash,
                            act_prop,
                            ..
                        } => {
                            let s_wire = &pr.buf[state.clone()];
                            let is_new = match derived_key {
                                Some(k_range) => {
                                    let k_wire = &pr.buf[k_range.clone()];
                                    let mut dup = false;
                                    let mut err: Option<Fault> = None;
                                    if self
                                        .seen
                                        .table
                                        .find(*hash, |&j| {
                                            match par::wire_eq_key(
                                                k_wire,
                                                s_wire,
                                                parent_state,
                                                &self.seen.keys[j as usize],
                                                atoms,
                                                &self.prog.interner,
                                                budget,
                                            ) {
                                                Ok(b) => b,
                                                Err(e) => {
                                                    err = Some(e);
                                                    false
                                                }
                                            }
                                        })
                                        .is_some()
                                    {
                                        dup = true;
                                    }
                                    if let Some(e) = err {
                                        return Err(e);
                                    }
                                    if !dup {
                                        let bucket = seen_key_slices.entry(*hash).or_default();
                                        let mut same_in_win = false;
                                        for (po, kr, sr) in bucket.iter() {
                                            let prev = results[*po].as_ref().expect("probed");
                                            let prev_parent =
                                                &self.nodes[level[win_start + *po] as usize].state;
                                            let prev_st = par::decode_state(
                                                &prev.buf[sr.clone()],
                                                Some(prev_parent),
                                                vars,
                                                atoms,
                                                &self.prog.interner,
                                                budget,
                                            )?;
                                            let mut id_fn = |v: Value| Ok(v);
                                            let prev_k = par::decode_key_pooled(
                                                &prev.buf[kr.clone()],
                                                &prev_st,
                                                atoms,
                                                &self.prog.interner,
                                                budget,
                                                &mut id_fn,
                                            )?;
                                            if par::wire_eq_key(
                                                k_wire,
                                                s_wire,
                                                parent_state,
                                                &prev_k,
                                                atoms,
                                                &self.prog.interner,
                                                budget,
                                            )? {
                                                same_in_win = true;
                                                break;
                                            }
                                        }
                                        if same_in_win {
                                            dup = true;
                                        } else {
                                            bucket.push((off, k_range.clone(), state.clone()));
                                        }
                                    }
                                    !dup
                                }
                                None => {
                                    let s_wire = &pr.buf[state.clone()];
                                    let mut dup = false;
                                    let mut err: Option<Fault> = None;
                                    if self
                                        .seen
                                        .table
                                        .find(*hash, |&j| {
                                            match par::wire_eq_state(
                                                s_wire,
                                                parent_state,
                                                &self.nodes[j as usize].state,
                                                atoms,
                                                &self.prog.interner,
                                                budget,
                                            ) {
                                                Ok(b) => b,
                                                Err(e) => {
                                                    err = Some(e);
                                                    false
                                                }
                                            }
                                        })
                                        .is_some()
                                    {
                                        dup = true;
                                    }
                                    if let Some(e) = err {
                                        return Err(e);
                                    }
                                    if !dup {
                                        let bucket = seen_state_slices.entry(*hash).or_default();
                                        let mut same_in_win = false;
                                        for (po, sr) in bucket.iter() {
                                            let prev = results[*po].as_ref().expect("probed");
                                            let prev_parent =
                                                &self.nodes[level[win_start + *po] as usize].state;
                                            let prev_st = par::decode_state(
                                                &prev.buf[sr.clone()],
                                                Some(prev_parent),
                                                vars,
                                                atoms,
                                                &self.prog.interner,
                                                budget,
                                            )?;
                                            if par::wire_eq_state(
                                                s_wire,
                                                parent_state,
                                                &prev_st,
                                                atoms,
                                                &self.prog.interner,
                                                budget,
                                            )? {
                                                same_in_win = true;
                                                break;
                                            }
                                        }
                                        if same_in_win {
                                            dup = true;
                                        } else {
                                            bucket.push((off, state.clone()));
                                        }
                                    }
                                    !dup
                                }
                            };
                            if is_new {
                                let r = par::materialize_wire_state(
                                    &pr.buf[state.clone()],
                                    parent_state,
                                    vars,
                                    base_ranked,
                                    &mut inv_fresh,
                                    &mut inv_buf,
                                );
                                to_check_meta.push((off, ei));
                                inv_ranges.push(r);
                            }
                            if !matches!(act_prop, Ok(None)) {
                                break 'probe;
                            }
                        }
                        SuccEntry::Pruned {
                            inv_breach,
                            act_prop,
                            ..
                        } => {
                            if inv_breach.is_some() || !matches!(act_prop, Ok(None)) {
                                break 'probe;
                            }
                        }
                        SuccEntry::ConstraintBroken { .. } => break 'probe,
                    }
                }
                if pr.next_error.is_some()
                    || pr.fault.is_some()
                    || (pr.count == 0 && self.prog.check_deadlock)
                {
                    break;
                }
            }
            if inv_fresh {
                return Ok(ParStep::FallbackSeq);
            }
            if !to_check_meta.is_empty() {
                let inv_out = pool.check_invs(inv_buf, inv_ranges, depth + 1)?;
                for ((off, ei), res_opt) in to_check_meta.into_iter().zip(inv_out) {
                    let Some(res) = res_opt else { break };
                    if matches!(res, InvResult::InternedFresh) {
                        return Ok(ParStep::FallbackSeq);
                    }
                    let stop_here = !matches!(res, InvResult::Ok(None));
                    deferred_invs.insert((off, ei), res);
                    if stop_here {
                        break;
                    }
                }
            }
        }

        // Phase B: deterministic commit in exact 1-worker parent/successor order.
        // Seen duplicates are matched directly against `self.seen` with zero deserialization!
        enum EarlyStop {
            Failure(Box<Failure>, u32),
            Fault(Fault),
        }
        let mut early_stop: Option<EarlyStop> = None;
        let budget = self.m.budget();

        // close the previous parent at the next boundary, including an early stop
        let mut parent_start = None;
        'commit: for (off, slot) in results.iter_mut().enumerate().take(win_end - win_start) {
            let at = win_start + off;
            let i = level[at];
            let Some(pr) = slot.take() else {
                break;
            };
            if let Some(start) = parent_start.replace(self.nodes.len()) {
                self.record_outdegree(start);
            }
            let pbuf = &pr.buf;
            let parent_state = self.nodes[i as usize].state.clone();
            let mut committed_count = 0u64;

            for (ei, entry) in pr.entries.into_iter().enumerate() {
                committed_count += 1;
                match entry {
                    SuccEntry::ConstraintBroken {
                        action,
                        message,
                        cause,
                        vars: pvars_r,
                        label,
                    } => {
                        let partial_vars: Rc<[Option<Value>]> = pvars_r
                            .iter()
                            .map(|opt| {
                                opt.as_ref()
                                    .map(|r| {
                                        par::decode_value(
                                            &pbuf[r.clone()],
                                            atoms,
                                            &self.prog.interner,
                                            budget,
                                        )
                                    })
                                    .transpose()
                            })
                            .collect::<R<Vec<_>>>()?
                            .into();
                        let lbl =
                            par::decode_label(pbuf, &label, atoms, &self.prog.interner, budget)?;
                        self.stats.generated += committed_count;
                        self.stats.queue = (level.len() - at - 1 + next_level.len()) as u64;
                        early_stop = Some(EarlyStop::Failure(
                            Box::new(Failure::Next(Broken {
                                from: i,
                                action: Some(Rc::from(action.as_str())),
                                message,
                                cause,
                                successor: Some((partial_vars, lbl)),
                                then_deadlocked: false,
                            })),
                            i,
                        ));
                        break 'commit;
                    }
                    SuccEntry::Kept {
                        state: state_r,
                        derived_key,
                        hash,
                        action,
                        inv_breach,
                        act_prop,
                    } => {
                        let s_wire = &pbuf[state_r.clone()];
                        // Zero-allocation probe against `self.seen` first!
                        let mut probe_err: Option<Fault> = None;
                        let found_seen = match &derived_key {
                            Some(k_r) => {
                                let k_wire = &pbuf[k_r.clone()];
                                self.seen
                                    .table
                                    .find(hash, |&j| {
                                        match par::wire_eq_key(
                                            k_wire,
                                            s_wire,
                                            &parent_state,
                                            &self.seen.keys[j as usize],
                                            atoms,
                                            &self.prog.interner,
                                            budget,
                                        ) {
                                            Ok(b) => b,
                                            Err(e) => {
                                                probe_err = Some(e);
                                                false
                                            }
                                        }
                                    })
                                    .copied()
                            }
                            None => self
                                .seen
                                .table
                                .find(hash, |&j| {
                                    match par::wire_eq_state(
                                        s_wire,
                                        &parent_state,
                                        &self.nodes[j as usize].state,
                                        atoms,
                                        &self.prog.interner,
                                        budget,
                                    ) {
                                        Ok(b) => b,
                                        Err(e) => {
                                            probe_err = Some(e);
                                            false
                                        }
                                    }
                                })
                                .copied(),
                        };
                        if let Some(e) = probe_err {
                            if self.m.memory.stopped().is_some() || self.out_of_time() {
                                return Err(e);
                            }
                            early_stop = Some(EarlyStop::Fault(e));
                            break 'commit;
                        }

                        let went_id = if found_seen.is_some() {
                            None
                        } else {
                            // Only decode & recursively pool-intern newly discovered states!
                            let gate = &self.m.memory;
                            let interner = &self.prog.interner;
                            let pooled = {
                                let pool_ref = &mut self.pool;
                                let mut intern = |v: Value| pool_ref.intern_budgeted(v, gate);
                                par::decode_state_pooled(
                                    s_wire,
                                    Some(&parent_state),
                                    vars,
                                    atoms,
                                    interner,
                                    budget,
                                    &mut intern,
                                )?
                            };
                            // Restore TLC's `Listed` marker on filters held inside a kept state
                            // only when no VIEW is active; under VIEW, TLC does not fingerprint
                            // state variables outside the VIEW key (and any state holding a
                            // filter under VIEW falls back to sequential expansion).
                            if self.prog.plan.view.is_none() {
                                pooled.iter().for_each(value::fingerprinted);
                            }
                            let key_val = match &derived_key {
                                Some(k_r) => {
                                    let pool_ref = &mut self.pool;
                                    let mut intern = |v: Value| pool_ref.intern_budgeted(v, gate);
                                    let k = par::decode_key_pooled(
                                        &pbuf[k_r.clone()],
                                        &pooled,
                                        atoms,
                                        interner,
                                        budget,
                                        &mut intern,
                                    )?;
                                    if self.prog.plan.view.is_some() {
                                        value::fingerprinted(&k);
                                    }
                                    Some(k)
                                }
                                None => None,
                            };
                            let lbl = par::decode_label(
                                pbuf,
                                &action,
                                atoms,
                                &self.prog.interner,
                                budget,
                            )?;
                            self.room(Some(next_level))?;
                            let id = self.keep(Node {
                                state: pooled,
                                parent: Some(i),
                                action: Some(lbl),
                                level: depth + 1,
                            })?;
                            if let Some(k) = key_val {
                                self.seen.keys.push_within_capacity(k);
                            }
                            let Search { nodes, seen, .. } = self;
                            let Seen { table, keys } = seen;
                            table.insert_unique(hash, id, |&j| Seen::hash_of(keys, nodes, j));
                            next_level.push_within_capacity(id);
                            Some(id)
                        };

                        let breach_opt = if went_id.is_none() {
                            None
                        } else if check_invs_on_kept {
                            inv_breach
                        } else {
                            match deferred_invs.remove(&(off, ei)) {
                                Some(InvResult::Ok(b)) => b,
                                Some(InvResult::Fault(sf)) => {
                                    if matches!(sf, SendFault::Memory(_) | SendFault::Limit) {
                                        return Err(self.apply_send_fault(sf));
                                    }
                                    early_stop = Some(EarlyStop::Fault(self.apply_send_fault(sf)));
                                    break 'commit;
                                }
                                Some(InvResult::InternedFresh) => {
                                    return Err(Fault::unsupported(
                                        "unexpected fresh string in deferred invariant check",
                                    ));
                                }
                                None => None,
                            }
                        };
                        if let Some((k, sb)) = breach_opt {
                            let breach = sb;
                            let at_fail = match went_id {
                                Some(id) => At::Kept(id),
                                None => At::Seen {
                                    parent: i,
                                    state: par::decode_state(
                                        s_wire,
                                        Some(&parent_state),
                                        vars,
                                        atoms,
                                        &self.prog.interner,
                                        budget,
                                    )?,
                                    action: par::decode_label(
                                        pbuf,
                                        &action,
                                        atoms,
                                        &self.prog.interner,
                                        budget,
                                    )?,
                                },
                            };
                            self.stats.generated += committed_count;
                            let queued = next_level.len() - usize::from(went_id.is_some());
                            self.stats.queue = (level.len() - at - 1 + queued) as u64;
                            early_stop = Some(EarlyStop::Failure(
                                Box::new(Failure::Invariant(k, at_fail, breach)),
                                i,
                            ));
                            break 'commit;
                        }
                        match act_prop {
                            Ok(None) => {}
                            Ok(Some((k, sb))) => {
                                let at_fail = match went_id {
                                    Some(id) => At::Kept(id),
                                    None => At::Seen {
                                        parent: i,
                                        state: par::decode_state(
                                            s_wire,
                                            Some(&parent_state),
                                            vars,
                                            atoms,
                                            &self.prog.interner,
                                            budget,
                                        )?,
                                        action: par::decode_label(
                                            pbuf,
                                            &action,
                                            atoms,
                                            &self.prog.interner,
                                            budget,
                                        )?,
                                    },
                                };
                                self.stats.generated += committed_count;
                                let queued = next_level.len() - usize::from(went_id.is_some());
                                self.stats.queue = (level.len() - at - 1 + queued) as u64;
                                let fail = match sb {
                                    Breach::False => {
                                        Failure::Property(PropertyKind::Action, k, at_fail)
                                    }
                                    Breach::Error { message, raised } => {
                                        Failure::ActionPropertyError {
                                            k,
                                            at: at_fail,
                                            message,
                                            raised,
                                        }
                                    }
                                };
                                early_stop = Some(EarlyStop::Failure(Box::new(fail), i));
                                break 'commit;
                            }
                            Err(sf) => {
                                if matches!(sf, SendFault::Memory(_) | SendFault::Limit) {
                                    return Err(self.apply_send_fault(sf));
                                }
                                early_stop = Some(EarlyStop::Fault(self.apply_send_fault(sf)));
                                break 'commit;
                            }
                        }
                        self.within_limits()?;
                    }
                    SuccEntry::Pruned {
                        state: state_r,
                        action,
                        inv_breach,
                        act_prop,
                    } => {
                        if let Some((k, sb)) = inv_breach {
                            let state_list = par::decode_state(
                                &pbuf[state_r],
                                Some(&parent_state),
                                vars,
                                atoms,
                                &self.prog.interner,
                                budget,
                            )?;
                            let lbl = par::decode_label(
                                pbuf,
                                &action,
                                atoms,
                                &self.prog.interner,
                                budget,
                            )?;
                            let breach = sb;
                            self.stats.generated += committed_count;
                            self.stats.queue = (level.len() - at - 1 + next_level.len()) as u64;
                            early_stop = Some(EarlyStop::Failure(
                                Box::new(Failure::Invariant(
                                    k,
                                    At::Pruned {
                                        parent: Some(i),
                                        state: state_list,
                                        action: Some(lbl),
                                    },
                                    breach,
                                )),
                                i,
                            ));
                            break 'commit;
                        }
                        match act_prop {
                            Ok(None) => {}
                            Ok(Some((k, sb))) => {
                                let state_list = par::decode_state(
                                    &pbuf[state_r],
                                    Some(&parent_state),
                                    vars,
                                    atoms,
                                    &self.prog.interner,
                                    budget,
                                )?;
                                let lbl = par::decode_label(
                                    pbuf,
                                    &action,
                                    atoms,
                                    &self.prog.interner,
                                    budget,
                                )?;
                                self.stats.generated += committed_count;
                                self.stats.queue = (level.len() - at - 1 + next_level.len()) as u64;
                                let at_fail = At::Pruned {
                                    parent: Some(i),
                                    state: state_list,
                                    action: Some(lbl),
                                };
                                let fail = match sb {
                                    Breach::False => {
                                        Failure::Property(PropertyKind::Action, k, at_fail)
                                    }
                                    Breach::Error { message, raised } => {
                                        Failure::ActionPropertyError {
                                            k,
                                            at: at_fail,
                                            message,
                                            raised,
                                        }
                                    }
                                };
                                early_stop = Some(EarlyStop::Failure(Box::new(fail), i));
                                break 'commit;
                            }
                            Err(sf) => {
                                if matches!(sf, SendFault::Memory(_) | SendFault::Limit) {
                                    return Err(self.apply_send_fault(sf));
                                }
                                early_stop = Some(EarlyStop::Fault(self.apply_send_fault(sf)));
                                break 'commit;
                            }
                        }
                        self.within_limits()?;
                    }
                }
            }

            if let Some(sf) = pr.fault {
                if matches!(sf, SendFault::Memory(_) | SendFault::Limit) {
                    return Err(self.apply_send_fault(sf));
                }
                early_stop = Some(EarlyStop::Fault(self.apply_send_fault(sf)));
                break 'commit;
            }
            if let Some(b) = pr.next_error {
                self.stats.generated += pr.count;
                self.stats.queue = (level.len() - at - 1 + next_level.len()) as u64;
                let successor = match (b.partial_vars, b.partial_label) {
                    (Some(vs), Some(lbl)) => {
                        let pvars: Rc<[Option<Value>]> = vs
                            .iter()
                            .map(|opt| {
                                opt.as_ref()
                                    .map(|r| {
                                        par::decode_value(
                                            &pbuf[r.clone()],
                                            atoms,
                                            &self.prog.interner,
                                            budget,
                                        )
                                    })
                                    .transpose()
                            })
                            .collect::<R<Vec<_>>>()?
                            .into();
                        let plbl =
                            par::decode_label(pbuf, &lbl, atoms, &self.prog.interner, budget)?;
                        Some((pvars, plbl))
                    }
                    _ => None,
                };
                let then_deadlocked = self.raised_first(pr.count, b.cause);
                early_stop = Some(EarlyStop::Failure(
                    Box::new(Failure::Next(Broken {
                        from: i,
                        action: b.action.map(|a| Rc::from(a.as_str())),
                        message: b.message,
                        cause: b.cause,
                        successor,
                        then_deadlocked,
                    })),
                    i,
                ));
                break 'commit;
            }

            self.stats.generated += pr.count;
            self.stats.queue = (level.len() - at - 1 + next_level.len()) as u64;
            if pr.count == 0 && self.prog.check_deadlock && self.checks == Checks::All {
                early_stop = Some(EarlyStop::Failure(Box::new(Failure::Deadlock(i)), i));
                break 'commit;
            }
            self.within_limits()?;
        }

        if let Some(start) = parent_start {
            self.record_outdegree(start);
        }
        if let Some(stop) = early_stop {
            match stop {
                EarlyStop::Fault(err) => return Err(err),
                EarlyStop::Failure(f, parent_id) => {
                    let f = *f;
                    let s = self.nodes[parent_id as usize].state.clone();
                    let decision = self.recover_failure(&f, false)?;
                    let stack = self.liveness_replay(&f, parent_id)?;
                    let replay = self.replay(
                        parent_id,
                        &s,
                        depth,
                        buf,
                        Diagnostic {
                            failure: &f,
                            decision: &decision.decided,
                            stack,
                        },
                    )?;
                    return Ok(ParStep::Done(Box::new(
                        self.failed_after(f, replay, decision)?,
                    )));
                }
            }
        }

        Ok(ParStep::Continue)
    }

    fn record_outdegree(&self, start: usize) {
        if self.checks == Checks::All && self.replay.as_ref().is_none_or(|w| w.continued.is_some())
        {
            self.m
                .messages
                .borrow_mut()
                .outdegree
                .get_or_insert_with(Default::default)
                .record(self.nodes.len() - start);
        }
    }

    fn apply_send_fault(&mut self, sf: SendFault) -> Fault {
        match sf {
            SendFault::Memory(why) => self.m.memory.refuse(why),
            SendFault::Limit => {
                let why = self.limits.passed();
                self.limit = Some(why.clone());
                Fault::Unsupported(why)
            }
            SendFault::Unsupported(w) => Fault::Unsupported(w),
            SendFault::MaybeEval(w) => Fault::MaybeEval(w),
        }
    }

    /// Checks initial state `t` as TLC does when Init generates it, keeping it in `level`
    /// unless the CONSTRAINT prunes it or it was seen
    /// `invariants_hold` when a parallel Init's worker found every invariant TRUE on `t`
    fn initial(
        &mut self,
        t: List<Value>,
        level: &mut BudgetedVec<u32>,
        invariants_hold: bool,
        tableau_prints: &mut Vec<std::ops::Range<usize>>,
    ) -> R<Initial> {
        if self.prog.uses_trace {
            let rec = self.m.state_record(&t)?;
            *self.m.trace_prefix.borrow_mut() = Some(vec![rec]);
        }
        let r = self.initial_inner(t, level, invariants_hold, tableau_prints);
        if self.prog.uses_trace {
            *self.m.trace_prefix.borrow_mut() = None;
        }
        r
    }

    fn initial_inner(
        &mut self,
        t: List<Value>,
        level: &mut BudgetedVec<u32>,
        invariants_hold: bool,
        tableau_prints: &mut Vec<std::ops::Range<usize>>,
    ) -> R<Initial> {
        // an error evaluating the CONSTRAINT or VIEW of an initial state stops the run as
        // one computing Init does; an unsorted set in a state variable fails both
        // `fingerPrint()` and `errState.toString()`, throwing uncaught (exit 255)
        let kept = match self.in_model(None, St::Full(&t), 1, &Known::NONE)? {
            InModel::Kept => {
                for v in t.iter() {
                    if let Some(err) = value::unprintable_initial(v, self.m.budget()) {
                        return Ok(Initial::Unprintable(err.to_string()));
                    }
                }
                match self.derived_key(State::Built(&t), 1) {
                    Ok(d) => Some(d),
                    Err(f)
                        if self.prog.plan.view.is_none()
                            && self.prog.plan.symmetry.is_none()
                            && self.prog.fingerprint_source.is_some()
                            && t.len() == 1
                            && matches!(&t[0], Value::Lazy(l) if matches!(**l, value::Lazy::Product(_) | value::Lazy::FunSet(..) | value::Lazy::RecSet(_) | value::Lazy::Subset(_)))
                            && matches!(f, Fault::Eval(_)) =>
                    {
                        let Value::Lazy(l) = &t[0] else {
                            unreachable!()
                        };
                        let shown = match &**l {
                            value::Lazy::Product(sets) => format!(
                                "({})",
                                sets.iter()
                                    .map(ToString::to_string)
                                    .collect::<Vec<_>>()
                                    .join(r" \X ")
                            ),
                            value::Lazy::FunSet(d, c) => format!("[{d} -> {c}]"),
                            value::Lazy::RecSet(fields) => format!(
                                "[{}]",
                                fields
                                    .iter()
                                    .map(|(k, v)| format!("{}: {v}", k.as_str()))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            ),
                            value::Lazy::Subset(base) => format!("SUBSET {base}"),
                            _ => unreachable!(),
                        };
                        let state = format!("{} = {shown}", self.prog.hir.vars[0]);
                        self.m
                            .init_diagnostic
                            .replace(Some(InitDiagnostic::Fingerprint {
                                state,
                                source: self.prog.fingerprint_source.clone().unwrap(),
                            }));
                        return Err(f);
                    }
                    Err(f)
                        if Raised::of(&f).is_some()
                            && t.iter().any(value::holds_unlisted_union) =>
                    {
                        return Ok(Initial::Unprintable(f.to_string()));
                    }
                    Err(f) => {
                        if self.prog.plan.view.is_some()
                            && let Some(a) = self.replay.as_deref_mut()
                        {
                            a.failed_view(State::Built(&t), None, &f)?;
                        }
                        return Err(f);
                    }
                }
            }
            InModel::Pruned => None,
            InModel::NotBoolean(_, why) => {
                return Ok(Initial::Raised(why, Raised::NotBoolean));
            }
        };
        if kept.is_none()
            && let Some(a) = self.replay.as_deref_mut()
        {
            a.candidate(State::Built(&t), None, claim::Admission::Pruned)?;
        }
        let (at, t) = match kept {
            Some(derived) => {
                let norm = derived.state.clone();
                self.room(Some(level))?;
                let admitted = self.admit(State::Built(&t), derived, None, || None, 1)?;
                if let Some(a) = self.replay.as_deref_mut() {
                    a.candidate(State::Built(&t), None, admitted.disposition())?;
                }
                let id = match admitted {
                    Admitted::New(id) => id,
                    Admitted::Seen(id) => {
                        if let Some(g) = &mut self.live
                            && g.view
                        {
                            g.check_alias(self.m, id, norm.as_ref().unwrap_or(&t))?;
                        }
                        return Ok(Initial::Checked(None));
                    }
                };
                level.push_within_capacity(id);
                if let Some(g) = &mut self.live {
                    self.m.level.set(1);
                    let start = self.m.prints.borrow().len();
                    let result = g.init_state(self.m, id, &self.nodes[id as usize].state)?;
                    let end = self.m.prints.borrow().len();
                    if end > start {
                        tableau_prints.push(start..end);
                    }
                    if let Some((atom, err)) = result {
                        let error = TlcError::of(err.fault()).ok_or_else(|| err.fault().clone())?;
                        return Ok(Initial::LiveError(InitAtomError {
                            state: id,
                            atom,
                            error,
                        }));
                    }
                }
                (At::Kept(id), norm.unwrap_or(t))
            }
            None => (
                At::Pruned {
                    parent: None,
                    state: t.clone(),
                    action: None,
                },
                t,
            ),
        };
        if self.checks == Checks::Temporal {
            return Ok(Initial::Checked(None));
        }
        // TLC checks a new initial state's invariants, then the PROPERTY's state predicates;
        // a worker evaluated the invariants of a parallel Init's state as this would
        if self.cont.is_some() {
            // Under --continue, TLC checks every invariant of an initial state past a false
            // one (`CheckMode::Continue.invariant_scan`) and keeps going
            let scan = CheckMode::Continue.invariant_scan(true);
            for (k, inv) in self.props.invariants.iter().enumerate() {
                self.m.level.set(1);
                let name = &inv.name;
                match self
                    .m
                    .eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&t)))
                {
                    Ok(Value::Bool(true)) => {}
                    Ok(Value::Bool(false)) => {
                        let name = name.clone();
                        if let Some(w) = self.replay.as_deref_mut() {
                            w.violation(k, &name)?;
                        }
                        let step = (t.clone(), None, matches!(at, At::Pruned { .. }), None);
                        let decision = self.recovered(
                            std::slice::from_ref(&step),
                            TraceFailure::Invariant(InvariantSite::InitialState),
                            CheckEnd::Answered,
                        )?;
                        let mut trace = self.render(&[step], Head::Violated(&name))?;
                        trace.recovery = Some(decision);
                        let display = self.take_display();
                        if let Some(cont) = &mut self.cont {
                            cont.record(
                                crate::diag::ContinueKind::Invariant(name),
                                1,
                                (0, self.stats.generated.saturating_sub(1), 0),
                                None,
                                Some(trace),
                                display,
                            );
                        }
                        if scan == InvariantScan::FirstFailure {
                            break;
                        }
                    }
                    Ok(_) => {
                        let breach = Breach::Error {
                            message: CheckError::predicate(self.prog, inv.expr, name),
                            raised: Raised::NotBoolean,
                        };
                        return Ok(Initial::Checked(Some(Failure::Invariant(k, at, breach))));
                    }
                    Err(f) => {
                        if let Some(raised) = Raised::of(&f) {
                            let breach = Breach::Error {
                                message: CheckError::raised(f)?,
                                raised,
                            };
                            return Ok(Initial::Checked(Some(Failure::Invariant(k, at, breach))));
                        }
                        return Err(f);
                    }
                }
            }
        } else if invariants_hold {
            self.m.level.set(1);
        } else if let Some((k, breach)) = self.invariants(St::Full(&t), 1)? {
            return Ok(Initial::Checked(Some(Failure::Invariant(k, at, breach))));
        }
        Ok(Initial::Checked(self.init_properties(St::Full(&t))?.map(
            |(k, breach)| match breach {
                Breach::False => Failure::Property(PropertyKind::Initial, k, at),
                Breach::Error { message, raised } => Failure::InitPropertyError {
                    k,
                    at,
                    message,
                    raised,
                },
            },
        )))
    }

    fn take_display(&self) -> Option<crate::ContinueDisplay> {
        let f = self.finalizing.as_ref()?;
        let done = f.done.take()?;
        f.interrupted.set(None);
        let (display, stopped) = done.finalized.continued(self.m, done.before);
        // the checks of the failure the search stops at end the run
        *f.done.borrow_mut() = stopped.map(|finalized| CompletedDisplay {
            before: display.before,
            finalized,
            labels: BTreeMap::new(),
        });
        Some(display)
    }

    fn initial_result(&mut self, result: (Verdict, Option<Trace>)) -> R<(Verdict, Option<Trace>)> {
        use crate::diag::ContinueKind;
        let Some(mut cont) = self.cont.take() else {
            return Ok(result);
        };
        let (kind, depth) = match result.0 {
            Verdict::InvariantError {
                invariant,
                message,
                at: InvariantErrorAt::Initial(totals),
            } => (
                ContinueKind::InvariantError {
                    name: invariant,
                    message,
                    at: crate::diag::ContinueRaise::Initial(totals),
                },
                1,
            ),
            Verdict::InitError {
                message,
                at: InitStep::State(totals),
            } if !cont.is_empty() => (ContinueKind::InitError { message, totals }, 1),
            Verdict::InitError {
                message,
                at: InitStep::Predicate,
            } if !cont.is_empty() => (
                ContinueKind::InitError {
                    message,
                    totals: InitTotals::SoFar,
                },
                0,
            ),
            Verdict::InitError { .. } => return Ok(result),
            _ => return Err(mismatch()),
        };
        let mut snap = self.stats.clone();
        snap.depth = self.depth();
        cont.record(
            kind,
            depth,
            (0, self.stats.generated, 0),
            Some(snap),
            result.1,
            self.take_display(),
        );
        Ok((Verdict::Continued(cont.finish()), None))
    }

    fn replay_initial_invariants(
        &mut self,
        t: &List<Value>,
        pruned: bool,
    ) -> R<Option<(usize, Breach)>> {
        self.m.level.set(1);
        scan_invariants(self.m, self.props, St::Full(t), |name| {
            let Some(cont) = &mut self.cont else {
                return Ok(false);
            };
            if cont.shows_diagnostics() {
                let trace =
                    self.render(&[(t.clone(), None, pruned, None)], Head::Violated(name))?;
                self.cont
                    .as_mut()
                    .expect("continued replay")
                    .diagnostic(name.to_owned(), trace);
            }
            Ok(true)
        })
    }

    /// CallStackTool repeats Init with the registers and seen states of the first pass
    /// It forces initial checks even on repeats but adds only new states to LiveCheck
    fn replay_init(
        &mut self,
        cause: InitReplay,
        level: &mut BudgetedVec<u32>,
    ) -> R<(Verdict, Option<Trace>)> {
        enum Pass2 {
            Unprintable(String),
            InitError(CheckError, Raised),
            AtomError {
                atom: String,
                message: CheckError,
                raised: Raised,
            },
            InvError {
                k: usize,
                state: List<Value>,
                pruned: bool,
                message: CheckError,
                raised: Raised,
            },
            InitPropError {
                k: usize,
                message: CheckError,
                raised: Raised,
            },
        }
        let batch = self.deepens();
        if batch
            && matches!(
                cause,
                InitReplay::Check {
                    site: InitialSite::Invariant(_) | InitialSite::Property(_),
                    stored: true,
                    ..
                }
            )
        {
            return Err(Fault::unsupported(
                "evaluating an initial invariant or property failed on a kept state under --dfid, \
                 where TLC's second pass skips already-seen initial states and exits 0",
            ));
        }
        let prior_level = level.len() as u64;
        let (m, prog, init) = (self.m, self.prog, self.init);
        let prints_before = m.prints.borrow().len();
        m.start_diagnostic(DiagnosticPass::Init);
        let mut next = vec![None; prog.hir.vars.len()];
        let mut pass2_gen = 0u64;
        let mut pass2_past: Option<u64> = None;
        let mut pass2_stop: Option<Pass2> = None;
        let mut placed = None;
        let mut reported: Option<(InitReported, List<Value>)> = None;
        let mut unknown_source = false;
        m.level.set(0);
        let initial = if batch {
            let mut all = dfid::Batch::default();
            m.enter_stage(crate::eval::Stage::Init);
            let built = enumerate_init(
                m,
                init,
                &mut next,
                &mut Sink::Batch(&mut |vars, act| all.collect(m, vars, act)),
                None,
            );
            m.enter_stage(crate::eval::Stage::Search);
            match built {
                Ok(()) => {
                    let all = all.states();
                    pass2_gen = all.len() as u64;
                    Ok(Some(all))
                }
                Err(f) => Err(f),
            }
        } else {
            Ok(None)
        };
        let res = match initial {
            Err(f) => Err(f),
            Ok(initial) => {
                let this = &mut *self;
                let (pass2_gen, pass2_past, pass2_stop, reported, unknown_source) = (
                    &mut pass2_gen,
                    &mut pass2_past,
                    &mut pass2_stop,
                    &mut reported,
                    &mut unknown_source,
                );
                let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
                    if let Some(n) = pass2_past {
                        if batch {
                            return Ok(false);
                        }
                        *n += 1;
                        // a count cut short by a limit is not TLC's, so the limit stops the check
                        this.within_time()?;
                        return Ok(true);
                    }
                    let t = t.to_list();
                    if !batch {
                        *pass2_gen += 1;
                    }
                    if this.prog.uses_trace {
                        let rec = this.m.state_record(&t)?;
                        *this.m.trace_prefix.borrow_mut() = Some(vec![rec]);
                    }
                    let step_res = (|| -> R<bool> {
                        let kept = match this.in_model(None, St::Full(&t), 1, &Known::NONE) {
                            Ok(InModel::Kept) => true,
                            Ok(InModel::Pruned) => false,
                            Ok(InModel::NotBoolean(_, why)) => {
                                *pass2_stop = Some(Pass2::InitError(why, Raised::NotBoolean));
                                return Ok(false);
                            }
                            Err(f) => match Raised::of(&f) {
                                Some(r) => {
                                    let r = init_replayed(r, this.m.thrown(), unknown_source);
                                    *pass2_stop = Some(Pass2::InitError(CheckError::raised(f)?, r));
                                    if r.counts_past() {
                                        *pass2_past = Some(*pass2_gen);
                                        return Ok(true);
                                    }
                                    return Ok(false);
                                }
                                None => return Err(f),
                            },
                        };
                        if kept {
                            for v in t.iter() {
                                if let Some(err) = value::unprintable_initial(v, this.m.budget()) {
                                    *pass2_stop = Some(Pass2::Unprintable(err.to_string()));
                                    return Ok(false);
                                }
                            }
                            let derived = match this.derived_key(State::Built(&t), 1) {
                                Ok(d) => d,
                                Err(f)
                                    if Raised::of(&f).is_some()
                                        && t.iter().any(value::holds_unlisted_union) =>
                                {
                                    *pass2_stop = Some(Pass2::Unprintable(f.to_string()));
                                    return Ok(false);
                                }
                                Err(f) => match Raised::of(&f) {
                                    Some(r) => {
                                        let r = init_replayed(r, this.m.thrown(), unknown_source);
                                        *pass2_stop =
                                            Some(Pass2::InitError(CheckError::raised(f)?, r));
                                        if r.counts_past() {
                                            *pass2_past = Some(*pass2_gen);
                                            return Ok(true);
                                        }
                                        return Ok(false);
                                    }
                                    None => return Err(f),
                                },
                            };
                            this.room(Some(level))?;
                            let admitted =
                                this.admit(State::Built(&t), derived, None, || None, 1)?;
                            if let Admitted::New(new_id) = admitted {
                                level.push_within_capacity(new_id);
                                if let Some(g) = &mut this.live {
                                    this.m.level.set(1);
                                    if let Some((atom2, err2)) = g.init_state(
                                        this.m,
                                        new_id,
                                        &this.nodes[new_id as usize].state,
                                    )? {
                                        let message = CheckError::raised(err2.fault().clone())?;
                                        let raised = Raised::of(err2.fault())
                                            .ok_or_else(|| err2.fault().clone())?;
                                        *pass2_stop = Some(Pass2::AtomError {
                                            atom: atom2,
                                            message,
                                            raised,
                                        });
                                        if raised.counts_past() {
                                            *pass2_past = Some(*pass2_gen);
                                            return Ok(true);
                                        }
                                        return Ok(false);
                                    }
                                }
                            }
                        }
                        // Pass 2 runs with `forceChecks = true`, checking invariants and
                        // impliedInits on every state (seen or new, kept or pruned)
                        if this.checks != Checks::Temporal {
                            if let Some((k, breach)) = this.replay_initial_invariants(&t, !kept)? {
                                match breach {
                                    Breach::False => {
                                        let name = this.props.invariants[k].name.clone();
                                        *reported =
                                            Some((InitReported::Invariant(name), t.clone()));
                                        return Ok(false);
                                    }
                                    Breach::Error { message, raised } => {
                                        let raised =
                                            init_replayed(raised, this.m.thrown(), unknown_source);
                                        *pass2_stop = Some(Pass2::InvError {
                                            k,
                                            state: t.clone(),
                                            pruned: !kept,
                                            message,
                                            raised,
                                        });
                                        if raised.counts_past() {
                                            *pass2_past = Some(*pass2_gen);
                                            return Ok(true);
                                        }
                                        return Ok(false);
                                    }
                                }
                            }
                            if let Some((k, breach)) = this.init_properties(St::Full(&t))? {
                                match breach {
                                    Breach::False => {
                                        let name = this.props.init_props[k].name.clone();
                                        *reported = Some((InitReported::Property(name), t.clone()));
                                        return Ok(false);
                                    }
                                    Breach::Error { message, raised } => {
                                        let raised =
                                            init_replayed(raised, this.m.thrown(), unknown_source);
                                        *pass2_stop =
                                            Some(Pass2::InitPropError { k, message, raised });
                                        if raised.counts_past() {
                                            *pass2_past = Some(*pass2_gen);
                                            return Ok(true);
                                        }
                                        return Ok(false);
                                    }
                                }
                            }
                        }
                        this.within_limits()?;
                        Ok(true)
                    })();
                    // a callback stops enumeration with Ok(false), while Init's frames are still active
                    if let InitReplay::Check { site, fault, .. } = &cause
                        && let Some(stop) = pass2_stop.as_ref()
                    {
                        let (replayed_site, replayed_fault) = match stop {
                            Pass2::InitError(message, _) => (InitialSite::Admission, message),
                            Pass2::InvError { k, message, .. } => {
                                (InitialSite::Invariant(*k), message)
                            }
                            Pass2::InitPropError { k, message, .. } => {
                                (InitialSite::Property(*k), message)
                            }
                            _ => {
                                return Err(Fault::Internal(
                                    "a different error checking an initial state".into(),
                                ));
                            }
                        };
                        if replayed_site != *site || !fault.replayed_as(replayed_fault) {
                            return Err(Fault::Internal(
                                "a different failure replaying initial checks".into(),
                            ));
                        }
                        // a pass that goes past the error keeps pushing onto TLC's frozen stack
                        // an error of unknown source counts as TLC's only if no state follows it,
                        // where TLC stops there with nothing pushed
                        placed = Some(match pass2_past {
                            Some(_) if !*unknown_source => m.diagnostic_going_on(replayed_fault),
                            Some(_) | None => m.diagnostic_at(replayed_fault),
                        });
                    }
                    if this.prog.uses_trace {
                        *this.m.trace_prefix.borrow_mut() = None;
                    }
                    this.m.level.set(0);
                    step_res
                };
                if let Some(states) = initial {
                    for (values, act) in states {
                        let t = Succ::complete(&values).ok_or_else(mismatch)?;
                        if !emit(t, &act, &Known::NONE)? {
                            break;
                        }
                    }
                    Ok(())
                } else {
                    let mut sink = Sink::new(&mut emit);
                    m.enter_stage(crate::eval::Stage::Init);
                    let out = enumerate_init(m, init, &mut next, &mut sink, None);
                    m.enter_stage(crate::eval::Stage::Search);
                    out
                }
            }
        };
        if let Some(d) = placed.as_mut() {
            m.keep_frozen_pushes(d);
        }
        let caught = m.finish_diagnostic();
        // a limit or the memory gate stopped the second pass, whose counts are then not TLC's
        let res = match res {
            Err(f) if self.stopped_short() => return Err(f.fault),
            res => res,
        };
        if unknown_source {
            // TLC goes past the error, counting every initial state after it, only when the
            // pass built the value it applied to, so its totals are known only where Init
            // gives no state after it
            if res.is_err() || pass2_past != Some(pass2_gen) {
                return Err(Fault::unsupported(
                    "an error checking an initial state, on a value whose source the \
                     interpreter does not track, where Init gives more initial states after it \
                     and TLC counts them only when its second pass built that value",
                ));
            }
            pass2_past = None;
            match pass2_stop.as_mut() {
                Some(
                    Pass2::InitError(_, raised)
                    | Pass2::AtomError { raised, .. }
                    | Pass2::InvError { raised, .. }
                    | Pass2::InitPropError { raised, .. },
                ) => *raised = Raised::Runtime,
                Some(Pass2::Unprintable(_)) | None => {}
            }
        }
        let live = match cause {
            InitReplay::Check { context, .. } => {
                if let Err(f) = res {
                    return Err(f.fault);
                }
                let expected_level = if batch { prior_level } else { self.stats.queue };
                if pass2_gen != self.stats.generated || level.len() as u64 != expected_level {
                    return Err(Fault::Internal(
                        "different counts replaying initial checks".into(),
                    ));
                }
                m.init_diagnostic.replace(Some(InitDiagnostic::Evaluation {
                    context,
                    diagnostic: placed.ok_or_else(|| {
                        Fault::Internal("an initial check that did not fail again".into())
                    })?,
                    prints: m.prints.borrow_mut().split_off(prints_before),
                }));
                None
            }
            InitReplay::Evaluation(fault) => {
                // a different failure on replay can change TLC's diagnostic and exit
                match res {
                    Err(f) if f.fault.is_refusal() => return Err(f.fault),
                    Err(f)
                        if f.partial.is_none()
                            && TlcError::of(&f.fault).as_ref() == Some(&fault)
                            && pass2_stop.is_none() => {}
                    _ => {
                        return Err(Fault::unsupported(
                            "Init did not repeat its evaluation error",
                        ));
                    }
                }
                let prints = m.prints.borrow_mut().split_off(prints_before);
                let mut diagnostic = m.init_diagnostic.borrow_mut();
                if let Some(caught) = caught {
                    match diagnostic.as_mut() {
                        Some(InitDiagnostic::Predicate { stack, .. }) => {
                            if let DiagnosticStack::Nested(frames) = caught.stack {
                                *stack = frames;
                            }
                        }
                        None => {
                            *diagnostic = Some(InitDiagnostic::Evaluation {
                                context: Box::new(InitialContext::Predicate),
                                diagnostic: caught,
                                prints: Vec::new(),
                            })
                        }
                        _ => {}
                    }
                }
                match diagnostic.as_mut() {
                    Some(
                        InitDiagnostic::Predicate { prints: lines, .. }
                        | InitDiagnostic::Evaluation { prints: lines, .. },
                    ) => *lines = prints,
                    None | Some(InitDiagnostic::Fingerprint { .. }) => {
                        return Err(Fault::unsupported(
                            "a fingerprint error while replaying Init",
                        ));
                    }
                }
                self.stats.generated = pass2_gen;
                return Ok((
                    Verdict::InitError {
                        message: CheckError::Raised(fault),
                        at: InitStep::Predicate,
                    },
                    None,
                ));
            }
            InitReplay::Live {
                error,
                first,
                tableau_prints,
            } => {
                // only new states enter the tableau, so its original lines never repeat
                let mut prints = m.prints.borrow_mut();
                let mut repeated = 0;
                let mut start = first;
                for span in tableau_prints
                    .into_iter()
                    .chain(std::iter::once(prints_before..prints_before))
                {
                    let at = prints_before + repeated;
                    let count = span.start - start;
                    if prints.get(at..at + count) != Some(&prints[start..span.start]) {
                        return Err(Fault::unsupported(
                            "a retry of Init that printed otherwise than its first pass",
                        ));
                    }
                    repeated += count;
                    start = span.end;
                }
                prints.drain(prints_before..prints_before + repeated);
                Some(error)
            }
        };
        self.stats.queue = if batch { 0 } else { level.len() as u64 };
        if let Some(stop) = pass2_stop {
            self.stats.generated = pass2_gen;
            let all_initial = pass2_past.filter(|_| res.is_ok());
            return Ok(match stop {
                Pass2::Unprintable(message) => (
                    Verdict::InitError {
                        message: CheckError::Unprintable(message),
                        at: InitStep::Unprintable,
                    },
                    None,
                ),
                Pass2::InitError(message, r) => (
                    Verdict::InitError {
                        message,
                        at: InitStep::State(r.totals(pass2_gen, all_initial)),
                    },
                    None,
                ),
                Pass2::AtomError {
                    atom,
                    message,
                    raised,
                } => (
                    Verdict::InitPropertyError {
                        atom,
                        message,
                        totals: raised.totals(pass2_gen, all_initial),
                    },
                    None,
                ),
                Pass2::InitPropError { k, message, raised } => (
                    Verdict::InitPropertyError {
                        atom: self.props.init_props[k].atom(),
                        message,
                        totals: raised.totals(pass2_gen, all_initial),
                    },
                    None,
                ),
                Pass2::InvError {
                    k,
                    state,
                    pruned,
                    message,
                    raised,
                } => {
                    let name = self.props.invariants[k].name.clone();
                    let t =
                        self.render(&[(state, None, pruned, None)], Head::InvariantError(&name))?;
                    (
                        Verdict::InvariantError {
                            invariant: name,
                            message,
                            at: InvariantErrorAt::Initial(raised.totals(pass2_gen, all_initial)),
                        },
                        Some(t),
                    )
                }
            });
        }
        if let Err(f) = res {
            return match f.fault {
                Fault::Eval(message)
                | Fault::Method(message)
                | Fault::Sourced(message)
                | Fault::Undefined(message)
                    if f.partial.is_some() =>
                {
                    let partial = f.partial.unwrap();
                    let last = (Rc::from(partial.vars), None, false);
                    let t = self.render_with(&[], Some(&last), Head::InitIncomplete)?;
                    // TLC's DoInitFunctor increments numOfGenStates before checking allAssigned()
                    self.stats.generated = pass2_gen + 1;
                    Ok((
                        Verdict::InitError {
                            message: CheckError::Incomplete(message),
                            at: InitStep::Incomplete,
                        },
                        Some(t),
                    ))
                }
                fault if fault.is_tlc_error() => {
                    self.stats.generated = pass2_gen;
                    Ok((
                        Verdict::InitError {
                            message: CheckError::raised(fault)?,
                            at: InitStep::Predicate,
                        },
                        None,
                    ))
                }
                u => Err(u),
            };
        }
        // TLC resets numberOfInitialStates before Pass 2 and increments it on every emitted
        // initial state, including duplicates and CONSTRAINT-pruned states
        self.stats.generated = pass2_gen;
        let InitAtomError { state, atom, error } =
            live.ok_or_else(|| recovery("initial check did not repeat"))?;
        // doInit retains errState for runtime and fingerprint errors, but an EvalException
        // escapes before the functor can return its state to the model checker
        let core = Raised::of(&error.to_fault()).and_then(Raised::kind) == Some(RaisedKind::Core);
        // the second pass prints the state it found failing a check, past the error's own
        let shown = match &reported {
            Some((check, state)) => Some((
                state.clone(),
                match check {
                    InitReported::Invariant(name) => Head::Violated(name),
                    InitReported::Property(name) => Head::Property(PropertyKind::Initial, name),
                },
            )),
            None if core => Some((
                self.nodes[state as usize].state.clone(),
                Head::InitTemporal(&atom),
            )),
            None => None,
        };
        let trace = shown
            .map(|(state, head)| self.render(&[(state, None, false, None)], head))
            .transpose()?;
        let reported = reported.map(|(check, _)| check);
        Ok((
            Verdict::InitTemporalError {
                atom,
                error,
                reported,
                totals: InitTotals::SoFar,
            },
            trace,
        ))
    }

    /// Checks successor `t` of kept state `i` as TLC does when it generates it: a state the
    /// CONSTRAINT or ACTION_CONSTRAINT prunes, at TLC level `depth`, has its invariants
    /// checked each time, and a kept one the first time; `known` is what the enumeration
    /// asked of its CONSTRAINT. The successor is read where the enumeration holds it, and
    /// built only to keep it or show it in a trace
    #[allow(clippy::too_many_arguments)]
    fn successor(
        &mut self,
        i: u32,
        parent_at: u64,
        succ_seq: u64,
        s: &List<Value>,
        t: Succ<'_>,
        act: &crate::action::Act,
        known: &Known,
        depth: u64,
        next_level: &mut BudgetedVec<u32>,
    ) -> R<Option<Failure>> {
        if self.prog.uses_trace {
            let vals: Vec<Value> = t.iter().cloned().collect();
            let rec = self.m.state_record(&vals)?;
            if let Some(p) = self.m.trace_prefix.borrow_mut().as_mut() {
                p.push(rec);
            }
        }
        let res = self.successor_inner(i, parent_at, succ_seq, s, t, act, known, depth, next_level);
        if self.prog.uses_trace
            && let Some(p) = self.m.trace_prefix.borrow_mut().as_mut()
        {
            p.pop();
        }
        res
    }

    /// Matches the successor a constraint just raised on, one of action `split`, with the
    /// claimed one
    fn failed_constraint(&mut self, split: u64) -> R<()> {
        match self.replay.as_deref_mut() {
            Some(w) => w.generation(Some(split)),
            None => Ok(()),
        }
    }

    /// Builds the behavior prefix of state records from an initial state to kept state `id`.
    fn trace_records(&self, id: u32) -> R<Vec<Value>> {
        let mut chain = Vec::new();
        let mut cur = Some(id);
        while let Some(n) = cur {
            chain.push(n);
            cur = self.nodes[n as usize].parent;
        }
        chain.reverse();
        chain
            .into_iter()
            .map(|n| self.m.state_record(&self.nodes[n as usize].state))
            .collect()
    }

    #[allow(clippy::too_many_arguments)]
    fn successor_inner(
        &mut self,
        i: u32,
        parent_at: u64,
        succ_seq: u64,
        s: &List<Value>,
        t: Succ<'_>,
        act: &crate::action::Act,
        known: &Known,
        depth: u64,
        next_level: &mut BudgetedVec<u32>,
    ) -> R<Option<Failure>> {
        // TLC traces the successor a constraint failed to evaluate on, and exits by the Java
        // class of the exception as it does in Next: 255 for a standard module's
        // `EvalException` (`\div` by 0, `Head(<<>>)`), 75 for another error (an index outside
        // a tuple)
        let broken = |message: CheckError, cause| {
            Ok(Some(Failure::Next(Broken {
                from: i,
                action: Some(act.name.clone()),
                message,
                cause,
                successor: Some((t.iter().cloned().map(Some).collect(), act.label())),
                // a constraint's error comes after TLC generated the successor
                then_deadlocked: false,
            })))
        };
        let kept = match self.m.judge(Some(s), t.st(), depth, known, self.checks) {
            Ok(InModel::Kept) => true,
            Ok(InModel::Pruned) => false,
            Ok(InModel::NotBoolean(by, why)) => {
                self.failed_constraint(act.split())?;
                return broken(why, NextCause::ConstraintNotBoolean(by));
            }
            Err((by, fault)) => {
                let (message, cause) = CheckError::constraint(fault, by)?;
                self.failed_constraint(act.split())?;
                return broken(message, cause);
            }
        };
        /// Where the successor went, its state built only when a failure shows it
        enum Went {
            Pruned,
            Seen(u32),
            VerifiedRepeat(u64),
            Kept(u32),
        }
        let mut norm_t: Option<List<Value>> = None;
        let went = if kept {
            self.room(Some(next_level))?;
            let derived = match self.derived_key(State::Held(t), depth) {
                Ok(d) => d,
                Err(f) => {
                    if self.prog.plan.view.is_some()
                        && let Some(a) = self.replay.as_deref_mut()
                    {
                        a.failed_view(State::Held(t), Some(act.split()), &f)?;
                    }
                    return Err(f);
                }
            };
            norm_t = derived.state.clone();
            // a repeat can name a discovery outside the witness. Check its original
            // representative with the same key policy as the running search
            if let Some(w) = self.replay.as_deref()
                && w.continued.is_none()
                && let Some((discovery, prior)) = w.prior()?
            {
                let prior_key = self.derived_key(State::Built(&prior), depth)?;
                require(derived.same_state(State::Held(t), &prior_key, &prior))?;
                Went::VerifiedRepeat(discovery)
            } else {
                let admitted = self.admit(
                    State::Held(t),
                    derived,
                    Some(i),
                    || Some(act.label()),
                    depth,
                )?;
                match admitted {
                    Admitted::New(id) => {
                        next_level.push_within_capacity(id);
                        if let Some(g) = &mut self.graph {
                            let new = crate::diag::Went::New(&self.nodes[id as usize].state);
                            g.step(self.m, s, act, new)?;
                        }
                        Went::Kept(id)
                    }
                    Admitted::Seen(j) => {
                        if let Some(g) = &mut self.graph {
                            let seen = crate::diag::Went::Seen(&self.nodes[j as usize].state);
                            g.step(self.m, s, act, seen)?;
                        }
                        Went::Seen(j)
                    }
                }
            }
        } else {
            if let Some(g) = &mut self.graph {
                g.step(self.m, s, act, crate::diag::Went::Pruned)?;
            }
            Went::Pruned
        };
        if let Some(walk) = &mut self.dfid {
            match went {
                Went::Seen(id) => walk.successor(id as usize, ()),
                Went::Kept(id) => {
                    require(walk.discover() == id as usize)?;
                    walk.successor(id as usize, ());
                }
                Went::Pruned => {}
                Went::VerifiedRepeat(_) => return Err(mismatch()),
            }
        }
        if let Some(a) = self.replay.as_deref_mut() {
            a.candidate(
                State::Held(t),
                Some(act.split()),
                match went {
                    Went::Pruned => claim::Admission::Pruned,
                    Went::VerifiedRepeat(discovery) => claim::Admission::Seen { discovery },
                    Went::Seen(j) => claim::Admission::Seen {
                        discovery: u64::from(j),
                    },
                    Went::Kept(_) => claim::Admission::New,
                },
            )?;
        }
        let eff_st = match &norm_t {
            Some(v) => St::Full(v),
            None => t.st(),
        };
        let eff_list = || norm_t.clone().unwrap_or_else(|| t.to_list());
        let at = |went: &Went| match *went {
            Went::Kept(id) => At::Kept(id),
            Went::Pruned => At::Pruned {
                parent: Some(i),
                state: eff_list(),
                action: Some(act.label()),
            },
            Went::Seen(_) | Went::VerifiedRepeat(_) => At::Seen {
                parent: i,
                state: eff_list(),
                action: act.label(),
            },
        };
        // Worker includes a kept successor even when its own checks stop Next
        if let (Went::Kept(to) | Went::Seen(to), Some(g)) = (&went, &mut self.live) {
            let to = *to;
            if matches!(went, Went::Kept(_)) {
                g.admit_state(self.m, to, &self.nodes[to as usize].state, false)?;
            }
            // equal values can expose different representations through DOMAIN and ToString
            let concrete = g.view
                || (matches!(went, Went::Seen(_))
                    && !State::Held(t)
                        .values()
                        .zip(self.nodes[to as usize].state.iter())
                        .all(|(a, b)| a.identical(b)));
            g.edge(self.m, i, to, act.label(), concrete.then(eff_list))?;
        }
        if self.checks != Checks::Temporal {
            // TLC checks the invariants of a state it has not seen, then the PROPERTY's
            // [][A]_v on every step it generates, at the level of the state the step leaves
            if !matches!(went, Went::Seen(_) | Went::VerifiedRepeat(_)) {
                if self.cont.is_some() {
                    // Under --continue, TLC stops at the first false invariant of a successor
                    // (`CheckMode::Continue.invariant_scan`) and keeps exploring
                    let scan = CheckMode::Continue.invariant_scan(false);
                    for (k, inv) in self.props.invariants.iter().enumerate() {
                        self.m.level.set(depth);
                        let name = &inv.name;
                        match self.m.eval(inv.expr, &inv.env, &Ctx::succ(None, eff_st)) {
                            Ok(Value::Bool(true)) => {}
                            Ok(Value::Bool(false)) => {
                                let name = name.clone();
                                if let Some(w) = self.replay.as_deref_mut() {
                                    w.violation(k, &name)?;
                                }
                                let mut steps = self.path(&At::Kept(i));
                                steps.push((
                                    eff_list(),
                                    Some(act.label()),
                                    matches!(went, Went::Pruned),
                                    None,
                                ));
                                // TLC prints the trace as it meets the state, and where it
                                // fails recovering it, stops there with that error
                                let decision = self.recovered(
                                    &steps,
                                    TraceFailure::Invariant(InvariantSite::Successor(expanded(
                                        steps.len() - 1,
                                    ))),
                                    CheckEnd::Answered,
                                )?;
                                let mut trace = self.render(&steps, Head::Violated(&name))?;
                                trace.recovery = Some(decision);
                                let display = self.take_display();
                                if let Some(cont) = &mut self.cont {
                                    cont.record(
                                        crate::diag::ContinueKind::Invariant(name),
                                        depth,
                                        (depth - 1, parent_at, succ_seq),
                                        None,
                                        Some(trace),
                                        display,
                                    );
                                }
                                if scan == InvariantScan::FirstFailure {
                                    break;
                                }
                            }
                            Ok(_) => {
                                let breach = Breach::Error {
                                    message: CheckError::predicate(self.prog, inv.expr, name),
                                    raised: Raised::NotBoolean,
                                };
                                return Ok(Some(Failure::Invariant(k, at(&went), breach)));
                            }
                            Err(f) => {
                                if let Some(raised) = Raised::of(&f) {
                                    let breach = Breach::Error {
                                        message: CheckError::raised(f)?,
                                        raised,
                                    };
                                    return Ok(Some(Failure::Invariant(k, at(&went), breach)));
                                }
                                return Err(f);
                            }
                        }
                    }
                } else if let Some((k, breach)) = self.invariants(eff_st, depth)? {
                    if let Some(g) = &mut self.graph {
                        g.stop();
                    }
                    return Ok(Some(Failure::Invariant(k, at(&went), breach)));
                }
            }
            let popped = if self.prog.uses_trace && !self.props.action_props.is_empty() {
                self.m.trace_prefix.borrow_mut().as_mut().and_then(Vec::pop)
            } else {
                None
            };
            let prop_res = self.action_properties(s, eff_st, depth - 1).map(|opt| {
                opt.map(|(k, breach)| match breach {
                    Breach::False => Failure::Property(PropertyKind::Action, k, at(&went)),
                    Breach::Error { message, raised } => Failure::ActionPropertyError {
                        k,
                        at: at(&went),
                        message,
                        raised,
                    },
                })
            });
            if let Some(rec) = popped
                && let Some(p) = self.m.trace_prefix.borrow_mut().as_mut()
            {
                p.push(rec);
            }
            if let Some(f) = prop_res? {
                return Ok(Some(f));
            }
        }
        Ok(None)
    }

    /// ModelChecker.doNext builds each action's StateVec in full, then checks it
    /// against the fingerprint set the worker left behind. Only a completed
    /// action can add states to the queue or run successor checks
    fn replay(
        &mut self,
        i: u32,
        s: &List<Value>,
        depth: u64,
        buf: &mut Vec<Option<Value>>,
        diagnostic: Diagnostic<'_>,
    ) -> R<(Replay, Option<EvaluationDiagnostic>)> {
        let Diagnostic {
            failure,
            decision,
            stack,
        } = diagnostic;
        let tr::StackReplay::Actions(origin) = decision.stack_replay(replay_stack(stack)) else {
            return Ok((stack, None));
        };
        let (met, caught) = self.replay_actions(i, s, depth, buf)?;
        // only invariant errors carry a separate diagnostic exit in the report
        let expected = match failure {
            Failure::Next(b) => Some(b.cause.raised()),
            Failure::ActionPropertyError { raised, .. } => raised.kind(),
            _ => None,
        };
        if let Some(kind) = expected
            && !matches!(met, Replay::Raised { kind: Some(k), .. } if k == kind)
        {
            return Err(recovery("a different failure during the call-stack replay"));
        }
        if matches!(
            origin,
            tr::ReplayOrigin::BeforeAdmission {
                recover_again: true
            }
        ) && self.recover_admitted(failure, false)?.decided.outcome() != decision.outcome()
        {
            return Err(recovery("a different trace during the call-stack replay"));
        }
        Ok((met, caught))
    }

    // both checkers replay against the states admitted before the original error, and what the
    // pass prints follows the trace in TLC's output, with -continue and without it
    fn replay_actions(
        &mut self,
        i: u32,
        s: &List<Value>,
        depth: u64,
        buf: &mut Vec<Option<Value>>,
    ) -> R<(Replay, Option<EvaluationDiagnostic>)> {
        let m = self.m;
        let rng = m.rng_state();
        m.level.set(depth);
        if self.prog.uses_random_search {
            m.seed_state_rng(s);
        }
        let actions = m
            .next_actions()
            .map_err(|_| recovery("the diagnostic actions"))?;
        let mut queued = 0;
        let mut step = 0u64;
        m.start_diagnostic(DiagnosticPass::Step);
        let met = 'actions: {
            for index in 0..actions.len() {
                let mut states = Vec::new();
                let mut collect = |vars: &[Option<Value>], act: &crate::action::Act| {
                    if states.len() as u64 >= self.prog.max_set_size {
                        return Err(recovery("a diagnostic action larger than TLC's StateVec"));
                    }
                    if states.len() == states.capacity() {
                        let growth = states.len().max(4);
                        m.memory
                            .admit((growth * std::mem::size_of_val(vars)) as u64, || {
                                "diagnostic successors".into()
                            })?;
                        states
                            .try_reserve(growth)
                            .map_err(|_| recovery("diagnostic successor storage"))?;
                    }
                    states.push((
                        Succ::complete(vars).map(Succ::to_list),
                        act.label(),
                        m.built_sources(),
                    ));
                    Ok(true)
                };
                let built = crate::action::diagnostic_action(m, s, buf, index, &mut collect);
                buf.fill(None);
                if let Err(f) = built {
                    let Some(kind) = Raised::of(&f.fault).and_then(Raised::kind) else {
                        return Err(f.fault);
                    };
                    break 'actions Replay::Raised {
                        check: ReplayCheck::Next,
                        kind: Some(kind),
                    };
                }
                if self.prog.dfid.is_some() {
                    self.credit(states.len() as u64)?;
                }
                for (state, label, sources) in states {
                    let t = state.ok_or_else(|| recovery("an incomplete diagnostic successor"))?;
                    step += 1;
                    let saved = self.prog.uses_random_search.then(|| {
                        let r = m.rng_state();
                        m.set_rng_state(
                            r.wrapping_mul(0x9e37_79b9_7f4a_7c15)
                                ^ step.wrapping_mul(0xbf58_476d_1ce4_e5b9),
                        );
                        r
                    });
                    // its checks read the values the walk built it from, with their sources
                    let stop = m.checking_built(sources, || {
                        self.replayed(i, step - 1, s, t, label, &Known::NONE, depth, &mut queued)
                    })?;
                    if let Some(r) = saved {
                        m.set_rng_state(r);
                    }
                    m.level.set(depth);
                    self.within_limits()?;
                    if let Some(stop) = stop {
                        break 'actions stop;
                    }
                }
            }
            Replay::Quiet
        };
        let caught = m.finish_diagnostic();
        m.set_rng_state(rng);
        if self.prog.dfid.is_none() {
            self.stats.queue += queued;
        }
        Ok((met, caught))
    }

    /// Checks successor `t` in TLC's replay of the step from kept state `i` at depth
    /// `depth`, keeping it if TLC does and counting it in `queued` if TLC queues it: where
    /// the replay stops at it, what it met and the count TLC queued
    #[allow(clippy::too_many_arguments)]
    fn replayed(
        &mut self,
        i: u32,
        succ_seq: u64,
        s: &List<Value>,
        t: List<Value>,
        label: Label,
        known: &Known,
        depth: u64,
        queued: &mut u64,
    ) -> R<Option<Replay>> {
        // constraints and fingerprinting (including VIEW and symmetry) are
        // part of admitting a successor, before any invariant is evaluated
        let admission_error = |f: Fault| match Raised::of(&f).and_then(Raised::kind) {
            Some(kind) => Ok(Some(Replay::Raised {
                check: ReplayCheck::Next,
                kind: Some(kind),
            })),
            None => Err(f),
        };
        // an error whose class the interpreter does not tell, which gives TLC's exit
        let refused = |why: &dyn std::fmt::Display| {
            Fault::unsupported(format!(
                "an error in TLC's replay of the step an invariant failed to evaluate on, whose \
                 exit TLC takes from its Java class: {why}"
            ))
        };
        let on_false = self.replay_false();
        let placed = |f: Fault| match f {
            u if u.is_refusal() => u,
            f => refused(&f),
        };
        let stop = |met| Ok(Some(met));
        let kept = match self.in_model(Some(s), St::Full(&t), depth + 1, known) {
            Ok(InModel::Kept) => true,
            Ok(InModel::Pruned) => false,
            Ok(InModel::NotBoolean(_, fault)) => {
                self.m.freeze(fault, None);
                return stop(Replay::Raised {
                    check: ReplayCheck::Next,
                    kind: Some(RaisedKind::Core),
                });
            }
            Err(f) => return admission_error(f),
        };
        if kept {
            self.room(None)?;
        }
        // TLC checks the invariants of a successor the constraints prune every time
        let mut t = t;
        let visit = if !kept {
            tr::ReplayVisit::pruned()
        } else {
            let derived = match self.derived_key(State::Built(&t), depth + 1) {
                Ok(key) => key,
                Err(f) => return admission_error(f),
            };
            let norm = derived.state.clone();
            let standing = match self.replay.as_deref() {
                Some(w) => w.standing(succ_seq, &t)?,
                None => RowStanding::New,
            };
            let repeated = match standing {
                RowStanding::New => false,
                RowStanding::CheckedRepeat => true,
                RowStanding::Repeats(prior) => {
                    let prior_key = self.derived_key(State::Built(&prior), depth + 1)?;
                    require(derived.same_state(State::Built(&t), &prior_key, &prior))?;
                    true
                }
            };
            let seen = repeated
                || matches!(
                    self.admit(
                        State::Built(&t),
                        derived,
                        Some(i),
                        || Some(label.clone()),
                        depth + 1,
                    )?,
                    Admitted::Seen(_)
                );
            if let Some(norm) = norm {
                t = norm;
            }
            tr::ReplayVisit::admitted(seen)
        };
        if let Some(check) = visit.invariant() {
            match self.invariants(St::Full(&t), depth + 1).map_err(placed)? {
                None => {}
                Some((k, Breach::False)) => match on_false {
                    ReplayFalse::Ends => return stop(Replay::Violated(ViolatedCheck::Invariant)),
                    // `-continue` reports it and goes on, queueing the state
                    ReplayFalse::PassesOver => {
                        let name = self.props.invariants[k].name.clone();
                        let mut steps = self.path(&At::Kept(i));
                        steps.push((t.clone(), Some(label), !kept, None));
                        let decision = self.recovered(
                            &steps,
                            TraceFailure::Invariant(InvariantSite::Successor(expanded(
                                steps.len() - 1,
                            ))),
                            CheckEnd::Answered,
                        )?;
                        let mut trace = self.render(&steps, Head::Violated(&name))?;
                        trace.recovery = Some(decision);
                        if let Some(cont) = &mut self.cont {
                            cont.diagnostic(name, trace);
                        }
                    }
                },
                Some((_, Breach::Error { message, raised })) => match raised.kind() {
                    Some(kind) => {
                        return stop(Replay::Raised {
                            check,
                            kind: Some(kind),
                        });
                    }
                    None => return Err(refused(&message)),
                },
            }
        }
        if let Some((_, breach)) = self.action_properties(s, St::Full(&t), depth)? {
            match breach {
                Breach::False if on_false == ReplayFalse::Ends => {
                    return stop(Replay::Violated(ViolatedCheck::ActionProperty));
                }
                Breach::Error { message, raised } => match raised.kind() {
                    Some(kind) => {
                        return stop(Replay::Raised {
                            check: ReplayCheck::ActionProperty,
                            kind: Some(kind),
                        });
                    }
                    None => return Err(refused(&message)),
                },
                Breach::False => {}
            }
        }
        if visit.enqueue() {
            *queued += 1;
        }
        Ok(None)
    }

    /// What a false check does to TLC's replay in this search's mode: it ends it, or under
    /// `-continue` is reported and passed over
    fn replay_false(&self) -> ReplayFalse {
        let mode = match self.cont {
            Some(_) => CheckMode::Continue,
            None => CheckMode::Bfs,
        };
        match mode.replay_rule() {
            ReplayRule::Override { on_false } => on_false,
            // both modes replay to place the error
            ReplayRule::Recorded | ReplayRule::Off => ReplayFalse::Ends,
        }
    }

    /// The verdict and trace for the failure that stopped the search
    fn failed(&self, f: Failure) -> R<(Verdict, Option<Trace>)> {
        let decision = self.recover_failure(&f, false)?;
        self.failed_after(f, (Replay::Quiet, None), decision)
    }

    /// [`Self::failed`], where TLC's replay of the failing step met `replay`
    fn failed_after(
        &self,
        f: Failure,
        (replay, caught): (Replay, Option<EvaluationDiagnostic>),
        decision: RecoveredTrace,
    ) -> R<(Verdict, Option<Trace>)> {
        // the pass that places the error meets the one that kept the last step from being
        // rebuilt, but TLC reports the search's own first
        let rebuilt = decision.rebuild_error.is_none();
        let placed = |message| {
            if let Some(diagnostic) = caught {
                let fault = diagnostic.fault.clone();
                self.m.messages.borrow_mut().evaluation = Some(Box::new(diagnostic));
                if rebuilt { fault } else { message }
            } else {
                message
            }
        };
        let (verdict, mut trace) = match f {
            Failure::Deadlock(i) => {
                let path = self.path(&At::Kept(i));
                (Verdict::Deadlock, Some(self.render(&path, Head::Deadlock)?))
            }
            Failure::Invariant(k, at, breach) => {
                let name = self.props.invariants[k].name.clone();
                let path = self.path(&at);
                match breach {
                    Breach::Error { message, raised } => {
                        let t = self.render(&path, Head::InvariantError(&name))?;
                        (
                            Verdict::InvariantError {
                                invariant: name,
                                message,
                                at: if path.len() == 1 {
                                    InvariantErrorAt::Initial(
                                        raised.totals(self.stats.generated, None),
                                    )
                                } else {
                                    InvariantErrorAt::Successor(replay)
                                },
                            },
                            Some(t),
                        )
                    }
                    Breach::False => {
                        let t = self.render(&path, Head::Violated(&name))?;
                        (Verdict::Violated { invariant: name }, Some(t))
                    }
                }
            }
            Failure::Property(kind, k, at) => {
                let parts = match kind {
                    PropertyKind::Initial => &self.props.init_props,
                    PropertyKind::Action => &self.props.action_props,
                    PropertyKind::SafetyTemporal => {
                        unreachable!(
                            "safety-temporal violations return directly from expand_parent_seq"
                        )
                    }
                };
                let property = parts[k].name.clone();
                let t = self.render(&self.path(&at), Head::Property(kind, &property))?;
                (Verdict::PropertyViolated { kind, property }, Some(t))
            }
            Failure::InitPropertyError {
                k, message, raised, ..
            } => (
                Verdict::InitPropertyError {
                    atom: self.props.init_props[k].atom(),
                    message,
                    totals: raised.totals(self.stats.generated, None),
                },
                None,
            ),
            Failure::ActionPropertyError {
                k,
                at,
                message,
                raised,
            } => {
                let property = self.props.action_props[k].name.clone();
                let message = placed(message);
                let t = self.render(&self.path(&at), Head::ActionPropertyError(&property))?;
                let cause = match raised {
                    Raised::Assert => NextCause::Assert,
                    Raised::Module => NextCause::Module,
                    Raised::Overflow => NextCause::Overflow,
                    Raised::Method
                    | Raised::Tlc
                    | Raised::Sourced
                    | Raised::Undefined
                    | Raised::Runtime
                    | Raised::NotBoolean => NextCause::Eval,
                };
                (
                    Verdict::ActionPropertyError {
                        property,
                        message,
                        cause,
                        keep_call_stack: replay_stack(replay),
                    },
                    Some(t),
                )
            }
            Failure::Next(b) => {
                let path = self.path(&At::Kept(b.from));
                let action = b.action.map(|a| a.to_string());
                let head = Head::Next(action.as_deref(), b.cause);
                let constraint = b.cause.constraint();
                let last = b
                    .successor
                    .map(|(vars, label)| (vars, Some(label), constraint));
                let t = self.render_with(&path, last.as_ref(), head)?;
                let message = placed(b.message);
                (
                    Verdict::NextError {
                        action,
                        message,
                        cause: b.cause,
                        // TLC's replay of the state raises the error again, so the only
                        // replay that changes its exit is the one its liveness step skipped
                        keep_call_stack: replay_stack(replay),
                        then_deadlocked: b.then_deadlocked,
                    },
                    Some(t),
                )
            }
            Failure::Liveness {
                from,
                atom,
                error,
                stacked,
            } => {
                let path = self.path(&At::Kept(from));
                let t = self.render(
                    &path,
                    Head::Liveness(&atom, matches!(error, TlcError::Assert(_))),
                )?;
                (
                    Verdict::LivenessError {
                        atom,
                        error,
                        stacked,
                    },
                    Some(t),
                )
            }
        };
        if let Some(t) = &mut trace {
            t.recovery = Some(decision);
        }
        Ok((verdict, trace))
    }

    /// The states from an initial one to `at`, each with the action into it
    fn path(&self, at: &At) -> Vec<Step> {
        let mut out = Vec::new();
        let mut cur = match at {
            At::Kept(i) => Some(*i),
            At::Pruned {
                parent,
                state,
                action,
            } => {
                out.push((state.clone(), action.clone(), true, None));
                *parent
            }
            At::Seen {
                parent,
                state,
                action,
            } => {
                out.push((state.clone(), Some(action.clone()), false, None));
                Some(*parent)
            }
        };
        while let Some(i) = cur {
            let n = &self.nodes[i as usize];
            out.push((
                n.state.clone(),
                n.action.clone(),
                false,
                self.seen.keys.get(i as usize).cloned(),
            ));
            cur = n.parent;
        }
        out.reverse();
        out
    }

    /// Recover before the call-stack replay reads the worker's registers
    fn recover_failure(&self, f: &Failure, empty: bool) -> R<RecoveredTrace> {
        if let Some(a) = &self.replay {
            a.failure(self, f)?;
            self.m.effects.set(Effects::Run);
        }
        self.recover_admitted(f, empty)
    }

    /// The call-stack replay can recover the same trace again without consuming a second claim
    fn recover_admitted(&self, f: &Failure, empty: bool) -> R<RecoveredTrace> {
        let mut path = match f {
            Failure::Deadlock(i) | Failure::Liveness { from: i, .. } => self.path(&At::Kept(*i)),
            Failure::Next(b) => self.path(&At::Kept(b.from)),
            Failure::Invariant(_, at, _)
            | Failure::Property(_, _, at)
            | Failure::InitPropertyError { at, .. }
            | Failure::ActionPropertyError { at, .. } => self.path(at),
        };
        let parent = expanded(path.len().saturating_sub(1));
        let failure = match f {
            Failure::Deadlock(_) => TraceFailure::Deadlock(expanded(path.len())),
            Failure::Liveness { .. } => TraceFailure::EvalError(EvalErrorSite::Expansion(
                expanded(path.len()),
                tr::DeadlockAfterError::NotReported,
            )),
            Failure::Next(b) => {
                if let Some((values, label)) = &b.successor
                    && b.cause.constraint()
                {
                    let state = values
                        .iter()
                        .cloned()
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(|| recovery("a constraint on an incomplete successor"))?;
                    let from = expanded(path.len());
                    path.push((state.into(), Some(label.clone()), true, None));
                    return self.recovered(
                        &path,
                        TraceFailure::EvalError(EvalErrorSite::SuccessorConstraint(from)),
                        failure_end(f),
                    );
                }
                if let Some((values, label)) = &b.successor {
                    return self.recover_path(
                        &path,
                        TraceFailure::EvalError(EvalErrorSite::SuccessorUnassigned(expanded(
                            path.len(),
                        ))),
                        Some((values, label)),
                        failure_end(f),
                    );
                }
                let after = if empty && self.prog.check_deadlock {
                    tr::DeadlockAfterError::Reported
                } else {
                    tr::DeadlockAfterError::NotReported
                };
                TraceFailure::EvalError(EvalErrorSite::Expansion(expanded(path.len()), after))
            }
            Failure::Invariant(_, _, Breach::False) => {
                TraceFailure::Invariant(if path.len() == 1 {
                    InvariantSite::InitialState
                } else {
                    InvariantSite::Successor(parent)
                })
            }
            Failure::Invariant(..)
            | Failure::InitPropertyError { .. }
            | Failure::ActionPropertyError { .. } => TraceFailure::EvalError(if path.len() == 1 {
                EvalErrorSite::InitialState
            } else {
                EvalErrorSite::SuccessorCheck(parent)
            }),
            Failure::Property(..) if path.len() == 1 => TraceFailure::InitialProperty,
            Failure::Property(..) => TraceFailure::ActionProperty(parent),
        };
        self.recovered(&path, failure, failure_end(f))
    }

    /// Only TLC's own walk can change the registers and print stream
    fn recovered(&self, path: &[Step], failure: TraceFailure, end: CheckEnd) -> R<RecoveredTrace> {
        self.recover_path(path, failure, None, end)
    }

    /// What the search counted where it stopped here, which TLC's POSTCONDITIONs read
    fn stop_counts(&self) -> SearchCounts {
        let mut counts = crate::finalize::search_counts(self.m, &self.stats);
        counts.duration = self.start.elapsed().as_secs();
        counts
    }

    /// TLC's recovery of the trace `path` to `failure`, a check that ends at `end`. On the
    /// first trace of a run that finalizes in the interpreter, TLC's printer shows each state
    /// as the walk recovers it, its worker walks the counterexample again, and the
    /// POSTCONDITIONs read it, all in the order [`warpspec_abi::finalization`] owns
    fn recover_path(
        &self,
        path: &[Step],
        failure: TraceFailure,
        partial: Option<(&[Option<Value>], &Label)>,
        end: CheckEnd,
    ) -> R<RecoveredTrace> {
        let verified = self.replay.as_deref().is_none_or(|a| a.verified.get());
        if verified {
            return self.recover_verified(path, failure, partial, end);
        }
        let goes_on = matches!(failure, TraceFailure::Invariant(_))
            && self
                .replay
                .as_deref()
                .is_some_and(|a| a.continued.is_some());
        require(goes_on)?;
        // the ALIAS prints with a continued violation's trace, before the rest of the claim is
        // checked. A claim that fails later drops the report with the prints
        let was = self.m.effects.replace(Effects::Run);
        let recovered = self.recover_verified(path, failure, partial, end);
        self.m.effects.set(was);
        recovered
    }

    /// [`Self::recover_path`] once the effects its steps make may run
    fn recover_verified(
        &self,
        path: &[Step],
        failure: TraceFailure,
        partial: Option<(&[Option<Value>], &Label)>,
        end: CheckEnd,
    ) -> R<RecoveredTrace> {
        let finalizing = self
            .finalizing
            .as_ref()
            .filter(|f| f.done.borrow().is_none());
        // a diagnostic replay prints another trace but does not run the finalizers again
        let fin = finalizing
            .or_else(|| {
                self.finalizing.as_ref().filter(|_| {
                    self.cont
                        .as_ref()
                        .is_some_and(crate::diag::ContinueTracker::shows_diagnostics)
                        && matches!(failure, TraceFailure::EvalError(_))
                })
            })
            .map(|f| &f.finalizers);
        let mode = if self.prog.dfid.is_some() {
            CheckMode::Dfid
        } else if self.prog.continue_search.is_some() {
            CheckMode::Continue
        } else {
            CheckMode::Bfs
        };
        // -continue goes on from a false invariant and runs the finalizers only where it stops
        let stops = mode != CheckMode::Continue || !matches!(failure, TraceFailure::Invariant(_));
        let follow = stops
            && fin.is_some_and(Finalizers::has_checks)
            && finalization::finalizers_follow(mode, end);
        let states: Vec<List<Value>> = path.iter().map(|step| step.0.clone()).collect();
        let actions: Vec<Option<Label>> = path.iter().skip(1).map(|step| step.1.clone()).collect();
        let steps = TraceSteps {
            actions: &actions,
            reported: end.counterexample_on_console(),
            close: None,
        };
        let initial = matches!(
            (&failure, partial, path),
            (
                TraceFailure::Invariant(InvariantSite::InitialState)
                    | TraceFailure::InitialProperty,
                None,
                [_]
            )
        );
        // an evaluation error checking an invariant or property on an initial state aborts
        // before TLC ever calls Tool.evalAlias or runs post-search finalizers
        let initial_eval_error = matches!(
            (&failure, partial, path),
            (
                TraceFailure::EvalError(EvalErrorSite::InitialState),
                None,
                [_]
            )
        );
        let shape = match (fin, partial) {
            (None, _) => None,
            (Some(fin), Some(_)) => {
                if fin.has_alias() && mode != CheckMode::Dfid {
                    return Err(Fault::unsupported(
                        "an ALIAS on a trace whose last state is incomplete",
                    ));
                }
                // TLC writes no trace dump for an error evaluating the spec
                if follow && fin.has_cfg_checks() {
                    return Err(Fault::unsupported(
                        "POSTCONDITIONs over a trace whose last state is incomplete",
                    ));
                }
                None
            }
            // DFIDWorker.printInvariantTrace / printErrorTrace print raw states without ALIAS,
            // while DFIDModelChecker.doInit still applies ALIAS to single-state initial violations
            (Some(_), None) if initial || initial_eval_error || mode == CheckMode::Dfid => None,
            (Some(_), None) => {
                let ends = match &failure {
                    TraceFailure::Deadlock(_)
                    | TraceFailure::EvalError(EvalErrorSite::Expansion(..)) => FiniteEnd::Expanded,
                    _ if path.last().is_some_and(|step| step.2) => FiniteEnd::Pruned,
                    _ => FiniteEnd::Stored,
                };
                Some(FiniteTrace::new(states.len(), ends).ok_or_else(|| {
                    Fault::unsupported("a trace too short for the failure TLC prints it for")
                })?)
            }
        };
        let plan = tr::plan_trace_recovery(&tr::RecoveryContext {
            mode,
            storage: tr::StorageMode::Exact,
            engine_states: tr::StateSource::HeldState,
            features: tr::SpecFeatures {
                symmetry: !self.perms.is_empty(),
                view: self.prog.plan.view.is_some(),
                constraint: self.m.constraints().prunes_states(),
                action_constraint: self.m.constraints().prunes_steps(),
            },
            failure,
            display: tr::TraceDisplayPolicy::Full,
        });
        let m = self.m;
        let level = m.level.get();
        let next_level = m.next_level.get();
        let writes = m.reg_writes.get();
        let prints = m.prints.borrow().len();
        // each pass fails on the same step, so the last error raised is TLC's
        let notes = RefCell::new(RecoveryNotes::default());
        let pass = |counterexample, printer: Option<&mut Printer<'_, '_>>| {
            let result = self.recover(
                path,
                &plan,
                partial,
                counterexample,
                printer,
                &mut notes.borrow_mut(),
            );
            m.level.set(level);
            m.next_level.set(next_level);
            result
        };
        let counts = self.stop_counts();
        let mut made = (0, 0);
        let mut display_pass = || -> R<_> {
            let mut printer = match (fin, shape) {
                (Some(fin), Some(trace)) => Some(Printer::start(
                    m,
                    fin,
                    &states,
                    WorkerFailure::new(trace).display(Rows::default()),
                    counts,
                )?),
                _ => None,
            };
            let first = pass(None, printer.as_mut())?;
            let printed = match printer {
                Some(mut printer) => {
                    if let Some(kind) = plan.printer_failure(first) {
                        printer.failed(m, kind)?;
                    }
                    let (prints, writes) = printer.made();
                    made.0 += prints;
                    made.1 += writes;
                    Some(printer.end(m, plan.tlc_evaluates())?)
                }
                None => None,
            };
            Ok((first, printed))
        };
        let (first, printed) = display_pass()?;
        let second = match plan.passes() {
            RecoveryPasses::Once => PassEvidence::NOT_REQUIRED,
            RecoveryPasses::Twice(_) => display_pass()?.0,
        };
        let effects = if writes + made.1 == m.reg_writes.get()
            && prints + made.0 == m.prints.borrow().len()
        {
            tr::EffectEvidence::NoEffects
        } else {
            tr::EffectEvidence::ReplayedAsTlc
        };
        let decided = tr::decide_recovery(
            &plan,
            tr::RecoveryObservation {
                path: tr::PathEvidence::SearchStates,
                effects,
                first,
                second,
            },
        );
        let pruned = path.last().is_some_and(|step| step.2);
        let walk = decided.counterexample(pruned, self.prog.observe_counterexample);
        let decided = match (finalizing, printed) {
            (Some(finalizing), Some(printed)) => {
                let fin = &finalizing.finalizers;
                let witness_plan = match walk {
                    Some(walk) => WitnessPlan::Walk {
                        walk,
                        alias: fin.has_alias(),
                        postconditions: follow,
                    },
                    None => WitnessPlan::None,
                };
                // where no action gives the last step again, TLC's printer has no state to show,
                // but the search's own path is still the counterexample
                let interrupted = match &printed {
                    finalization::DisplayEnd::Interrupted(_, failure) => {
                        failure.kind() != tr::RecoveryFailureKind::NullSuccessor
                    }
                    finalization::DisplayEnd::Complete(_) | finalization::DisplayEnd::Exited(_) => {
                        false
                    }
                };
                let (rows, witness) = printed.into_witness(witness_plan);
                if interrupted {
                    let shown = rows
                        .as_ref()
                        .ok_or_else(|| {
                            Fault::Internal("missing prefix after interrupted recovery".into())
                        })?
                        .0
                        .len();
                    finalizing.interrupted.set(Some(PrintedPrefix {
                        path: path.len(),
                        shown,
                    }));
                }
                let mut decided = decided;
                let finalized = match witness {
                    Witness::Walk(pending) => {
                        let worker = pass(Some(pending.walk()), None)?;
                        // the worker's walk relabels a null successor its printer met; what
                        // the finalizers do follows the walk's own evidence
                        decided = decided.with_worker(worker).unwrap_or(decided);
                        let end = match fails_like_tlc(&worker) {
                            None => match pending.recovered(Values::default()) {
                                WalkEnd::Aliases(aliases) => {
                                    fin.witness_aliases(m, aliases, &states, counts)?
                                }
                                WalkEnd::Done(end) => end,
                            },
                            // the walk's own error, or a step no action gives again, leaves
                            // the worker with no counterexample, as TLC's does
                            Some(
                                kind @ (tr::RecoveryFailureKind::EvalFault(_)
                                | tr::RecoveryFailureKind::NoMatchingTransition
                                | tr::RecoveryFailureKind::NullSuccessor),
                            ) => pending.failed(kind),
                            Some(kind) => {
                                return Err(recovery(&format!(
                                    "a worker's walk of the counterexample that fails ({kind:?})"
                                )));
                            }
                        };
                        fin.after_witness(m, rows, end, (&states, steps), counts)?
                    }
                    Witness::NotScheduled(end) => {
                        fin.after_witness(m, rows, end, (&states, steps), counts)?
                    }
                };
                *finalizing.done.borrow_mut() = Some(CompletedDisplay {
                    before: prints,
                    finalized,
                    labels: std::mem::take(&mut notes.borrow_mut().labels),
                });
                decided
            }
            (Some(finalizing), None) => {
                let fin = &finalizing.finalizers;
                let finalized = if initial {
                    let failure =
                        InitialFailure::new(fin.has_alias(), follow && mode != CheckMode::Dfid);
                    fin.initial(m, failure, &states[0], counts)?
                } else {
                    // an initial-state evaluation error, incomplete successor, or DFID
                    // successor trace, where TLC's finalizers evaluate neither ALIAS nor
                    // POSTCONDITION; DFID still prints each raw state row of the path
                    if !initial_eval_error && let Some(walk) = walk {
                        decided
                            .with_worker(pass(Some(walk), None)?)
                            .ok_or_else(|| {
                                recovery("a different counterexample for the worker's walk")
                            })?;
                    }
                    let rows = if partial.is_some() {
                        Some(path.len() + 1)
                    } else if mode == CheckMode::Dfid && !initial_eval_error {
                        Some(states.len())
                    } else {
                        None
                    };
                    Finalized::failure(fin.not_run(), rows)
                };
                *finalizing.done.borrow_mut() = Some(CompletedDisplay {
                    before: prints,
                    finalized,
                    labels: std::mem::take(&mut notes.borrow_mut().labels),
                });
                decided
            }
            (None, _) => match walk {
                Some(walk) => decided
                    .with_worker(pass(Some(walk), None)?)
                    .ok_or_else(|| recovery("a different counterexample for the postcondition"))?,
                None => decided,
            },
        };
        if finalizing.is_none()
            && let Some(fin) = fin
        {
            let mut done = self
                .finalizing
                .as_ref()
                .ok_or_else(mismatch)?
                .done
                .borrow_mut();
            done.as_mut()
                .ok_or_else(mismatch)?
                .finalized
                .transcript
                .append(fin.transcript(m));
        }
        let recovered = |rebuild_error| RecoveredTrace {
            decided,
            rebuild_error,
        };
        match decided.outcome() {
            TraceRecoveryOutcome::Succeeded => Ok(recovered(None)),
            TraceRecoveryOutcome::FailedLikeTlc(f)
                if f.phase() == RecoveryPhase::FinalActionRebuild =>
            {
                match f.kind() {
                    tr::RecoveryFailureKind::EvalFault(_) => match notes.into_inner().raised {
                        Some(message) => Ok(recovered(Some(message))),
                        None => Err(recovery("a rebuild fault without its error")),
                    },
                    tr::RecoveryFailureKind::TooManyNextStates
                    | tr::RecoveryFailureKind::NullSuccessor
                    | tr::RecoveryFailureKind::RecoveredNull => Ok(recovered(None)),
                    other => Err(recovery(&format!("a failed recovery ({other:?})"))),
                }
            }
            TraceRecoveryOutcome::FailedLikeTlc(f) => {
                Err(recovery(&format!("a failed recovery ({:?})", f.kind())))
            }
            TraceRecoveryOutcome::Unresolved(why) => {
                Err(recovery(&format!("an unresolved trace ({why:?})")))
            }
        }
    }

    fn recover(
        &self,
        path: &[Step],
        plan: &tr::RecoveryPlan,
        partial: Option<(&[Option<Value>], &Label)>,
        counterexample: Option<tr::CounterexampleRecovery>,
        mut printer: Option<&mut Printer<'_, '_>>,
        notes: &mut RecoveryNotes,
    ) -> R<PassEvidence> {
        let (m, prog) = (self.m, self.prog);
        let mut evidence = PassEvidence::NOT_REQUIRED;
        if !plan.tlc_evaluates() && counterexample.is_none() {
            return Ok(evidence);
        }
        let first = path.first().ok_or_else(|| recovery("an empty path"))?;
        if prog.uses_random_search && self.cont.is_some() {
            return Err(recovery("a random draw during continued search"));
        }
        let mut buf = vec![None; prog.hir.vars.len()];
        let expanded = path.len()
            - usize::from(partial.is_none() && plan.performs(RecoveryPhase::FinalActionRebuild));
        let stored = |step: &Step| {
            step.3
                .clone()
                .unwrap_or_else(|| Value::tuple(Items::small_shared(step.0.clone())))
        };
        // TLC fingerprints each state it generates recovering one, but only once it built
        // them all, an action at a time, so where the VIEW writes a register as the walk
        // keys one, the writes come in another order than TLC's, which -continue keeps
        let keyed = |t: &List<Value>, level: u64, problem: &mut Option<&'static str>| {
            let before = m.reg_writes.get();
            let key = self.key_and_state(t, level);
            if m.reg_writes.get() != before {
                *problem = Some("a VIEW that writes a register");
            }
            key
        };
        if plan.performs(RecoveryPhase::PrefixRecovery) || counterexample.is_some() {
            m.set_rng_state(self.init_rng);
            let want = stored(first);
            let want_state = &first.0;
            let mut problem: Option<&'static str> = None;
            let mut found = false;
            m.level.set(0);
            let res = {
                let (problem, found) = (&mut problem, &mut found);
                // TLC's `getInitStates` generates every initial state, fingerprinting none
                // past the match
                let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
                    if *found {
                        return Ok(true);
                    }
                    let t = t.to_list();
                    let (key, norm_t) = keyed(&t, 1, problem)?;
                    m.level.set(0);
                    if problem.is_some() {
                        return Ok(false);
                    }
                    if key != want {
                        return Ok(true);
                    }
                    let effective = norm_t.as_ref().unwrap_or(&t);
                    if effective != want_state {
                        *problem = Some("an earlier initial state that fingerprints alike");
                        return Ok(false);
                    }
                    *found = true;
                    Ok(true)
                };
                let mut sink = Sink::new(&mut emit);
                enumerate_init(m, self.init, &mut buf, &mut sink, None)
            };
            if let Err(f) = res {
                return Err(recovered_fault(f.fault));
            }
            if let Some(p) = problem {
                return Err(recovery(p));
            }
            if !found {
                evidence.prefix =
                    StepEvidence::FailsLikeTlc(tr::RecoveryFailureKind::NoMatchingInitialState);
                return Ok(evidence);
            }
            evidence.prefix = StepEvidence::Clean;
            if let Some(p) = printer.as_deref_mut() {
                p.reached(m, 0)?;
            }
        }
        let cap = prog.max_set_size;
        for (j, (from, ..)) in path
            .iter()
            .take(path.len() - 1 + usize::from(partial.is_some()))
            .enumerate()
        {
            let next = path.get(j + 1);
            let depth = j as u64 + 1;
            // Tool.getState(t, s) compares the held final successor by equality
            let held = j + 2 > expanded
                || (j + 2 == expanded
                    && counterexample == Some(tr::CounterexampleRecovery::HeldParent));
            // either side may still hold lazy sets, especially under VIEW or after pruning
            let listed = |state: &List<Value>| {
                fingerprint::kept_tuple(state, m.budget()).map_err(recovered_fault)
            };
            let mut problem = None;
            let want = match next {
                Some((to, ..)) if held => Some(listed(to)?),
                Some((to, ..)) if j + 2 == expanded => Some(
                    keyed(to, depth + 1, &mut problem)
                        .map_err(recovered_fault)?
                        .0,
                ),
                Some(step) => Some(stored(step)),
                None => None,
            };
            // the action the match is in, once found
            let mut matched: Option<u64> = None;
            let mut action: Option<(u64, u64)> = None;
            let mut over_cap = false;
            let boundary = Cell::new(None);
            m.level.set(depth);
            if prog.uses_random_search {
                m.seed_state_rng(from);
            }
            let res = {
                let (matched, action, problem) = (&mut matched, &mut action, &mut problem);

                let mut emit = |values: &[Option<Value>], act: &crate::action::Act| -> R<bool> {
                    let split = act.split();
                    if matched.is_some_and(|s| s != split) {
                        return Ok(false);
                    }

                    let count = match action {
                        Some((s, n)) if *s == split => {
                            *n += 1;
                            *n
                        }
                        _ => {
                            *action = Some((split, 1));
                            1
                        }
                    };
                    if count > cap {
                        over_cap = true;
                        return Ok(false);
                    }
                    if matched.is_some() {
                        return Ok(true);
                    }
                    let (Some((to, label, ..)), Some(want)) = (next, want.as_ref()) else {
                        let (expected, label) =
                            partial.ok_or_else(|| recovery("a missing partial successor"))?;
                        if values == expected {
                            if label.name != act.name || label.args != act.label().args {
                                return Err(recovery(
                                    "another action that builds the partial successor",
                                ));
                            }
                            *matched = Some(split);
                            boundary.set(Some(split));
                        }
                        return Ok(true);
                    };
                    let t = Succ::complete(values)
                        .ok_or_else(|| recovery("an incomplete successor"))?
                        .to_list();
                    let same_state = if held {
                        if listed(&t)? != *want {
                            return Ok(true);
                        }
                        true
                    } else {
                        let saved_rng = prog.uses_random_search.then(|| m.rng_state());
                        let key_res = keyed(&t, depth + 1, problem);
                        if let Some(r) = saved_rng {
                            m.set_rng_state(r);
                        }
                        let (key, norm_t) = key_res?;
                        m.level.set(depth);
                        if problem.is_some() {
                            return Ok(false);
                        }
                        if key != *want {
                            return Ok(true);
                        }
                        norm_t.as_ref().unwrap_or(&t) == to
                    };
                    let named = label
                        .as_ref()
                        .is_some_and(|l| l.name == act.name && l.args == act.label().args);
                    if !same_state {
                        *problem = Some("an earlier successor that fingerprints alike");
                        return Ok(false);
                    }
                    if !named
                        && (prog.plan.alias.is_some()
                            || (counterexample.is_some() && !prog.plan.postconditions.is_empty()))
                    {
                        *problem = Some("another action visible in the recovered trace");
                        return Ok(false);
                    }
                    if !named && counterexample.is_none() {
                        notes.labels.entry(j + 1).or_insert_with(|| act.label());
                    }
                    *matched = Some(split);
                    boundary.set(Some(split));
                    Ok(true)
                };
                let mut sink = Sink::Recovery(&boundary, &mut emit);
                enumerate_named(m, from, &mut buf, &mut sink)
            };
            buf.iter_mut().for_each(|x| *x = None);
            let final_action = j + 2 > expanded;
            if over_cap {
                if !final_action || problem.is_some() {
                    return Err(recovery(
                        "an action generating more than -maxSetSize successors",
                    ));
                }
                evidence.final_step =
                    StepEvidence::FailsLikeTlc(tr::RecoveryFailureKind::TooManyNextStates);
                return Ok(evidence);
            }
            match res {
                Ok(_) => {}
                // TLC never generates an action after the match's
                Err(f) if matched.is_some() && f.split.is_some() && f.split != matched => {
                    if f.fault.is_refusal() {
                        return Err(f.fault);
                    }
                }
                // TLC builds the entire matching action before it compares successors
                Err(f) if final_action && problem.is_none() => {
                    let Some(kind) = Raised::of(&f.fault).and_then(Raised::kind) else {
                        return Err(recovered_fault(f.fault));
                    };
                    notes.raised = TlcError::of(&f.fault);
                    evidence.final_step =
                        StepEvidence::FailsLikeTlc(tr::RecoveryFailureKind::EvalFault(kind));
                    return Ok(evidence);
                }
                Err(f) => return Err(recovered_fault(f.fault)),
            }
            if let Some(p) = problem {
                return Err(recovery(p));
            }
            let step = if held {
                &mut evidence.final_step
            } else if j + 2 == expanded && plan.performs(RecoveryPhase::LastStateRecovery) {
                &mut evidence.last_state
            } else {
                &mut evidence.prefix
            };
            if matched.is_none() {
                *step = StepEvidence::FailsLikeTlc(tr::RecoveryFailureKind::NoMatchingTransition);
                return Ok(evidence);
            }
            *step = StepEvidence::Clean;
            if let Some(p) = printer.as_deref_mut() {
                p.reached(m, j + 1)?;
            }
        }
        Ok(evidence)
    }

    /// The first successor of `from` Next generates in kept node `to`'s view under the VIEW,
    /// with its action, as TLC recovers a liveness counterexample's next state from its
    /// fingerprint: action by action with no CONSTRAINT, each action's successors in full, the
    /// first that fingerprints alike. What TLC's recovery fails on, an action generating more
    /// than `-maxSetSize` or an error, is refused. The VIEW calls no runtime operator, and
    /// any effect Next would run is refused rather than run again. `from` is at TLC level
    /// `level`, its depth in the trace
    fn first_of_view(
        &self,
        from: &List<Value>,
        to: u32,
        level: u64,
    ) -> R<Option<(Label, List<Value>)>> {
        let m = self.m;
        let (prints, regs) = (m.prints.borrow().len(), m.regs.borrow().clone());
        let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
        let r = m.with_levels(level, None, || self.first_of_view_in(from, to, level));
        m.effects.set(was);
        m.prints.borrow_mut().truncate(prints);
        *m.regs.borrow_mut() = regs;
        r
    }

    /// The first state Init generates in kept initial node `to`'s view under the VIEW, as TLC
    /// recovers a liveness counterexample's first state from its fingerprint: with no
    /// CONSTRAINT, so it may be one the CONSTRAINT prunes, ahead of the state `to` stands
    /// for. An error fingerprinting a state before the match, which TLC's recovery raises
    /// too, is refused, as is any effect Init would run again
    fn first_initial_of_view(&self, to: u32) -> R<List<Value>> {
        let m = self.m;
        let (prints, regs, level) = (
            m.prints.borrow().len(),
            m.regs.borrow().clone(),
            m.level.get(),
        );
        let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
        let r = self.first_initial_of_view_in(to);
        m.effects.set(was);
        m.level.set(level);
        m.prints.borrow_mut().truncate(prints);
        *m.regs.borrow_mut() = regs;
        r
    }

    /// [`Self::first_initial_of_view`]'s walk over Init's states
    fn first_initial_of_view_in(&self, to: u32) -> R<List<Value>> {
        let (m, prog) = (self.m, self.prog);
        let want = self.replay_key(to);
        let mut buf = vec![None; prog.hir.vars.len()];
        let mut found: Option<List<Value>> = None;
        m.level.set(0);
        let res = {
            let found = &mut found;
            let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
                // Tool.getState enumerates all of Init even after it finds the fingerprint
                if found.is_some() {
                    return Ok(true);
                }
                let t = t.to_list();
                let (key, norm_t) = self.key_and_state(&t, 1)?;
                let t = norm_t.unwrap_or(t);
                m.level.set(0);
                if key == want {
                    *found = Some(t);
                }
                Ok(true)
            };
            let mut sink = Sink::new(&mut emit);
            enumerate_init(m, self.init, &mut buf, &mut sink, None)
        };
        if let Err(f) = res {
            return Err(recovered_fault(f.fault));
        }
        found.ok_or_else(|| recovery("an initial state Init does not give again"))
    }

    /// [`Self::first_of_view`]'s walk over the successors of `from` at TLC level `level`, which
    /// leaves the machine's level there for the caller to restore
    /// How many actions TLC splits Next into, which its recovery and its liveness revisit
    /// generate one at a time
    fn recovery_actions(&self) -> R<usize> {
        self.m.next_actions().map(<[_]>::len).map_err(|e| match e {
            crate::action::split::SplitFailure::Refused(f) => f,
            crate::action::split::SplitFailure::Startup(m) => Fault::unsupported(m),
        })
    }

    fn first_of_view_in(
        &self,
        from: &List<Value>,
        to: u32,
        level: u64,
    ) -> R<Option<(Label, List<Value>)>> {
        let (m, prog) = (self.m, self.prog);
        let want = self.replay_key(to);
        let cap = prog.max_set_size;
        let mut buf = vec![None; prog.hir.vars.len()];
        // the match and the action it is in, once found
        let mut matched: Option<(u64, Label, List<Value>)> = None;
        let mut action: Option<(u64, u64)> = None;
        let mut problem: Option<&'static str> = None;
        m.level.set(level);
        // set once an action matched or passed the cap: TLC finishes that action and enters
        // no other
        let done = std::cell::Cell::new(false);
        let actions = self.recovery_actions()?;
        let res = {
            let (matched, action, problem) = (&mut matched, &mut action, &mut problem);
            let mut emit = |t: Succ<'_>, act: &crate::action::Act, _: &Known| -> R<bool> {
                let split = act.split();
                if matched.as_ref().is_some_and(|(s, ..)| *s != split) {
                    return Ok(false);
                }
                let count = match action {
                    Some((s, n)) if *s == split => {
                        *n += 1;
                        *n
                    }
                    _ => {
                        *action = Some((split, 1));
                        1
                    }
                };
                if count > cap {
                    *problem = Some("an action generating more than -maxSetSize successors");
                    done.set(true);
                    return Ok(false);
                }
                if matched.is_some() {
                    return Ok(true);
                }
                let t = t.to_list();
                let saved_rng = prog.uses_random_search.then(|| m.rng_state());
                let key_res = self.key_and_state(&t, level + 1);
                if let Some(r) = saved_rng {
                    m.set_rng_state(r);
                }
                let (key, norm_t) = key_res?;
                let t = norm_t.unwrap_or(t);
                m.level.set(level);
                if key == want {
                    *matched = Some((split, act.label(), t));
                    done.set(true);
                }
                Ok(true)
            };
            let mut sink = Sink::new(&mut emit);
            if prog.uses_random_search {
                m.seed_state_rng(from);
            }
            let mut res = Ok(0);
            for index in 0..actions {
                res = crate::action::action_states(m, from, &mut buf, index, &mut sink);
                buf.iter_mut().for_each(|x| *x = None);
                if res.is_err() || done.get() {
                    break;
                }
            }
            res
        };
        let split = matched.as_ref().map(|(s, ..)| *s);
        match res {
            Ok(_) => {}
            // TLC never generates an action after the match's
            Err(f) if split.is_some() && f.split.is_some() && f.split != split => {
                if f.fault.is_refusal() {
                    return Err(f.fault);
                }
            }
            Err(f) => return Err(recovered_fault(f.fault)),
        }
        if let Some(p) = problem {
            return Err(recovery(p));
        }
        Ok(matched.map(|(_, l, t)| (l, t)))
    }

    /// Every successor of `from`, in the order Next generates them, with its action's split,
    /// its action and the kept node of its view, if any, generated as
    /// [`Self::first_of_view`] generates them; None where generating them fails, an action
    /// generates more than `-maxSetSize`, or a VIEW raises an error, none of which TLC's
    /// recovery of one step need meet
    fn successors_by_view(&self, from: &List<Value>) -> Option<ViewSuccs> {
        let m = self.m;
        let (prints, regs, level, rng) = (
            m.prints.borrow().len(),
            m.regs.borrow().clone(),
            m.level.get(),
            m.rng_state(),
        );
        let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
        let r = self.successors_by_view_in(from);
        m.effects.set(was);
        m.level.set(level);
        m.set_rng_state(rng);
        m.prints.borrow_mut().truncate(prints);
        *m.regs.borrow_mut() = regs;
        r
    }

    /// [`Self::successors_by_view`]'s walk over the successors
    fn successors_by_view_in(&self, from: &List<Value>) -> Option<ViewSuccs> {
        let (m, prog) = (self.m, self.prog);
        let cap = prog.max_set_size;
        let mut buf = vec![None; prog.hir.vars.len()];
        let mut out: ViewSuccs = Vec::new();
        let mut run: Option<(u64, u64)> = None;
        let mut over = false;
        m.level.set(1);
        let res = {
            let (out, run, over) = (&mut out, &mut run, &mut over);
            let mut emit = |t: Succ<'_>, act: &crate::action::Act, _: &Known| -> R<bool> {
                let split = act.split();
                let count = match run {
                    Some((s, n)) if *s == split => {
                        *n += 1;
                        *n
                    }
                    _ => {
                        *run = Some((split, 1));
                        1
                    }
                };
                if count > cap {
                    *over = true;
                    return Ok(false);
                }
                let t = t.to_list();
                let saved_rng = prog.uses_random_search.then(|| m.rng_state());
                let key_res = self.key_and_state(&t, 2);
                if let Some(r) = saved_rng {
                    m.set_rng_state(r);
                }
                let (key, norm_t) = key_res?;
                let t = norm_t.unwrap_or(t);
                m.level.set(1);
                out.push((split, act.label(), t, self.node_of(&key)));
                Ok(true)
            };
            let mut sink = Sink::new(&mut emit);
            if prog.uses_random_search {
                m.seed_state_rng(from);
            }

            enumerate_named(m, from, &mut buf, &mut sink)
        };
        (res.is_ok() && !over).then_some(out)
    }

    /// The same key as key_and_state, including when the state itself is the key
    fn replay_key(&self, to: u32) -> Value {
        self.seen.keys.get(to as usize).cloned().unwrap_or_else(|| {
            Value::tuple(Items::small_shared(self.nodes[to as usize].state.clone()))
        })
    }

    /// The kept node whose key is `key`
    fn node_of(&self, key: &Value) -> Option<u32> {
        let seen = &self.seen;
        seen.table
            .find(key.hash64(), |&j| seen.keys[j as usize] == *key)
            .copied()
    }

    fn render(&self, path: &[Step], head: Head<'_>) -> R<Trace> {
        self.render_with(path, None, head)
    }

    /// [`Self::render`], with `last` after `path`: the state computing it failed on,
    /// `None` where Init or Next left a variable unassigned, as TLC traces it
    fn render_with(&self, path: &[Step], last: Option<&PartialStep>, head: Head<'_>) -> R<Trace> {
        let (displayed, last) = match self.finalizing.as_ref().and_then(|f| f.interrupted.get()) {
            None => (path, last),
            // the recovered path ends at the state a constraint failed on, which `last` holds
            // and TLC's printer never reached
            Some(prefix)
                if prefix.path == path.len() + usize::from(last.is_some())
                    && prefix.shown < prefix.path =>
            {
                (&path[..prefix.shown], None)
            }
            Some(_) => {
                return Err(Fault::Internal(
                    "interrupted recovery does not match the trace".into(),
                ));
            }
        };
        let done = self.finalizing.as_ref().map(|f| f.done.borrow());
        let labels = done.as_deref().and_then(Option::as_ref).map(|d| &d.labels);
        let rows: Vec<Row<'_>> = displayed
            .iter()
            .enumerate()
            .map(|(index, (s, label, pruned, _))| Row {
                vars: s.iter().map(Some).collect(),
                label: labels.and_then(|l| l.get(&index)).or(label.as_ref()),
                pruned: *pruned,
            })
            .chain(last.map(|(vars, label, pruned)| Row {
                vars: vars.iter().map(Option::as_ref).collect(),
                label: label.as_ref(),
                pruned: *pruned,
            }))
            .collect();
        let n = path.len();
        let (kind, name, mut text) = match head {
            Head::Deadlock => (
                ViolationKind::Deadlock.as_wire(),
                None,
                "Error: Deadlock reached.".to_string(),
            ),
            Head::Violated(x) => (
                ViolationKind::Invariant.as_wire(),
                Some(x),
                format!("Error: Invariant {x} is violated"),
            ),
            Head::InvariantError(x) => (
                ViolationKind::InvariantEvaluation.as_wire(),
                Some(x),
                format!("Error: Evaluating invariant {x} failed"),
            ),
            Head::Property(PropertyKind::Initial, x) => (
                "initial",
                Some(x),
                format!("Error: Property {x} is violated"),
            ),
            Head::Property(PropertyKind::Action, x) => (
                "action",
                Some(x),
                format!("Error: Action property {x} is violated"),
            ),
            Head::ActionPropertyError(x) => (
                ViolationKind::ActionError.as_wire(),
                Some(x),
                format!("Error: Evaluating action property {x} failed."),
            ),
            Head::Property(PropertyKind::SafetyTemporal, x) => (
                "temporal",
                Some(x),
                format!("Error: Temporal property {x} was violated."),
            ),
            Head::InitTemporal(atom) => (
                ViolationKind::AtomError.as_wire(),
                Some(atom),
                String::new(),
            ),
            Head::InitIncomplete => (
                "init evaluation",
                None,
                "Error: current state is not a legal state".to_string(),
            ),
            Head::Liveness(atom, assert) => (
                ViolationKind::AtomError.as_wire(),
                Some(atom),
                if assert {
                    format!(
                        "Error: Evaluating the liveness check {atom} failed.\nThe first argument of Assert evaluated to FALSE"
                    )
                } else {
                    format!("Error: Evaluating the liveness check {atom} failed")
                },
            ),
            Head::Next(a, cause) => {
                let with = a.map(|a| format!(" with action {a}")).unwrap_or_default();
                if cause.raised() == RaisedKind::Assert {
                    (
                        ViolationKind::Assert.as_wire(),
                        a,
                        format!(
                            "Error: The first argument of Assert evaluated to FALSE computing a successor of state {n}{with}"
                        ),
                    )
                } else {
                    (
                        "next evaluation",
                        a,
                        format!(
                            "Error: Evaluating Next failed computing a successor of state {n}{with}"
                        ),
                    )
                }
            }
        };
        let mut steps = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            let Row {
                vars: s,
                label,
                pruned,
            } = row;
            let action = label.map_or("Initial predicate", |l| &*l.name);
            let initial = matches!(
                head,
                Head::Violated(_) | Head::Property(PropertyKind::Initial, _)
            );
            if matches!(head, Head::InitTemporal(_) | Head::InitIncomplete) {
                if !text.is_empty() {
                    text.push('\n');
                }
                text.push_str("While working on the initial state:\n");
            } else if initial && n == 1 {
                text.push_str(" by the initial state:\n");
            } else {
                if i == 0 {
                    if matches!(head, Head::Property(PropertyKind::SafetyTemporal, _)) {
                        text.push_str(
                            "\n\nError: The following behavior constitutes a counter-example:\n\n",
                        );
                    } else {
                        text.push_str(if matches!(head, Head::Deadlock) {
                            "\n"
                        } else {
                            ".\n"
                        });
                        text.push_str("Error: The behavior up to this point is:\n");
                    }
                }
                text.push_str(&format!("State {}: <{action}>\n", i + 1));
            }
            let (shown, vars, tla) = show_state(self.prog, s.iter().copied())?;
            text.push_str(&shown);
            text.push_str("\n\n");
            let mut step = json!({
                "action": action,
                "state": i + 1,
                "tla": tla,
                "vars": vars,
            });
            // the dumps read an action's context from the arguments it was applied to
            if let Some(call) = label.and_then(Label::call) {
                step["call"] = json!(call);
            }
            if *pruned {
                step["pruned"] = json!(true);
            }
            sort_step_keys(&mut step);
            steps.push(step);
        }
        let json = json!({
            "trace": steps,
            "violation": {"kind": kind, "name": name},
        });
        Ok(Trace {
            recovery: None,
            text: text.trim_end().to_string(),
            json,
        })
    }
}

#[derive(Clone, Copy)]
enum Head<'a> {
    Deadlock,
    Violated(&'a str),
    InvariantError(&'a str),
    Property(PropertyKind, &'a str),
    ActionPropertyError(&'a str),
    InitIncomplete,
    InitTemporal(&'a str),
    Next(Option<&'a str>, NextCause),
    /// An error evaluating the named liveness atom, `true` for a false Assert
    Liveness(&'a str, bool),
}

/// Each successor of a state with its action's split, its action and the node of its view
type ViewSuccs = Vec<(u64, Label, List<Value>, Option<u32>)>;

/// TLC's recovery of a liveness counterexample's states under a VIEW (`live::Replay`): the
/// states it meets, numbered, and what it found from each, as the checks of the replay ask
/// for the same step many times
struct ViewReplay<'s, 'm, 'p> {
    search: &'s Search<'m, 'p>,
    states: RefCell<BudgetedVec<List<Value>>>,
    /// The states' numbers, keyed by state hash
    numbers: RefCell<BudgetedTable<u32>>,
    /// Each state's successors in the order Next generates them, or none where generating
    /// them all fails or one fingerprints with an error, which TLC's recovery may never
    /// reach, so each step from it is recovered alone
    succs: RefCell<HashMap<u32, Option<Rc<[ViewSucc]>>>>,
    /// The steps recovered alone, by state and node
    alone: RefCell<HashMap<(u32, u32), Option<Recovered>>>,
    /// The number of the first state Init generates in each initial node's view, by node
    initial: RefCell<HashMap<u32, u32>>,
}

/// A step recovered: its action and the number of the state it reached
type Recovered = (Label, u32);

/// A successor Next generated: its action's split, the action, its number and the node of
/// its view, if one was kept
struct ViewSucc {
    split: u64,
    label: Label,
    number: u32,
    node: Option<u32>,
}

impl<'s, 'm, 'p> ViewReplay<'s, 'm, 'p> {
    fn new(search: &'s Search<'m, 'p>) -> Self {
        ViewReplay {
            search,
            states: RefCell::default(),
            numbers: RefCell::default(),
            succs: RefCell::default(),
            alone: RefCell::default(),
            initial: RefCell::default(),
        }
    }

    /// Recover the concrete states TLC prints for a finite safety counterexample
    fn safety_path(&self, path: &[u32]) -> R<Vec<Step>> {
        use live::Replay;
        let mut current = self.initial(path[0])?;
        let mut steps = vec![(self.state(current), None, false, None)];
        for &to in &path[1..] {
            let (label, target) = self
                .first_of_view(current, to)?
                .ok_or_else(|| recovery("a missing safety step"))?;
            steps.push((self.state(target), Some(label), false, None));
            current = target;
        }
        Ok(steps)
    }

    /// The successors of the state numbered `from`, all of them, as [`ViewReplay::succs`]
    /// keeps them
    fn successors(&self, from: u32) -> R<Option<Rc<[ViewSucc]>>> {
        if let Some(hit) = self.succs.borrow().get(&from) {
            return Ok(hit.clone());
        }
        let s = live::Replay::state(self, from);
        let found = match self.search.successors_by_view(&s) {
            Some(all) => {
                let mut v = Vec::with_capacity(all.len());
                for (split, label, t, node) in all {
                    v.push(ViewSucc {
                        split,
                        label,
                        number: live::Replay::number(self, &t)?,
                        node,
                    });
                }
                Some(Rc::from(v))
            }
            None => None,
        };
        self.succs.borrow_mut().insert(from, found.clone());
        Ok(found)
    }
}

impl live::Replay for ViewReplay<'_, '_, '_> {
    fn recover_step(&self, from: Option<&List<Value>>, to: u32, level: u64) -> R<List<Value>> {
        let s = self.search;
        s.m.with_levels(0, None, || match from {
            None => s.first_initial_of_view_in(to),
            Some(from) => s
                .first_of_view_in(from, to, level)?
                .map(|(_, state)| state)
                .ok_or_else(|| recovery("a lasso step Next does not give again")),
        })
    }

    fn close_cycle(&self, from: &List<Value>, to: u32, level: u64) -> R<()> {
        let s = self.search;
        s.m.with_levels(level, None, || s.first_of_view_in(from, to, level))?
            .ok_or_else(|| recovery("a missing lasso closing action"))?;
        Ok(())
    }

    fn number(&self, s: &List<Value>) -> R<u32> {
        let h = Value::seq_hash(s.iter());
        let gate = &self.search.m.memory;
        let states = &mut *self.states.borrow_mut();
        let mut numbers = self.numbers.borrow_mut();
        if let Some(&n) = numbers.find(h, |&n| states[n as usize] == *s) {
            return Ok(n);
        }
        let n = node_id(states.len())?;
        let kept = states.len();
        states.push(s.clone(), Some(gate), || {
            format!("VIEW replay states ({kept} numbered)")
        })?;
        numbers.reserve(
            1,
            |&j| Value::seq_hash(states[j as usize].iter()),
            Some(gate),
            || format!("VIEW replay states ({kept} numbered)"),
        )?;
        numbers.insert_unique(h, n, |&j| Value::seq_hash(states[j as usize].iter()));
        Ok(n)
    }

    fn state(&self, n: u32) -> List<Value> {
        self.states.borrow()[n as usize].clone()
    }

    fn initial(&self, node: u32) -> R<u32> {
        let search = self.search;
        let kept = &search.nodes[node as usize].state;
        // with no active CONSTRAINT Init's first state in a view is the one the search kept for it
        if !search.m.constraints().prunes_states() {
            return self.number(kept);
        }
        if let Some(&hit) = self.initial.borrow().get(&node) {
            return Ok(hit);
        }
        let t = search.first_initial_of_view(node)?;
        let n = self.number(&t)?;
        self.initial.borrow_mut().insert(node, n);
        Ok(n)
    }

    fn first_of_view(&self, from: u32, to: u32) -> R<Option<(Label, u32)>> {
        if let Some(all) = self.successors(from)? {
            // TLC generates the actions one after another, each in full, up to the one the
            // match is in, and fails where one of those generates more than -maxSetSize
            let cap = self.search.prog.max_set_size;
            let mut run: Option<(u64, u64)> = None;
            let mut matched: Option<&ViewSucc> = None;
            for x in all.iter() {
                if matched.is_some_and(|m| m.split != x.split) {
                    break;
                }
                let count = match &mut run {
                    Some((split, n)) if *split == x.split => {
                        *n += 1;
                        *n
                    }
                    _ => {
                        run = Some((x.split, 1));
                        1
                    }
                };
                if count > cap {
                    return Err(recovery(
                        "an action generating more than -maxSetSize successors",
                    ));
                }
                if matched.is_none() && x.node == Some(to) {
                    matched = Some(x);
                }
            }
            return Ok(matched.map(|x| (x.label.clone(), x.number)));
        }
        if let Some(hit) = self.alone.borrow().get(&(from, to)) {
            return Ok(hit.clone());
        }
        let s = self.state(from);
        // the replay's successors are numbered by state alone, as [`Self::successors`] keeps
        // them, so it steps from each at the level of an initial state's successors
        let r = match self.search.first_of_view(&s, to, 1)? {
            Some((l, t)) => Some((l, self.number(&t)?)),
            None => None,
        };
        self.alone.borrow_mut().insert((from, to), r.clone());
        Ok(r)
    }
}

/// The refusal of a trace whose recovery from fingerprints meets `what`, as TLC's does
fn recovery(what: &str) -> Fault {
    Fault::unsupported(format!(
        "{what} where TLC recovers the counterexample's states from their fingerprints"
    ))
}

fn replay_stack(replay: Replay) -> KeepCallStack {
    match replay {
        Replay::Skipped => KeepCallStack::Cleared,
        Replay::Quiet | Replay::Violated(_) | Replay::Raised { .. } => KeepCallStack::Kept,
    }
}

fn expanded(states: usize) -> ExpandedState {
    if states <= 1 {
        ExpandedState::Initial
    } else {
        ExpandedState::Reached
    }
}

/// The refusal of a trace whose recovery raised `f`, which TLC raises recovering it too
fn recovered_fault(f: Fault) -> Fault {
    match f {
        u if u.is_refusal() => u,
        _ => recovery("an error"),
    }
}

// keep the report's stable metadata order without changing the record order in a state value
fn sort_step_keys(step: &mut Json) {
    if let Json::Object(fields) = step {
        fields.sort_keys();
        for key in ["tla", "vars"] {
            if let Some(Json::Object(vars)) = fields.get_mut(key) {
                vars.sort_keys();
            }
        }
    }
}

/// The first step of a recovery pass that failed as TLC's does, and how
fn fails_like_tlc(evidence: &PassEvidence) -> Option<tr::RecoveryFailureKind> {
    [evidence.prefix, evidence.last_state, evidence.final_step]
        .into_iter()
        .find_map(|step| match step {
            StepEvidence::FailsLikeTlc(kind) => Some(kind),
            StepEvidence::Clean
            | StepEvidence::NotRequired
            | StepEvidence::NotGathered
            | StepEvidence::Undetermined(_) => None,
        })
}

/// How a check that stopped at `f` ends, as TLC's finalizer rule reads it
fn failure_end(f: &Failure) -> CheckEnd {
    match f {
        Failure::Deadlock(_) | Failure::Invariant(_, _, Breach::False) | Failure::Property(..) => {
            CheckEnd::Answered
        }
        Failure::Next(b) => CheckEnd::Raised {
            before_deadlock: b.cause.raised_before_deadlock(),
            then_deadlocked: b.then_deadlocked,
        },
        Failure::Invariant(_, _, Breach::Error { .. })
        | Failure::InitPropertyError { .. }
        | Failure::ActionPropertyError { .. }
        | Failure::Liveness { .. } => CheckEnd::Raised {
            before_deadlock: false,
            then_deadlocked: false,
        },
    }
}

/// What TLC's liveness revisit of an expanded state runs again through the search: Next,
/// action by action, then the CONSTRAINT, ACTION_CONSTRAINT and VIEW on each successor,
/// adding nothing to the search's counts. An error there, which TLC raises from its liveness
/// checker, is refused, as is a successor the search never kept, which the search's own
/// expansion of the state would have kept
struct Revisit<'s, 'm, 'p> {
    search: &'s Search<'m, 'p>,
    buf: Vec<Option<Value>>,
}

impl<'s, 'm, 'p> Revisit<'s, 'm, 'p> {
    fn new(search: &'s Search<'m, 'p>) -> Self {
        let buf = vec![None; search.prog.hir.vars.len()];
        Revisit { search, buf }
    }
}

/// The refusal of an error TLC raises evaluating `what` on a liveness revisit
fn revisit_error(what: &str, fault: Fault) -> Fault {
    if fault.is_tlc_error() {
        Fault::unsupported(format!(
            "{what} raising on TLC's liveness revisit of an expanded state: {}",
            fault.message()
        ))
    } else {
        fault
    }
}

impl<'p> live::Regenerate<'p> for Revisit<'_, '_, 'p> {
    fn actions(&mut self) -> R<usize> {
        self.search.recovery_actions()
    }

    fn next_states(
        &mut self,
        action: usize,
        s: &[Value],
        level: u64,
    ) -> R<Vec<(List<Value>, Label)>> {
        let (m, prog) = (self.search.m, self.search.prog);
        m.level.set(level);
        if prog.uses_random_search {
            m.seed_state_rng(s);
        }
        if prog.uses_trace {
            return Err(Fault::unsupported(
                "TLCExt!Trace in Next on TLC's liveness revisit of an expanded state",
            ));
        }
        let mut out = Vec::new();
        let mut emit = |t: Succ<'_>, act: &crate::action::Act, _: &Known| -> R<bool> {
            out.push((t.to_list(), act.label()));
            Ok(true)
        };
        let mut sink = Sink::new(&mut emit);
        m.enter_stage(crate::eval::Stage::Ordered);
        let result = crate::action::action_states(m, s, &mut self.buf, action, &mut sink);
        m.enter_stage(crate::eval::Stage::Search);
        result.map_err(|f| revisit_error("Next", f.fault))?;
        Ok(out)
    }

    fn kept(&mut self, s: &[Value], t: &List<Value>, level: u64) -> R<Option<u32>> {
        let search = self.search;
        let m = search.m;
        m.enter_stage(crate::eval::Stage::Ordered);
        let judged = m.judge(Some(s), St::Full(t), level, &Known::NONE, search.checks);
        m.enter_stage(crate::eval::Stage::Search);
        match judged {
            Ok(InModel::Kept) => {}
            Ok(InModel::Pruned) => return Ok(None),
            Ok(InModel::NotBoolean(_, why)) => {
                return Err(revisit_error("a CONSTRAINT", Fault::eval(why.to_string())));
            }
            Err((_, fault)) => return Err(revisit_error("a CONSTRAINT", fault)),
        }
        match search.kept_id(t, level)? {
            Some(id) => Ok(Some(id)),
            None => Err(Fault::unsupported(
                "a successor TLC's liveness revisit generates that the search's expansion of \
                 the same state never kept",
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trace_metadata_sort_preserves_record_field_order() {
        let mut v = json!({"vars": {"y": 1, "x": [ {"d": 1, "c": 2} ]}, "state": 1});
        sort_step_keys(&mut v);
        assert_eq!(
            serde_json::to_string(&v).unwrap(),
            r#"{"state":1,"vars":{"x":[{"d":1,"c":2}],"y":1}}"#
        );
    }

    #[test]
    fn a_node_id_past_u32_is_refused_rather_than_wrapped() {
        let last = u32::MAX as usize;
        assert_eq!(node_id(last).ok(), Some(u32::MAX));
        assert_eq!(node_id(0).ok(), Some(0));
        match node_id(last + 1) {
            Err(Fault::Unsupported(m)) => assert!(m.contains("4294967296"), "{m}"),
            other => panic!("expected a refusal, got {other:?}"),
        }
    }

    /// Comparing a replayed successor with the compiled evidence leaves a lazy union it holds
    /// unlisted, as TLC has not converted it: a later walk still meets its repeats
    #[test]
    fn replay_compares_without_listing_a_union_in_place() {
        let b = Budget::TLC32_TEST;
        let ints = |xs: &[i64]| Value::set(xs.iter().copied().map(Value::Int).collect(), b, true);
        let cup = Value::Lazy(value::LazySet::new(Lazy::cup(
            ints(&[1, 2]).unwrap(),
            ints(&[2, 3]).unwrap(),
        )));
        let actual = [cup];
        assert!(super::replay_matches(b, actual.iter(), &[ints(&[1, 2, 3]).unwrap()]).unwrap());
        assert!(!super::replay_matches(b, actual.iter(), &[ints(&[1, 2]).unwrap()]).unwrap());
        let Value::Lazy(l) = &actual[0] else {
            panic!("a lazy union")
        };
        assert!(l.union_listing().is_some_and(|listed| !listed.known()));
    }

    #[test]
    fn replay_checks_the_members_of_unlisted_tuple_sets() {
        let b = Budget::TLC32_TEST;
        let tuple = |i| Value::seq(vec![Value::Int(i)], b).unwrap();
        let actual = [Value::enumeration(vec![tuple(2), tuple(1), tuple(2)], b).unwrap()];
        let listed = |i| Value::set(vec![tuple(1), tuple(i)], b, true).unwrap();
        assert_ne!(actual[0], listed(2));
        assert!(super::replay_matches(b, actual.iter(), &[listed(2)]).unwrap());
        assert!(!super::replay_matches(b, actual.iter(), &[listed(3)]).unwrap());
        assert!(!super::replay_matches(b, actual.iter(), &[]).unwrap());
    }

    #[test]
    fn a_packed_partial_state_matches_a_literal_in_insertion_order() {
        let b = Budget::TLC32_TEST;
        let tuple = |i| Value::seq(vec![Value::Int(i)], b).unwrap();
        let listed = |i| Value::set(vec![tuple(1), tuple(i)], b, true).unwrap();
        let words = super::StateWords::Packed(HashMap::from([(vec![7u64], vec![listed(2)])]));
        let state = |w: Option<u64>| super::claim::PartialState { words: vec![w] };
        let actual = Value::enumeration(vec![tuple(2), tuple(1), tuple(2)], b).unwrap();
        assert_ne!(actual, listed(2));
        assert!(
            words
                .partial_matches(b, &[Some(actual.clone())], &state(Some(7)))
                .unwrap()
        );
        assert!(
            !words
                .partial_matches(b, &[Some(actual.clone())], &state(Some(8)))
                .unwrap()
        );
        assert!(!words.partial_matches(b, &[None], &state(Some(7))).unwrap());
        assert!(
            !words
                .partial_matches(b, &[Some(actual)], &state(None))
                .unwrap()
        );
        assert!(
            !words
                .partial_matches(b, &[Some(listed(3))], &state(Some(7)))
                .unwrap()
        );
    }

    #[test]
    fn permute_reorders_sets_of_model_values() {
        let i = crate::value::Interner::default();
        let (a, b) = (i.atom("a"), i.atom("b"));
        let p: HashMap<Atom, Value> = [
            (a.clone(), Value::Model(b.clone())),
            (b.clone(), Value::Model(a.clone())),
        ]
        .into_iter()
        .collect();
        let budget = Budget::TLC32_TEST;
        let s = Value::seq(vec![Value::Model(a.clone()), Value::Int(1)], budget).unwrap();
        let q = permute(&s, &p, budget).unwrap();
        assert_eq!(
            q,
            Value::seq(vec![Value::Model(b), Value::Int(1)], budget).unwrap()
        );
        let _ = crate::value::eq(&q, &s, budget).unwrap();
        let f = Value::fun(
            vec![(Value::Str(i.atom("0")), Value::Model(a))],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        assert_eq!(
            permute(&f, &p, budget).unwrap().to_string(),
            r#"("0" :> b)"#
        );
    }

    #[test]
    fn min_orbit_picks_tlc_least_representative_and_errors_on_incomparable() {
        let i = crate::value::Interner::default();
        let (b1, u) = (i.atom("b_1"), i.atom("u"));
        let (a1, a2, a3) = (i.atom("a_1"), i.atom("a_2"), i.atom("a_3"));
        let (p1, p2, p3) = (i.atom("p1"), i.atom("p2"), i.atom("p3"));
        let (fk, fp) = (i.atom("k"), i.atom("peer"));
        let budget = Budget::TLC32_TEST;

        let perm = |x: &Atom, y: &Atom, z: &Atom| -> HashMap<Atom, Value> {
            [
                (p1.clone(), Value::Model(x.clone())),
                (p2.clone(), Value::Model(y.clone())),
                (p3.clone(), Value::Model(z.clone())),
            ]
            .into_iter()
            .collect()
        };
        let perms = group(
            vec![
                perm(&p1, &p2, &p3),
                perm(&p1, &p3, &p2),
                perm(&p2, &p1, &p3),
                perm(&p2, &p3, &p1),
                perm(&p3, &p1, &p2),
                perm(&p3, &p2, &p1),
            ],
            &|| false,
        )
        .unwrap();
        assert_eq!(perms.len(), 5);

        let fun3 = |v1: Value, v2: Value, v3: Value| -> List<Value> {
            let f = Value::fun(
                vec![
                    (Value::Model(p1.clone()), v1),
                    (Value::Model(p2.clone()), v2),
                    (Value::Model(p3.clone()), v3),
                ],
                crate::value::Dom::Listed,
                budget,
            )
            .unwrap();
            List::try_from_slice(&[f]).unwrap()
        };

        // Comparable integers: every orbit member picks (p1 :> 1 @@ p2 :> 2 @@ p3 :> 3)
        let int_min = fun3(Value::Int(1), Value::Int(2), Value::Int(3));
        let o = min_orbit(&int_min, &perms, budget).unwrap();
        assert_eq!((o.state, o.changed), (int_min.clone(), false));
        for state in [
            fun3(Value::Int(2), Value::Int(3), Value::Int(1)),
            fun3(Value::Int(3), Value::Int(1), Value::Int(2)),
        ] {
            let o = min_orbit(&state, &perms, budget).unwrap();
            assert_eq!((o.state, o.changed), (int_min.clone(), true));
        }

        // Comparable same-type model values
        let mod_min = fun3(
            Value::Model(a1.clone()),
            Value::Model(a2.clone()),
            Value::Model(a3.clone()),
        );
        for (state, want_changed) in [
            (mod_min.clone(), false),
            (
                fun3(
                    Value::Model(a2.clone()),
                    Value::Model(a3.clone()),
                    Value::Model(a1.clone()),
                ),
                true,
            ),
            (
                fun3(Value::Model(a3), Value::Model(a1), Value::Model(a2)),
                true,
            ),
        ] {
            let o = min_orbit(&state, &perms, budget).unwrap();
            assert_eq!((o.state, o.changed), (mod_min.clone(), want_changed));
        }

        // Comparable records under cyclic ring permutations
        let rec = |k: i64, peer: &Atom| {
            Value::rec(
                vec![
                    (fk.clone(), Value::Int(k)),
                    (fp.clone(), Value::Model(peer.clone())),
                ],
                budget,
            )
            .unwrap()
        };
        let rec_min = fun3(rec(1, &p2), rec(2, &p3), rec(3, &p1));
        for (state, want_changed) in [
            (rec_min.clone(), false),
            (fun3(rec(3, &p2), rec(1, &p3), rec(2, &p1)), true),
            (fun3(rec(2, &p2), rec(3, &p3), rec(1, &p1)), true),
        ] {
            let o = min_orbit(&state, &perms, budget).unwrap();
            assert_eq!((o.state, o.changed), (rec_min.clone(), want_changed));
        }

        // Different-sized functions compare by cardinality first (F1 < F3 < F2)
        let f1 = Value::fun(
            vec![(Value::Bool(false), Value::Int(1))],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        let f2 = Value::fun(
            vec![
                (Value::Int(0), Value::Int(1)),
                (Value::Int(1), Value::Int(1)),
            ],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        let f3 = Value::fun(
            vec![
                (Value::Int(-1), Value::Int(1)),
                (Value::Int(2), Value::Int(1)),
            ],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        let fun_min = fun3(f1.clone(), f3.clone(), f2.clone());
        for state in [
            fun3(f1.clone(), f2.clone(), f3.clone()),
            fun3(f2.clone(), f3.clone(), f1.clone()),
            fun3(f3, f1.clone(), f2),
        ] {
            assert_eq!(min_orbit(&state, &perms, budget).unwrap().state, fun_min);
        }

        // Incomparable scalar cycle (u, FALSE, b_1) fails with TLC eval error
        let bad_scalar = fun3(Value::Model(u), Value::Bool(false), Value::Model(b1));
        assert!(
            matches!(min_orbit(&bad_scalar, &perms, budget), Err(Fault::Eval(_))),
            "expected Fault::Eval for incomparable scalar cycle"
        );

        // Equal-sized incomparable function domains fail with TLC eval error
        let g2 = Value::fun(
            vec![(Value::Int(0), Value::Int(1))],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        let g3 = Value::fun(
            vec![(
                Value::set(vec![Value::Int(0)], budget, false).unwrap(),
                Value::Int(1),
            )],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        let bad_fun = fun3(f1, g2, g3);
        assert!(
            matches!(min_orbit(&bad_fun, &perms, budget), Err(Fault::Eval(_))),
            "expected Fault::Eval for equal-sized incomparable function domains"
        );
    }
}
