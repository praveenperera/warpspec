//! Expression frames belong to one diagnostic evaluation on one machine

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind, OpId, VarId};
use warpspec_tlc_value::{SetSource, val::ValueSources};

use crate::{
    CheckError,
    check::Permutations,
    error::{Fault, R, TlcError},
    eval::{Ctx, Handle, Machine, Printing, Provenance, Register, Shown, St},
    load::SpecLoc,
    value::{self, Lazy, LazyFilterId, LazyFunId, Origin, Value},
};

/// A failure together with the frames active when it was raised
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluationDiagnostic {
    /// The error caught by the diagnostic evaluator
    pub fault: CheckError,
    /// The active expression stack and any value source
    pub stack: DiagnosticStack,
}

/// TLC distinguishes evaluation frames from an operation on a value built during replay
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DiagnosticStack {
    /// The active expressions, starting with the outermost one
    Nested(Vec<SpecLoc>),
    /// The value operation adds its receiver's construction site
    Fingerprint {
        /// Expressions active at the operation
        frames: Vec<SpecLoc>,
        /// The expression that constructed the receiver, none where the interpreter knows the
        /// operation applied to a value the expression built but not where it built it
        source: Option<SpecLoc>,
        /// Expressions TLC's frozen stack kept after the source, as its pass went past the
        /// failure
        pushed: Vec<SpecLoc>,
    },
    /// The operation failed fingerprinting the state (`TLCState.fingerPrint`, as a VIEW
    /// is), which runs outside TLC's call-stack tool, so the trace holds only the receiver's
    /// construction site
    State {
        /// The expression that constructed the receiver
        source: SpecLoc,
    },
    /// The interpreter cannot tell whether the operation's receiver held a source, which
    /// decides which of the stacks above TLC prints
    Unplaced,
}

impl ValueSource {
    /// Where an error the value raises itself leaves through, rather than one of its parts
    pub(crate) fn own(self) -> Self {
        match self {
            Self::Viewed(_) => Self::Unsourced,
            Self::Built(_)
            | Self::Unsourced
            | Self::Decoded
            | Self::Closure(_)
            | Self::Unknown
            | Self::Undecided => self,
        }
    }

    /// The same value reached through a name or a value that holds it, whose earlier uses may
    /// have sorted it
    pub(crate) fn kept(self) -> Self {
        match self {
            Self::Viewed(v) if v.order == Arrangement::AsBuilt => Self::Viewed(Viewed {
                order: Arrangement::Either,
                ..v
            }),
            _ => self,
        }
    }

    /// The same value once a use has sorted it
    pub(crate) fn sorted(self) -> Self {
        match self {
            Self::Viewed(v) => Self::Viewed(Viewed {
                order: Arrangement::Sorted,
                ..v
            }),
            _ => self,
        }
    }

    /// The source an error leaves through where this receiver's operation asks an operand from
    /// `operand` to compare itself: a receiver built in the pass wraps whatever the operand
    /// raises, and one with no source wraps nothing
    pub(crate) fn with_operand(self, operand: Self) -> Self {
        match (self, operand) {
            (Self::Viewed(v), _) if !v.holds => Self::Unsourced.with_operand(operand),
            (_, Self::Viewed(v)) if !v.holds => self.with_operand(Self::Unsourced),
            (Self::Undecided, _) | (Self::Viewed(_) | Self::Unknown, Self::Undecided) => {
                Self::Undecided
            }
            (Self::Built(_), _)
            | (
                Self::Unsourced | Self::Decoded | Self::Closure(_),
                Self::Unsourced | Self::Decoded,
            )
            | (Self::Closure(_), Self::Closure(_)) => self,
            (Self::Unsourced | Self::Decoded, Self::Closure(_))
            | (Self::Unsourced | Self::Decoded | Self::Closure(_), Self::Undecided) => operand,
            (
                Self::Unsourced | Self::Decoded | Self::Closure(_),
                Self::Built(_) | Self::Viewed(_) | Self::Unknown,
            )
            | (Self::Viewed(_) | Self::Unknown, _) => Self::Unknown,
        }
    }
}

impl DiagnosticStack {
    /// Adds the expressions TLC's frozen stack kept after the failure, in push order
    fn keep(&mut self, later: Vec<SpecLoc>) {
        match self {
            DiagnosticStack::Nested(frames) => frames.extend(later),
            DiagnosticStack::Fingerprint { pushed, .. } => pushed.extend(later),
            // the exception holds no call stack to freeze
            DiagnosticStack::State { .. } | DiagnosticStack::Unplaced => {}
        }
    }
}

/// How TLC's call-stack tool raises the failure a diagnostic evaluation holds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Thrown {
    /// A `FingerprintException`: an operation on a value the replay built, with its source
    Fingerprint,
    /// An exception raised where it is, outside any value's source: the evaluator's own error,
    /// or an operation on a value TLC holds with no source
    Nested,
    /// An operation on a value whose source the interpreter cannot tell, which TLC raises as a
    /// `FingerprintException` only when its replay built that value. The error is TLC's
    UnknownSource,
    /// TLC may raise another error in place of this one: it asks one of two values that fail
    /// differently, or the message prints a value TLC may fail to print
    UnknownError,
}

/// Why the interpreter cannot tell how TLC raises a held failure
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Doubt {
    /// It left an operation on a value that may hold a source, which would have caught it
    Receiver,
    /// It left this closure, which holds no source, for a value's code that may hold one,
    /// unless the expression listing the closure turns out to have asked it directly
    Closure(Handle),
    /// Its message prints a value TLC may fail to print
    Message,
    /// TLC asks one of two values, whose errors differ
    Asked,
}

/// What the handler of a value operation (`if (hasSource())`) sees of its receiver
enum Receiver<'a> {
    /// It holds a source, none where the interpreter does not know which
    Sourced(Option<&'a SpecLoc>),
    Unsourced,
    /// A closure kept lazy, which holds no source and adds nothing to what its own code raises
    Closure(Handle),
    Unknown,
    /// One of two whose errors differ
    Undecided,
}

/// The exception TLC has in flight, as far as the evaluation unwinding from it can tell
#[derive(Clone)]
struct Frozen {
    diagnostic: EvaluationDiagnostic,
    doubt: Option<Doubt>,
    /// Whether an expression has already unwound from it. `CallStackTool` freezes its stack
    /// there, after which a value that catches the exception adds no source to what is printed
    unwound: bool,
    /// The last expression of the stack held, which TLC prints once when pushed again next
    top: Option<ExprId>,
}

impl Frozen {
    /// The exception leaves an operation on `receiver`, whose handler wraps it in a
    /// `FingerprintException` exactly where the receiver holds a source
    fn leaves(&mut self, receiver: Receiver<'_>, untraced: bool) {
        match receiver {
            Receiver::Unsourced => {}
            Receiver::Closure(id) => {
                if self.doubt == Some(Doubt::Closure(id)) {
                    self.doubt = None;
                }
            }
            Receiver::Unknown => {
                if matches!(self.diagnostic.stack, DiagnosticStack::Nested(_))
                    && !matches!(self.doubt, Some(Doubt::Message | Doubt::Asked))
                {
                    self.doubt = Some(Doubt::Receiver);
                }
            }
            Receiver::Undecided => {
                if matches!(self.diagnostic.stack, DiagnosticStack::Nested(_)) {
                    self.doubt = Some(Doubt::Asked);
                }
            }
            Receiver::Sourced(at) => {
                // whatever caught it before, this receiver's handler makes the outer exception
                if matches!(
                    self.doubt,
                    Some(Doubt::Receiver | Doubt::Closure(_) | Doubt::Asked)
                ) {
                    self.doubt = None;
                }
                let at = at.filter(|_| !self.unwound);
                let stack = &mut self.diagnostic.stack;
                if let DiagnosticStack::Nested(frames) = stack {
                    *stack = match at {
                        Some(source) if untraced => DiagnosticStack::State {
                            source: source.clone(),
                        },
                        _ => DiagnosticStack::Fingerprint {
                            frames: std::mem::take(frames),
                            source: at.cloned(),
                            pushed: Vec::new(),
                        },
                    };
                }
            }
        }
    }
}

/// TLC's call stack once frozen on a failure its pass goes past (`CallStack.freeze`): every
/// pop is a no-op and every push stays
struct GoneOn {
    /// The last expression the stack held when frozen
    top: Option<ExprId>,
    /// The expressions pushed since, each printed once where it follows itself
    pushed: Vec<ExprId>,
}

/// What a diagnostic evaluation replays: TLC's call-stack tool gives every tuple and record
/// it builds there its source, which a variable of the state the pass builds keeps
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DiagnosticPass {
    /// TLC's second pass over Init, which builds each initial state
    Init,
    /// A step from a state the search kept, which builds each successor, while the state it
    /// leaves holds values the search built before the replay, with no source
    Step,
}

/// Where a value an operation applies to came from, as TLC's call-stack tool records it,
/// which decides how a diagnostic pass raises the operation's error
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ValueSource {
    /// The pass built it at this expression (`Tool.evalAppl` sets its source): the
    /// operation's error is a `FingerprintException` naming the expression
    Built(BuildSite),
    /// TLC holds it with no source, as a constant computed at startup or a value of the state
    /// a step leaves: the operation's error is raised where the operation is
    Unsourced,
    /// A VIEW built it, which TLC evaluates with no call-stack tool, so it holds no source
    Viewed(Viewed),
    /// The Java decoder builds the entire graph, including its keys, outside Tool.setSource.
    Decoded,
    /// A filter or function TLC keeps lazy, which `CallStackTool` copies without its source
    Closure(Handle),
    /// The interpreter cannot tell which ([`Thrown::UnknownSource`])
    Unknown,
    /// The interpreter cannot tell which of two values TLC asks, whose errors differ
    /// ([`Thrown::UnknownError`])
    Undecided,
}

/// What decides how an error leaves a value a VIEW built, which wraps none itself
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Viewed {
    /// Whether a part of it may hold a source, as one the state holds does. An error that part
    /// raises leaves through it
    pub(crate) holds: bool,
    /// Where it is a set, how TLC holds its members
    pub(crate) order: Arrangement,
}

/// How TLC holds the members of a set enumeration, which decides what a comparison asks:
/// each member of an unsorted one, in turn, but the value sought of a sorted one
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Arrangement {
    /// As the expression that built it lists them
    AsBuilt,
    Sorted,
    /// As built unless an earlier use sorted them
    Either,
}

/// The expression TLC's call-stack tool built a value at. Only [`Machine::built_at`], which knows
/// whether that tool is the one running, makes one
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BuildSite(ExprId);

impl BuildSite {
    pub(crate) fn expr(self) -> ExprId {
        self.0
    }
}

/// Which of TLC's tools made a function or filter it holds unbuilt, which evaluates its body
/// whichever tool asks for it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Maker {
    /// The search's, before any diagnostic pass, or outside one
    Search,
    /// The pass's call-stack tool, which gives what the body builds its source
    CallStack,
    /// The plain tool, with which the pass evaluates a VIEW or a liveness atom
    Plain,
}

/// A failure a diagnostic pass placed, set aside while it looks for one TLC meets first
pub(crate) struct HeldFailure(Option<Frozen>);

/// What an expression reads that the evaluation before it may have given a source
enum SourcedReads {
    /// These variables of the state
    Variables(Vec<VarId>),
    /// More than the state, such as a register, whose value keeps the source it was written with
    Anything,
}

impl SourcedReads {
    /// Whether a value it reads may hold a source, where the variables of the state that may
    /// are `held`
    fn may_hold_source(&self, held: &[bool]) -> bool {
        match self {
            Self::Anything => true,
            Self::Variables(vars) => vars
                .iter()
                .any(|v| held.get(v.index()).copied().unwrap_or(false)),
        }
    }
}

/// Whether each variable's value in state `t` may hold a source
fn may_hold_sources(t: St<'_>) -> Vec<bool> {
    match t {
        St::None => Vec::new(),
        St::Full(t) => t.iter().map(|v| !is_scalar(v)).collect(),
        St::Partial(t) => t
            .iter()
            .map(|v| v.as_ref().is_some_and(|v| !is_scalar(v)))
            .collect(),
    }
}

#[derive(Default)]
pub(crate) struct CallStack {
    pass: Cell<Option<DiagnosticPass>>,
    sources: Cell<ValueSources>,
    /// What the cfg's VIEW reads, computed at its first evaluation
    view: OnceCell<SourcedReads>,
    /// What each part of the VIEW that no operator, bound or LET around it gives a value reads,
    /// computed when a diagnostic pass first evaluates the VIEW
    view_parts: OnceCell<HashMap<ExprId, SourcedReads>>,
    /// Whether each variable of the state the VIEW now reads may hold a source
    held: RefCell<Vec<bool>>,
    frames: RefCell<Vec<ExprId>>,
    failure: RefCell<Option<Frozen>>,
    /// Where each variable's value in the state the pass builds came from: Init's state, or
    /// the successor of the step it replays
    built: RefCell<Vec<Provenance>>,
    /// Where the registers the pass wrote got their values. Any other holds one from before the
    /// pass, with no source
    registers: RefCell<HashMap<Register, Provenance>>,
    /// The functions built during the pass. What any other holds was built before it
    functions: RefCell<HashSet<LazyFunId>>,
    /// Each value a `\cup` with an empty set or a `DOMAIN` returned as its result in this pass
    /// without making it, with the object and the source that gave it
    adopted: RefCell<HashMap<Value, Vec<(Value, BuildSite)>>>,
    /// What each `TLCGet` the pass ran read, named by its key's expression
    reads: RefCell<HashMap<ExprId, Reads>>,
    /// The frozen stack of a pass going past its failure
    gone_on: RefCell<Option<GoneOn>>,
    /// Whether a filter let through an error it would have caught had no value's source wrapped
    /// it, so its message is not the one the first pass met
    escaped: Cell<bool>,
}

/// What the runs of one `TLCGet` read, and where from
enum Reads {
    /// Every value came from one place
    From(Provenance),
    /// The values read, and where each came from, unknown where one came from two places
    Each(Vec<(Value, Provenance)>),
}

/// Where every one of `reads` came from, unknown where they differ
fn one_source<'a>(mut reads: impl Iterator<Item = &'a (Value, Provenance)>) -> Provenance {
    match reads.next() {
        Some((_, from)) if reads.all(|(_, held)| held == from) => from.clone(),
        _ => Provenance::UNKNOWN,
    }
}

impl Reads {
    /// The most values told apart
    const LIMIT: usize = 64;

    fn add(&mut self, value: &Value, from: Provenance) {
        match self {
            Self::From(held) if *held == from => {}
            Self::From(_) => *self = Self::From(Provenance::UNKNOWN),
            Self::Each(reads) => {
                if let Some((_, held)) = reads.iter_mut().find(|(v, _)| value::shares(v, value)) {
                    if *held != from {
                        *held = Provenance::UNKNOWN;
                    }
                } else if reads.len() < Self::LIMIT {
                    reads.push((value.clone(), from));
                } else {
                    let one = reads.iter().all(|(_, held)| *held == from);
                    *self = Self::From(if one { from } else { Provenance::UNKNOWN });
                }
            }
        }
    }
}

/// Whether `v` is a value TLC's call-stack tool never gives a source
pub(crate) fn is_scalar(v: &Value) -> bool {
    matches!(
        v,
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
    )
}

/// Whether TLC is known to hold the equal values `a` and `b` as one object
fn one_object(a: &Value, b: &Value) -> bool {
    crate::value::shares(a, b) || crate::value::always_one_object(b)
}

/// The sources of `permuted`, the state SYMMETRY puts in place of the `built` one a pass holds:
/// `permute` makes a new value, with no source, of each it changes. One that is equal may still
/// be new, as a set of permuted members is
pub(crate) fn permuted_sources(built: &[Value], permuted: &[Value]) -> Vec<Provenance> {
    built
        .iter()
        .zip(permuted)
        .map(|(old, new)| match old == new {
            true => Provenance::UNKNOWN,
            false => Provenance::of(ValueSource::Unsourced),
        })
        .collect()
}

impl Machine<'_> {
    pub(crate) fn start_diagnostic(&self, pass: DiagnosticPass) {
        self.calls.pass.set(Some(pass));
        self.calls.failure.take();
        self.calls.gone_on.take();
        self.calls.escaped.set(false);
        self.calls.functions.borrow_mut().clear();
        self.forget_sources();
    }

    /// Notes that a filter let `fault` through. `SetPredValue.member` catches an `EvalException`
    /// and raises its own error, but not the `FingerprintException` a source makes of one, which
    /// `demote_module` keeps as the evaluator's own class
    pub(crate) fn escapes_filter(&self, fault: &Fault) {
        if self.in_diagnostic() && matches!(fault, Fault::Sourced(_) | Fault::Eval(_)) {
            self.calls.escaped.set(true);
        }
    }

    /// Whether the error the pass met may print another message than the first pass's
    pub(crate) fn error_escaped(&self) -> bool {
        self.calls.escaped.get()
    }

    /// Forgets where the values a pass keeps came from
    fn forget_sources(&self) {
        self.calls.built.borrow_mut().clear();
        self.calls.registers.borrow_mut().clear();
        self.calls.reads.borrow_mut().clear();
        self.calls.adopted.borrow_mut().clear();
    }

    pub(crate) fn finish_diagnostic(&self) -> Option<EvaluationDiagnostic> {
        self.calls.pass.set(None);
        self.calls.gone_on.take();
        self.forget_sources();
        self.calls.failure.take().map(|f| f.diagnostic)
    }

    /// Records that the pass wrote register `to` a value from `from`
    pub(crate) fn register_written(&self, to: Register, from: Provenance) {
        if self.in_diagnostic() {
            self.calls.registers.borrow_mut().insert(to, from);
        }
    }

    /// Records that the pass read `value` from register `of` with the key `key` writes, none where
    /// it read one from `other` instead
    pub(crate) fn register_read(
        &self,
        (key, value): (&Expr, &Value),
        of: Option<Register>,
        other: impl FnOnce() -> Provenance,
    ) {
        if !self.in_diagnostic() {
            return;
        }
        let from = match of {
            Some(r) => {
                (self.calls.registers.borrow().get(&r).cloned()).unwrap_or(Provenance::UNSOURCED)
            }
            None => other(),
        };
        (self.calls.reads.borrow_mut().entry(key.id()))
            .or_insert_with(|| Reads::Each(Vec::new()))
            .add(value, from);
    }

    /// Where the value the `TLCGet` of `key` read came from, which is `value` where the caller
    /// knows it. None where the pass has run none
    pub(crate) fn read_source(&self, key: &Expr, value: Option<&Value>) -> Option<Provenance> {
        let reads = self.calls.reads.borrow();
        Some(match reads.get(&key.id())? {
            Reads::From(from) => from.clone(),
            Reads::Each(reads) => match value {
                Some(value) => match reads.iter().find(|(v, _)| value::shares(v, value)) {
                    Some((_, from)) => from.clone(),
                    None => one_source(reads.iter().filter(|(v, _)| v == value)),
                },
                None => one_source(reads.iter()),
            },
        })
    }

    /// Records that the walk building the pass's state assigned variable `var` a value from
    /// `from`, giving what it held before, which the walk restores as it backtracks
    pub(crate) fn hold_source(&self, var: usize, from: Provenance) -> Provenance {
        if self.calls.pass.get().is_none() {
            return Provenance::UNKNOWN;
        }
        let mut built = self.calls.built.borrow_mut();
        if built.len() <= var {
            built.resize(var + 1, Provenance::UNKNOWN);
        }
        std::mem::replace(&mut built[var], from)
    }

    /// Where each variable of the state the walk has built so far came from, which its checks
    /// read once the walk has moved on ([`Self::checking_built`])
    pub(crate) fn built_sources(&self) -> Vec<Provenance> {
        self.calls.built.borrow().clone()
    }

    /// Runs `check` over a state the pass built, whose variables hold values from `sources`
    pub(crate) fn checking_built<T>(
        &self,
        sources: Vec<Provenance>,
        check: impl FnOnce() -> T,
    ) -> T {
        let walk = self.calls.built.replace(sources);
        let result = check();
        self.calls.built.replace(walk);
        result
    }

    /// Where the value of variable `var` read in `cx` came from, `primed` for a read of `x'`:
    /// a read of the state the pass builds gives what its walk recorded, and one of the state a
    /// step leaves, which the search built before the pass, holds no source
    pub(crate) fn var_provenance(&self, var: usize, primed: bool, cx: &Ctx<'_>) -> Provenance {
        if self.calls.pass.get().is_none() {
            return Provenance::UNKNOWN;
        }
        // with no next state the evaluation reads only the state the pass builds: Init's
        // predicate, a check of that state, or the inside of a prime
        if primed || matches!(cx.next, St::None) {
            let built = self.calls.built.borrow();
            built.get(var).cloned().unwrap_or(Provenance::UNKNOWN)
        } else {
            Provenance::UNSOURCED
        }
    }

    /// Whether a diagnostic pass is running, where values hold their sources
    pub(crate) fn in_diagnostic(&self) -> bool {
        self.calls.pass.get().is_some()
    }

    /// Whether TLC pushes no frame and gives the values it builds no source
    pub(crate) fn untraced(&self) -> bool {
        !self.value_sources().tracks_expressions()
    }

    /// Which sources TLC can consult during this evaluation
    pub(crate) fn value_sources(&self) -> ValueSources {
        self.calls.sources.get()
    }

    fn with_sources<T>(&self, sources: ValueSources, run: impl FnOnce() -> T) -> T {
        let outer = self.calls.sources.replace(sources);
        let result = run();
        self.calls.sources.set(outer);
        result
    }

    /// Which tool makes a function or filter kept unbuilt here
    pub(crate) fn maker(&self) -> Maker {
        match (self.in_diagnostic(), self.untraced()) {
            (false, _) => Maker::Search,
            (true, true) => Maker::Plain,
            (true, false) => Maker::CallStack,
        }
    }

    /// Runs `run`, which evaluates the body of a function or filter TLC holds unbuilt, with the
    /// tool that made it
    pub(crate) fn as_made<T>(&self, maker: Maker, run: impl FnOnce() -> T) -> T {
        match maker {
            Maker::CallStack if self.in_diagnostic() => {
                self.with_sources(ValueSources::Tracked, run)
            }
            Maker::CallStack | Maker::Search | Maker::Plain => run(),
        }
    }

    /// Notes that a pass built the function `id`
    pub(crate) fn built_in_pass(&self, id: LazyFunId) {
        if self.in_diagnostic() {
            self.calls.functions.borrow_mut().insert(id);
        }
    }

    /// Whether the function `id` held its entries before the pass began, which then hold no source
    pub(crate) fn built_before_pass(&self, id: LazyFunId) -> bool {
        !self.calls.functions.borrow().contains(&id)
    }

    /// The value `v` that the pass assigns a variable, whose functions the call-stack tool made or
    /// copied, so it evaluates what is left of them (`CallStackTool.eval`)
    pub(crate) fn held_by_pass(&self, v: Value) -> R<Value> {
        match self.calls.pass.get() {
            Some(DiagnosticPass::Init) => v.with_own_functions(self.budget()),
            Some(DiagnosticPass::Step) | None => Ok(v),
        }
    }

    /// Whether the failure held left the closure `of` with nothing known of what it met next
    pub(crate) fn left_closure(&self, of: Handle) -> bool {
        (self.calls.failure.borrow().as_ref()).is_some_and(|f| f.doubt == Some(Doubt::Closure(of)))
    }

    /// Sets the failure held aside, none where the evaluation holds none
    pub(crate) fn set_aside(&self) -> HeldFailure {
        HeldFailure(self.calls.failure.take())
    }

    /// The failure held, kept to hold again after an evaluation that may replace it
    pub(crate) fn held_failure(&self) -> HeldFailure {
        HeldFailure(self.calls.failure.borrow().clone())
    }

    /// Holds `failure` again
    pub(crate) fn hold_again(&self, failure: HeldFailure) {
        self.calls.failure.replace(failure.0);
    }

    /// Runs `run` as TLC's `FastTool`, which gives no value a source, so no value's handler
    /// replaces an exception and its class is the one it was raised with. TLC checks and
    /// fingerprints initial states this way, and liveness atoms. Only the diagnostic Init pass
    /// wraps errors in values it built with a source
    pub(crate) fn fast_tool<T>(&self, run: impl FnOnce() -> T) -> T {
        match self.calls.pass.get() {
            Some(DiagnosticPass::Init) => run(),
            Some(DiagnosticPass::Step) | None => self.with_sources(ValueSources::None, run),
        }
    }

    /// Runs `run`, which evaluates the VIEW `view` on state `t` to fingerprint it
    /// (`TLCState.fingerPrint`), outside the call-stack tool. What the VIEW builds has no
    /// source, so an error is raised where it is unless the VIEW reads a value the pass may
    /// have built, whose source the failure held already names or leaves unknown
    pub(crate) fn fingerprinting<T>(
        &self,
        view: &Expr,
        t: St<'_>,
        run: impl FnOnce() -> R<T>,
    ) -> R<T> {
        let reads = self.calls.view.get_or_init(|| self.reads_sourced(view));
        let held = may_hold_sources(t);
        let sources = match reads.may_hold_source(&held) {
            true => ValueSources::Inherited,
            false => ValueSources::None,
        };
        if sources == ValueSources::Inherited && self.in_diagnostic() {
            self.calls.view_parts.get_or_init(|| {
                let mut parts = HashMap::new();
                self.parts_into(view, &mut parts);
                parts
            });
        }
        self.calls.held.replace(held);
        self.with_sources(sources, run).map_err(|fault| {
            let route = self
                .thrown()
                .filter(|_| sources == ValueSources::Inherited && fault.class().exit_depends_on_source());
            let fault = match (fault, route) {
                (Fault::Sourced(why), _) => Fault::Eval(why),
                // it left through a value of the state, whose source makes it TLC's own error
                (fault, Some(Thrown::Fingerprint)) => fault.wrapped(),
                (fault, Some(Thrown::UnknownSource | Thrown::UnknownError)) => {
                    Fault::unsupported(format!(
                        "an error in a VIEW, inside an operation on a value whose source the interpreter does not track, where TLC's exit depends on it: {fault}"
                    ))
                }
                (fault, Some(Thrown::Nested) | None) => fault,
            };
            if self.calls.pass.get() == Some(DiagnosticPass::Init)
                && sources == ValueSources::None
                && let Ok(raised) = CheckError::raised(fault.clone())
            {
                self.freeze(raised, None);
            }
            fault
        })
    }

    /// Notes that TLC failed to list a set past `-maxSetSize` that a variable of the state `t`
    /// holds, taking its fingerprint with no VIEW or SYMMETRY, and whether that is what `fault`
    /// is. `ModelChecker.DoInitFunctor` keeps the exception and the walk unwinds normally, so no
    /// call stack is frozen and only the set's own source says where it is
    pub(crate) fn unlisted_variable(&self, t: &[Value], fault: &Fault) -> bool {
        if self.calls.pass.get() != Some(DiagnosticPass::Init) {
            return false;
        }
        let mut sourced = t.iter().enumerate().filter(|(_, v)| !is_scalar(v));
        let (Some((var, Value::Lazy(l))), None) = (sourced.next(), sourced.next()) else {
            return false;
        };
        if !crate::render::unlisted(self.prog, l) {
            return false;
        }
        let built = self.calls.built.borrow().get(var).map(|from| from.source);
        let stack = match built {
            Some(ValueSource::Built(site)) => match self.prog.locations.get(&site.expr()) {
                Some(source) => DiagnosticStack::State {
                    source: source.clone(),
                },
                None => return false,
            },
            Some(ValueSource::Unsourced | ValueSource::Decoded) => {
                DiagnosticStack::Nested(Vec::new())
            }
            Some(
                ValueSource::Viewed(_)
                | ValueSource::Closure(_)
                | ValueSource::Unknown
                | ValueSource::Undecided,
            )
            | None => return false,
        };
        let Ok(fault) = CheckError::raised(fault.clone()) else {
            return false;
        };
        self.calls.failure.replace(Some(Frozen {
            diagnostic: EvaluationDiagnostic { fault, stack },
            doubt: None,
            unwound: true,
            top: None,
        }));
        true
    }

    /// `fault`, raised comparing the images of state `built` under the SYMMETRY's `perms`
    pub(crate) fn orbit_fault(&self, fault: Fault, built: &[Value], perms: &Permutations) -> Fault {
        if self.calls.pass.get() != Some(DiagnosticPass::Init) || !matches!(fault, Fault::Eval(_)) {
            return fault;
        }
        let refused = self.images_refused(built, perms);
        let sourced = |source: &ValueSource| matches!(source, ValueSource::Built(_));
        let (source, fault) = match &refused[..] {
            [source] => (*source, fault),
            // each comparison leaves through a value holding a source, though not the same one
            [_, _, ..] if refused.iter().all(sourced) => (ValueSource::Unknown, fault.sourced()),
            _ => (ValueSource::Unknown, fault),
        };
        self.raised_on(source, &[], &fault);
        fault
    }

    /// What `e` reads that an evaluation before it may have built
    fn reads_sourced(&self, e: &Expr) -> SourcedReads {
        let (mut vars, mut seen) = (HashSet::new(), HashSet::new());
        match self.reads_into(e, &mut vars, &mut seen) {
            true => SourcedReads::Anything,
            false => SourcedReads::Variables(vars.into_iter().collect()),
        }
    }

    /// Adds to `parts` what `e` and each part of it evaluated in no environment of its own read
    fn parts_into(&self, e: &Expr, parts: &mut HashMap<ExprId, SourcedReads>) {
        if parts.contains_key(&e.id()) {
            return;
        }
        parts.insert(e.id(), self.reads_sourced(e));
        let bounds = |bs: &[Bind], parts: &mut _| {
            // a later bound may read the variables of the ones before it
            if let Some(first) = bs.first() {
                self.parts_into(&first.set, parts);
            }
        };
        match &e.kind {
            ExprKind::Let(..) | ExprKind::Lambda(_) | ExprKind::Fresh(_) | ExprKind::Except(..) => {
            }
            ExprKind::Quant(_, bs, _) | ExprKind::FuncCons(bs, _) | ExprKind::SetMap(_, bs) => {
                bounds(bs, parts);
            }
            ExprKind::Choose(b, _) | ExprKind::SetFilter(b, _) => {
                bounds(std::slice::from_ref(&**b), parts);
            }
            kind => {
                kind.each_child(&mut |c| self.parts_into(c, parts));
                if let ExprKind::Call(id, args) = kind
                    && args.is_empty()
                {
                    let op = &self.prog.hir.ops[*id];
                    if op.params.is_empty() && !op.rec_fn {
                        self.parts_into(&op.body, parts);
                    }
                }
            }
        }
    }

    /// Whether `e` is a part of the VIEW now evaluated in a diagnostic pass that reads no value
    /// of the state that may hold a source, so none of what it works on does
    fn reads_no_source(&self, e: &Expr) -> bool {
        self.value_sources() == ValueSources::Inherited
            && self
                .calls
                .view_parts
                .get()
                .and_then(|parts| parts.get(&e.id()))
                .is_some_and(|reads| !reads.may_hold_source(&self.calls.held.borrow()))
    }

    /// Runs `run` again where TLC evaluates once, so it pushes no frame
    pub(crate) fn silently<T>(&self, run: impl FnOnce() -> T) -> T {
        self.with_sources(ValueSources::None, run)
    }

    /// Runs `run`, part of a VIEW, on values that hold no source, so its error is raised where
    /// it is
    fn unsourced<T>(&self, run: impl FnOnce() -> R<T>) -> R<T> {
        self.with_sources(ValueSources::None, run).map_err(|fault| {
            let fault = match fault {
                Fault::Sourced(why) => Fault::Eval(why),
                fault => fault,
            };
            if let Ok(raised) = CheckError::raised(fault.clone()) {
                self.freeze(raised, None);
            }
            fault
        })
    }

    /// The source `Tool.setSource` gives a value TLC builds at `e`, which only its call-stack tool
    /// does. What a VIEW builds has none, though a part of it may be one the state holds
    pub(crate) fn built_at(&self, e: &Expr) -> ValueSource {
        match self.value_sources() {
            ValueSources::Tracked => ValueSource::Built(BuildSite(e.id())),
            ValueSources::Inherited | ValueSources::None => ValueSource::Unsourced,
        }
    }

    /// [`Self::built_at`], where a VIEW built it of parts that may hold a source as `holds` says,
    /// in `order` where it is a set
    pub(crate) fn built_of(&self, e: &Expr, holds: bool, order: Arrangement) -> ValueSource {
        match self.value_sources() {
            ValueSources::Inherited => ValueSource::Viewed(Viewed { holds, order }),
            ValueSources::Tracked | ValueSources::None => self.built_at(e),
        }
    }

    /// Adds the variables `e` reads to `vars`, true where it may read more, such as a register
    fn reads_into(&self, e: &Expr, vars: &mut HashSet<VarId>, seen: &mut HashSet<OpId>) -> bool {
        let more = match &e.kind {
            ExprKind::Var(v) | ExprKind::Primed(v) => {
                vars.insert(*v);
                false
            }
            ExprKind::Builtin(b, _) => b.impure(),
            ExprKind::Call(id, _) | ExprKind::OpRef(id) => {
                seen.insert(*id) && self.reads_into(&self.prog.hir.ops[*id].body, vars, seen)
            }
            _ => false,
        };
        let mut any = more;
        e.each_child(&mut |c| any = any || self.reads_into(c, vars, seen));
        any
    }

    /// How TLC raises the failure the diagnostic evaluation holds, none when it holds none
    pub(crate) fn thrown(&self) -> Option<Thrown> {
        self.calls
            .failure
            .borrow()
            .as_ref()
            .map(|f| match (&f.diagnostic.stack, f.doubt) {
                (_, Some(Doubt::Receiver | Doubt::Closure(_))) => Thrown::UnknownSource,
                (_, Some(Doubt::Message | Doubt::Asked)) => Thrown::UnknownError,
                (DiagnosticStack::Fingerprint { .. } | DiagnosticStack::State { .. }, None) => {
                    Thrown::Fingerprint
                }
                (DiagnosticStack::Nested(_), None) => Thrown::Nested,
                (DiagnosticStack::Unplaced, None) => Thrown::UnknownSource,
            })
    }

    /// Runs `run` outside the diagnostic pass, which TLC's call-stack tool does not follow into
    pub(crate) fn off_stack<T>(&self, run: impl FnOnce() -> T) -> T {
        let pass = self.calls.pass.take();
        let result = run();
        self.calls.pass.set(pass);
        result
    }

    /// Whether evaluation keeps the call stack an error prints
    pub(crate) fn traces_calls(&self) -> bool {
        self.calls.pass.get().is_some()
    }

    pub(crate) fn frame<T>(&self, e: &Expr, run: impl FnOnce() -> R<T>) -> R<T> {
        if self.calls.pass.get().is_none() {
            return run();
        }
        if self.untraced() {
            if self.value_sources() != ValueSources::Inherited {
                return run();
            }
            if self.reads_no_source(e) {
                return self.unsourced(run);
            }
            let result = run();
            match &result {
                Err(f) if !raises_through_values(&e.kind) => {
                    if let Ok(fault) = CheckError::raised(f.clone()) {
                        (self.calls.failure.borrow_mut())
                            .get_or_insert_with(|| self.capture(fault, None, None));
                    }
                }
                Err(_) => {}
                Ok(_) => {
                    self.calls.failure.take();
                }
            }
            return result;
        }
        if let Some(g) = self.calls.gone_on.borrow_mut().as_mut()
            && g.pushed.last().or(g.top.as_ref()) != Some(&e.id())
        {
            g.pushed.push(e.id());
        }
        let mut frames = self.calls.frames.borrow_mut();
        let push = frames.last() != Some(&e.id());
        if push {
            frames.push(e.id());
        }
        drop(frames);
        let result = run();
        match &result {
            Err(f) => {
                if let Ok(fault) = CheckError::raised(f.clone()) {
                    let mut held = self.calls.failure.borrow_mut();
                    let held = held.get_or_insert_with(|| {
                        // a module's Java raises its own errors with no value's handler between
                        let through = matches!(f, Fault::Eval(_) | Fault::Sourced(_))
                            && raises_through_values(&e.kind);
                        self.capture(fault, None, through.then_some(Doubt::Receiver))
                    });
                    // a value that knows its own source caught the error on the way here
                    if matches!(f, Fault::Sourced(_)) {
                        held.leaves(Receiver::Sourced(None), false);
                    }
                    held.unwound = true;
                }
            }
            // a speculative evaluation may catch a fault and return a value
            Ok(_) => {
                self.calls.failure.take();
            }
        }
        if push {
            self.calls.frames.borrow_mut().pop();
        }
        result
    }

    pub(crate) fn diagnostic_at(&self, fault: &CheckError) -> EvaluationDiagnostic {
        self.frozen_failure(fault).diagnostic
    }

    /// [`Self::diagnostic_at`] where TLC's pass goes past the failure, its stack frozen,
    /// keeping every expression the pass pushes from here for [`Self::keep_frozen_pushes`]
    pub(crate) fn diagnostic_going_on(&self, fault: &CheckError) -> EvaluationDiagnostic {
        let held = self.frozen_failure(fault);
        // an exception raised outside every expression froze no stack
        if held.top.is_some() {
            self.calls.gone_on.replace(Some(GoneOn {
                top: held.top,
                pushed: Vec::new(),
            }));
        }
        held.diagnostic
    }

    /// Adds to `diagnostic` the expressions its frozen stack kept as the pass went on
    pub(crate) fn keep_frozen_pushes(&self, diagnostic: &mut EvaluationDiagnostic) {
        if let Some(g) = self.calls.gone_on.take() {
            diagnostic.stack.keep(
                g.pushed
                    .iter()
                    .filter_map(|id| self.prog.locations.get(id).cloned())
                    .collect(),
            );
        }
    }

    fn frozen_failure(&self, fault: &CheckError) -> Frozen {
        self.calls
            .failure
            .take()
            .unwrap_or_else(|| self.capture(fault.clone(), None, Some(Doubt::Receiver)))
    }

    /// Holds `fault` as raised here, by an operation on a value built at `source`, or outside
    /// any value's source when `source` is none
    pub(crate) fn freeze(&self, fault: CheckError, source: Option<ExprId>) {
        self.freeze_formatting(fault, source, &[]);
    }

    /// Printing an operand can itself raise through a value's source
    pub(crate) fn freeze_formatting(
        &self,
        fault: CheckError,
        source: Option<ExprId>,
        formatted: &[Shown<'_>],
    ) {
        if self.calls.pass.get().is_some() {
            let (source, doubt) = self.message(source, source.is_some(), formatted);
            self.calls
                .failure
                .replace(Some(self.capture(fault, source, doubt)));
        }
    }

    /// Where the error TLC raises leaves from, and the doubt over that, when its message prints
    /// `formatted`. A value TLC fails to print raises its own error in place of the message's,
    /// which left `source`. An operation on a value the pass built (`sourced`) wraps either
    fn message(
        &self,
        source: Option<ExprId>,
        sourced: bool,
        formatted: &[Shown<'_>],
    ) -> (Option<ExprId>, Option<Doubt>) {
        let failed = formatted
            .iter()
            .map(|shown| self.printing(shown))
            .find(|printing| *printing != Printing::Prints);
        match failed.unwrap_or(Printing::Prints) {
            Printing::Prints => (source, None),
            Printing::Raises(site) => (site.map(BuildSite::expr).or(source), None),
            Printing::Unknown => (source, (!sourced).then_some(Doubt::Message)),
        }
    }

    /// The error `reason` TLC raises in place of an exception it caught where it is, outside
    /// any value's source. Its call stack stays frozen where the caught one unwound, if it did
    pub(crate) fn replaces_caught(&self, formatted: &[Shown<'_>], reason: String) -> Fault {
        if self.calls.pass.get().is_some() {
            let fault = CheckError::Raised(TlcError::Eval(reason.clone()));
            let (source, doubt) = self.message(None, false, formatted);
            let mut failure = self.calls.failure.borrow_mut();
            match failure.as_mut() {
                Some(held) if held.unwound && source.is_none() => {
                    held.diagnostic.fault = fault;
                    held.doubt = doubt;
                }
                _ => *failure = Some(self.capture(fault, source, doubt)),
            }
        }
        Fault::eval(reason)
    }

    /// The evaluator's own error `reason`, which TLC's `Tool` raises where it is, outside any
    /// value's source
    pub(crate) fn evaluator_fault(&self, reason: String) -> Fault {
        self.evaluator_fault_formatting(&[], reason)
    }

    pub(crate) fn evaluator_fault_formatting(
        &self,
        formatted: &[Shown<'_>],
        reason: String,
    ) -> Fault {
        self.freeze_formatting(
            CheckError::Raised(TlcError::Eval(reason.clone())),
            None,
            formatted,
        );
        Fault::eval(reason)
    }

    /// Holds `fault`, which TLC's `Tool` raises itself where it is, outside any value's source
    pub(crate) fn raised_here(&self, fault: &Fault) {
        if let Ok(fault) = CheckError::raised(fault.clone()) {
            self.freeze(fault, None);
        }
    }

    /// The source of `v` as far as the value alone tells: a scalar never holds one, and neither
    /// does a filter or a function TLC keeps lazy, which `CallStackTool` copies without its
    /// source
    pub(crate) fn source_of(&self, v: &Value) -> ValueSource {
        match v {
            v if is_scalar(v) => ValueSource::Unsourced,
            Value::LazyFun(id) => ValueSource::Closure(Handle::Function(*id)),
            Value::Lazy(l) => match &**l {
                Lazy::Filter(id) => ValueSource::Closure(Handle::Filter(*id)),
                Lazy::FailedFilter(_, _, failure) => {
                    failure.filter().map_or(ValueSource::Unsourced, |id| {
                        ValueSource::Closure(Handle::Filter(id))
                    })
                }
                Lazy::Unreduced(_, _, Origin::Filter(..)) => ValueSource::Unsourced,
                // a held set raises through the one it lists, which has its own
                Lazy::Held(..) => ValueSource::Unknown,
                _ => match l.source() {
                    SetSource::None => ValueSource::Unsourced,
                    SetSource::Expression => ValueSource::Unknown,
                },
            },
            _ => ValueSource::Unknown,
        }
    }

    /// Notes that the operator `e`, whose result TLC gives a source, returned `v` without making
    /// it, as a `\cup` with an empty set and a `DOMAIN` do. Everything that holds the object meets
    /// that source from here on. A filter or a function kept lazy is copied as it is returned
    pub(crate) fn adopt(&self, e: &Expr, v: &Value) {
        if !self.in_diagnostic()
            || self.lazy.unobserved.get()
            || matches!(self.source_of(v), ValueSource::Closure(_))
        {
            return;
        }
        if let ValueSource::Built(site) = self.built_at(e) {
            let mut adopted = self.calls.adopted.borrow_mut();
            let objects = adopted.entry(v.clone()).or_default();
            objects.retain(|(held, _)| !one_object(held, v));
            objects.push((v.clone(), site));
        }
    }

    /// The source an operator gave `v` as it returned it ([`Self::adopt`]), unknown for a value
    /// only equal to one it returned, which may be the same object
    pub(crate) fn adopted(&self, v: &Value) -> Option<ValueSource> {
        let adopted = self.calls.adopted.borrow();
        if adopted.is_empty() {
            return None;
        }
        let objects = adopted.get(v)?;
        let same = (objects.iter()).find(|(held, _)| one_object(held, v));
        Some(same.map_or(ValueSource::Unknown, |(_, site)| ValueSource::Built(*site)))
    }

    /// Notes that `fault` leaves an operation on a receiver from `source`, which TLC's handler
    /// there (`if (hasSource())`) raises as a `FingerprintException` where it holds one. It
    /// owns that rule for every operation the interpreter runs on a value, whether the error
    /// arose in the operation, whose message prints `formatted`, or in an expression inside it
    pub(crate) fn raised_on(&self, source: ValueSource, formatted: &[Shown<'_>], fault: &Fault) {
        if self.calls.pass.get().is_none() {
            return;
        }
        let Ok(raised) = CheckError::raised(fault.clone()) else {
            return;
        };
        let held = self.calls.failure.borrow().is_some();
        let receiver = match (source, fault) {
            (ValueSource::Built(site), _) => {
                Receiver::Sourced(self.prog.locations.get(&site.expr()))
            }
            // what raised it is placed already, or is the value or one of its parts
            (ValueSource::Viewed(v), _) if v.holds && !held => Receiver::Unknown,
            (ValueSource::Viewed(_), _) => Receiver::Unsourced,
            (
                ValueSource::Unsourced
                | ValueSource::Decoded
                | ValueSource::Closure(_)
                | ValueSource::Unknown
                | ValueSource::Undecided,
                Fault::Sourced(_),
            ) if self.value_sources() == ValueSources::Tracked => {
                // the value itself knew it holds a source
                Receiver::Sourced(None)
            }
            (_, _) if self.value_sources() == ValueSources::None => Receiver::Unsourced,
            (ValueSource::Unsourced | ValueSource::Decoded, _) => Receiver::Unsourced,
            (ValueSource::Closure(id), _) => Receiver::Closure(id),
            (ValueSource::Unknown, _) => Receiver::Unknown,
            (ValueSource::Undecided, _) => Receiver::Undecided,
        };
        if !held {
            let built = match source {
                ValueSource::Built(site) => Some(site.expr()),
                ValueSource::Viewed(_)
                | ValueSource::Unsourced
                | ValueSource::Decoded
                | ValueSource::Closure(_)
                | ValueSource::Unknown
                | ValueSource::Undecided => None,
            };
            // printing may evaluate, so it runs before the failure is held
            let (built, doubt) =
                self.message(built, matches!(receiver, Receiver::Sourced(_)), formatted);
            self.calls
                .failure
                .replace(Some(self.capture(raised, built, doubt)));
        }
        let mut failure = self.calls.failure.borrow_mut();
        let held = failure.as_mut().expect("the failure just held");
        held.leaves(receiver, self.untraced());
        if let (ValueSource::Built(site), false) = (source, held.unwound) {
            held.top = Some(site.expr());
        }
    }

    /// The source the error now held leaves through where the value at `receiver` asked the one
    /// at `operand`. A lazy closure lists itself with no handler between, so an error it raised
    /// listing its own members meets none, whatever the operand holds
    pub(crate) fn between(&self, receiver: ValueSource, operand: ValueSource) -> ValueSource {
        let own = match (receiver, self.calls.failure.borrow().as_ref()) {
            (ValueSource::Closure(id), Some(held)) => held.doubt == Some(Doubt::Closure(id)),
            _ => false,
        };
        match own {
            true => receiver,
            false => receiver.with_operand(operand),
        }
    }

    /// Runs `call`, which a value's own code makes back into the evaluator (`LazyEval`). An
    /// error leaves it through the operations between here and the expression that applied the
    /// first of them, on values that may hold a source, so its route is unknown until the
    /// expression settles it with [`Self::raised_on`]
    pub(crate) fn inside_value<T>(&self, call: impl FnOnce() -> R<T>) -> R<T> {
        call().inspect_err(|f| self.leaves_value(f))
    }

    /// Notes that `fault` goes back into a value's own code, as [`Self::inside_value`] does
    pub(crate) fn leaves_value(&self, fault: &Fault) {
        self.raised_on(ValueSource::Unknown, &[], fault);
    }

    /// Notes that `fault` leaves the lazy filter `id` over `base` for a value's code, as
    /// [`Self::leaves_value`] does, or for an expression that lists the filter itself
    pub(crate) fn leaves_filter(&self, id: LazyFilterId, base: &Value, fault: &Fault) {
        let inner = match self.source_of(base) {
            // the filter lists a base that is one too with nothing between
            nested @ ValueSource::Closure(_) => nested,
            _ => ValueSource::Unsourced,
        };
        self.leaves_closure(Handle::Filter(id), inner, fault);
    }

    /// Notes that `fault` leaves the lazy function `id`, whose listing already settled what its
    /// domains raised, as [`Self::leaves_filter`] does
    pub(crate) fn leaves_function(&self, id: LazyFunId, fault: &Fault) {
        self.leaves_closure(Handle::Function(id), ValueSource::Unsourced, fault);
    }

    fn leaves_closure(&self, closure: Handle, inner: ValueSource, fault: &Fault) {
        if self.calls.pass.get().is_none() {
            return;
        }
        self.raised_on(inner, &[], fault);
        if let Some(held) = self.calls.failure.borrow_mut().as_mut()
            && matches!(held.diagnostic.stack, DiagnosticStack::Nested(_))
            && held.doubt.is_none()
        {
            held.doubt = Some(Doubt::Closure(closure));
        }
    }

    /// Notes that `fault` leaves the enumerator an expression steps through (`nextElement()`),
    /// which calls a filter it reaches with no value's handler between
    pub(crate) fn leaves_enumerator(&self, fault: &Fault) {
        let reached = match self.calls.failure.borrow().as_ref().map(|held| held.doubt) {
            Some(Some(Doubt::Closure(closure))) => ValueSource::Closure(closure),
            _ => ValueSource::Unsourced,
        };
        self.raised_on(reached, &[], fault);
    }

    /// `fault`, raised inside a module's Java method, as it leaves the method.
    /// `MethodValue.eval` lets an `EvalException` through and raises its own error in place of
    /// any other, which carries neither an undefined identifier's code nor the source of a
    /// `FingerprintException`, though the frozen stack keeps what it holds. Either way no
    /// `FingerprintException` comes out, whatever value the error passed on the way
    pub(crate) fn leaves_method(&self, fault: Fault) -> Fault {
        let fault = match fault {
            Fault::Eval(why) | Fault::Undefined(why) | Fault::Sourced(why) => Fault::Method(why),
            other => other,
        };
        self.raised_in_method(&fault);
        fault
    }

    /// The result of a module's Java method on evaluated arguments, noting an error it raises.
    /// The source of a value it was given no longer wraps that error
    pub(crate) fn in_method<T>(&self, result: R<T>) -> R<T> {
        result.map_err(|fault| {
            let fault = match fault {
                Fault::Sourced(why) => Fault::Method(why),
                other => other,
            };
            self.raised_in_method(&fault);
            fault
        })
    }

    /// Holds `fault`, which a module's Java method raises outside any value's source, whatever it
    /// met in the values it was given ([`Self::leaves_method`])
    fn raised_in_method(&self, fault: &Fault) {
        if !self.in_diagnostic() {
            return;
        }
        let Ok(raised) = CheckError::raised(fault.clone()) else {
            return;
        };
        if self.calls.failure.borrow().is_none() {
            return self.freeze(raised, None);
        }
        let mut failure = self.calls.failure.borrow_mut();
        let held = failure.as_mut().expect("the failure just seen");
        held.diagnostic.fault = raised;
        held.doubt = None;
        if let DiagnosticStack::Fingerprint { frames, source, .. } = &mut held.diagnostic.stack {
            let mut frames = std::mem::take(frames);
            frames.extend(source.take());
            held.diagnostic.stack = DiagnosticStack::Nested(frames);
        }
    }

    /// Drops a failure the evaluation caught and goes on from, in the expression it is in
    pub(crate) fn caught_failure(&self) {
        self.calls.failure.take();
    }

    fn capture(&self, fault: CheckError, source: Option<ExprId>, doubt: Option<Doubt>) -> Frozen {
        let ids = self.calls.frames.borrow();
        let top = source.or_else(|| ids.last().copied());
        let mut frames: Vec<SpecLoc> = ids
            .iter()
            .filter_map(|id| self.prog.locations.get(id).cloned())
            .collect();
        // a failure inside `x'` is TLC's reading `x` inside the prime, a frame of its own
        if let Some(read) = ids.last().and_then(|id| self.prog.locations.primed(id)) {
            frames.push(read.clone());
        }
        drop(ids);
        let stack = match source.and_then(|id| self.prog.locations.get(&id)) {
            Some(source) if self.untraced() => DiagnosticStack::State {
                source: source.clone(),
            },
            Some(source) => DiagnosticStack::Fingerprint {
                frames,
                source: Some(source.clone()),
                pushed: Vec::new(),
            },
            // the interpreter raised it inside a value it knows the expression built, which
            // TLC's call-stack tool gives a source, but not where it was built
            None if !self.untraced()
                && matches!(fault, CheckError::Raised(TlcError::Sourced(_))) =>
            {
                DiagnosticStack::Fingerprint {
                    frames,
                    source: None,
                    pushed: Vec::new(),
                }
            }
            None => DiagnosticStack::Nested(frames),
        };
        Frozen {
            diagnostic: EvaluationDiagnostic { fault, stack },
            doubt,
            unwound: false,
            top,
        }
    }

    pub(crate) fn failed_choose(&self, expr: &Expr) -> Fault {
        let mut reason = "Attempted to compute the value of an expression of form\nCHOOSE x \\in S: P, but no element of S satisfied P.".to_owned();
        if let Some(at) = self.prog.locations.get(&expr.id()) {
            reason.push('\n');
            reason.push_str(&at.location());
        }
        self.freeze(CheckError::NoChoice(reason.clone()), None);
        Fault::eval(reason)
    }
}

/// Whether a failure an expression of `kind` raises itself, past the frames of its operands,
/// can come from an operation on one of their values, which TLC raises through the value's
/// source when its replay built it. The rest are `Tool`'s own checks, such as a condition
/// that is not a Boolean or a CASE with no arm true, which TLC raises where they are. A site
/// that knows the receiver places its failure first ([`Machine::raised_on`])
fn raises_through_values(kind: &ExprKind) -> bool {
    match kind {
        ExprKind::Lit(_)
        | ExprKind::Const(_)
        | ExprKind::EvalError(_)
        | ExprKind::Unsupported(_)
        | ExprKind::Label(_)
        | ExprKind::Var(_)
        | ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Fresh(_)
        | ExprKind::Lambda(_)
        | ExprKind::OpRef(_)
        | ExprKind::And(_)
        | ExprKind::Or(_)
        | ExprKind::Not(_)
        | ExprKind::Implies(_, _)
        | ExprKind::Equiv(_, _)
        | ExprKind::If(_, _, _)
        | ExprKind::Case(_, _)
        | ExprKind::Let(_, _)
        | ExprKind::Record(_)
        | ExprKind::Tuple(_)
        | ExprKind::Temporal(_, _) => false,
        ExprKind::Local(_)
        | ExprKind::Call(_, _)
        | ExprKind::CallLocal(_, _)
        | ExprKind::Builtin(_, _)
        | ExprKind::Eq(_, _)
        | ExprKind::Neq(_, _)
        | ExprKind::In(_, _)
        | ExprKind::NotIn(_, _)
        | ExprKind::Quant(_, _, _)
        | ExprKind::Choose(_, _)
        | ExprKind::SetEnum(_)
        | ExprKind::SetFilter(_, _)
        | ExprKind::SetMap(_, _)
        | ExprKind::FuncCons(_, _)
        | ExprKind::FuncSet(_, _)
        | ExprKind::RecordSet(_)
        | ExprKind::Except(_, _)
        | ExprKind::App(_, _)
        | ExprKind::Field(_, _)
        | ExprKind::Product(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(_, _)
        | ExprKind::AngleAct(_, _)
        | ExprKind::Compose(_, _)
        | ExprKind::Enabled(_) => true,
    }
}
