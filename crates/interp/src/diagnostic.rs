//! Expression frames belong to one diagnostic evaluation on one machine

use std::cell::{Cell, OnceCell, RefCell};
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind, OpId, VarId};
use warpspec_tlc_value::val::ValueSources;
use warpspec_tlc_value::{LINEAR_SEARCH_THRESHOLD, RecordForm};

use crate::{
    CheckError,
    check::{Permutations, failing_images},
    error::{Fault, R, TlcError},
    eval::{Ctx, Handle, Machine, Made, St},
    load::SpecLoc,
    value::{self, Budget, Dom, Lazy, LazyFilterId, LazyFunId, Origin, Value, tlc_prints},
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
}

impl ValueSource {
    /// The source an error leaves through where this receiver's operation asks an operand from
    /// `operand` to compare itself: a receiver built in the pass wraps whatever the operand
    /// raises, and one with no source wraps nothing
    pub(crate) fn with_operand(self, operand: Self) -> Self {
        match (self, operand) {
            (Self::Built(_), _)
            | (
                Self::Unsourced | Self::Decoded | Self::Closure(_),
                Self::Unsourced | Self::Decoded,
            )
            | (Self::Closure(_), Self::Closure(_)) => self,
            (Self::Unsourced | Self::Decoded, Self::Closure(_)) => operand,
            (
                Self::Unsourced | Self::Decoded | Self::Closure(_),
                Self::Built(_) | Self::Unknown,
            )
            | (Self::Unknown, _)
            | (Self::Parts, _)
            | (Self::Unsourced | Self::Decoded | Self::Closure(_), Self::Parts) => Self::Unknown,
        }
    }

    /// The source of an error the value raises itself, whatever its parts hold
    pub(crate) fn itself(self) -> Self {
        match self {
            Self::Parts => Self::Unsourced,
            Self::Built(_) | Self::Unsourced | Self::Decoded | Self::Closure(_) | Self::Unknown => {
                self
            }
        }
    }

    /// The source for an operation on `v` that asks its parts, which scalars and functions of
    /// them leave none to hold
    pub(crate) fn of(self, v: &Value) -> Self {
        match self {
            Self::Parts if parts_hold_no_source(v) => Self::Unsourced,
            Self::Parts
            | Self::Built(_)
            | Self::Unsourced
            | Self::Decoded
            | Self::Closure(_)
            | Self::Unknown => self,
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
            DiagnosticStack::State { .. } => {}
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
    /// `FingerprintException` only when its replay built that value, or one whose message
    /// prints a value TLC fails to print, which raises that error in its place
    UnknownSource,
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
}

/// What the handler of a value operation (`if (hasSource())`) sees of its receiver
enum Receiver<'a> {
    /// It holds a source, none where the interpreter does not know which
    Sourced(Option<&'a SpecLoc>),
    Unsourced,
    /// A closure kept lazy, which holds no source and adds nothing to what its own code raises
    Closure(Handle),
    Unknown,
}

/// The exception TLC has in flight, as far as the evaluation unwinding from it can tell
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
                    && self.doubt != Some(Doubt::Message)
                {
                    self.doubt = Some(Doubt::Receiver);
                }
            }
            Receiver::Sourced(at) => {
                // whatever caught it before, this receiver's handler makes the outer exception
                if matches!(self.doubt, Some(Doubt::Receiver | Doubt::Closure(_))) {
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
    /// The retry of a liveness step that raised (`Worker.doNextCheckLiveness`), on states the
    /// search built before it, with no source
    Liveness,
}

/// Where a value an operation applies to came from, as TLC's call-stack tool records it,
/// which decides how a diagnostic pass raises the operation's error
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ValueSource {
    /// The pass built it at this expression (`Tool.evalAppl` sets its source): the
    /// operation's error is a `FingerprintException` naming the expression
    Built(BuildSite),
    /// TLC holds it with no source, nor any of its parts, as a constant computed at startup or
    /// a value of the state a step leaves: the operation's error is raised where the operation is
    Unsourced,
    /// It holds no source itself, as a function `Tool.evalAppl` builds (`toFcnRcd` makes a new
    /// value) or a member a set of functions, records or tuples makes as it lists it, but a
    /// part of it may: an error it raises itself is raised where the operation is, and one a
    /// part raises may leave through that part's source
    Parts,
    /// The Java decoder builds the entire graph, including its keys, outside Tool.setSource.
    Decoded,
    /// A filter or function TLC keeps lazy, which `CallStackTool` copies without its source
    Closure(Handle),
    /// The interpreter cannot tell which ([`Thrown::UnknownSource`])
    Unknown,
}

/// What a diagnostic pass knows of a value it holds
#[derive(Clone, Debug)]
pub(crate) struct Held {
    pub(crate) source: ValueSource,
    pub(crate) made: Made,
}

impl Held {
    const UNKNOWN: Self = Self::from(ValueSource::Unknown);

    /// A value from `source` of whose making nothing more is known
    pub(crate) const fn from(source: ValueSource) -> Self {
        Self {
            source,
            made: Made::Unknown,
        }
    }
}

impl DiagnosticPass {
    /// Where a variable of the state it builds came from before the pass assigns one
    const fn unassigned(self) -> ValueSource {
        match self {
            Self::Init | Self::Step => ValueSource::Unknown,
            Self::Liveness => ValueSource::Unsourced,
        }
    }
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
    /// Each variable's value in the state the pass builds: Init's state, or the successor of the
    /// step it replays
    built: RefCell<Vec<Held>>,
    /// The frozen stack of a pass going past its failure
    gone_on: RefCell<Option<GoneOn>>,
    /// Values that `\cup` with an empty set or `DOMAIN` returned as its result in this pass,
    /// which gave each a source
    adopted: RefCell<HashSet<Value>>,
    /// Whether each `EXCEPT` or `\o` this pass evaluated made a new value every time, which gets no
    /// source, or may have given back an operand
    anew: RefCell<HashMap<ExprId, bool>>,
}

/// Whether `v` is a value TLC's call-stack tool never gives a source
pub(crate) fn is_scalar(v: &Value) -> bool {
    matches!(
        v,
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
    )
}

/// Whether TLC holds `v` as a function it built (`FcnRcdValue`), the one value with parts that
/// its evaluator gives no source as it builds it ([`Machine::adopt`] owns the exception)
pub(crate) fn is_built_function(v: &Value) -> bool {
    match v {
        Value::Fun(..) => true,
        Value::Seq(_, dom) => *dom != Dom::Tuple,
        Value::Rec(_, form) => *form == RecordForm::Function,
        Value::Bool(_)
        | Value::Int(_)
        | Value::Str(_)
        | Value::Model(_)
        | Value::Set(_)
        | Value::Lazy(_)
        | Value::LazyFun(_)
        | Value::Misread(_) => false,
    }
}

/// Whether neither `v` nor any part of it can hold a source: TLC's evaluator gives one to the
/// tuples, records and sets it builds, and none to a function
fn holds_no_source(v: &Value) -> bool {
    match v {
        Value::Misread(m) => m.both().into_iter().all(holds_no_source),
        v => is_scalar(v) || is_built_function(v) && parts_hold_no_source(v),
    }
}

/// Whether no part of `v` can hold a source, whatever `v` itself does
fn parts_hold_no_source(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().all(holds_no_source),
        Value::Rec(fs, _) => fs.iter().all(|(_, x)| holds_no_source(x)),
        Value::Fun(kv, _) => kv
            .iter()
            .all(|(k, x)| holds_no_source(k) && holds_no_source(x)),
        Value::Lazy(_) | Value::LazyFun(_) => false,
        Value::Misread(m) => m.both().into_iter().all(parts_hold_no_source),
    }
}

/// Whether no part of any member of `set` can hold a source, where the set makes each member as
/// it lists it
pub(crate) fn members_hold_no_source(set: &Value) -> bool {
    let scalars = |s: &Value| match s {
        Value::Set(xs) => xs.iter().all(holds_no_source),
        Value::Lazy(l) => matches!(
            **l,
            Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings
        ),
        _ => false,
    };
    // as written, whether or not it is normalized
    if let Some(xs) = warpspec_tlc_value::set_enum_items(set) {
        return xs.iter().all(parts_hold_no_source);
    }
    match set {
        Value::Lazy(l) => match &**l {
            Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => true,
            Lazy::Subset(base) => scalars(base),
            Lazy::FunSet(domain, range) => scalars(domain) && scalars(range),
            Lazy::RecSet(fields) => fields.iter().all(|(_, s)| scalars(s)),
            Lazy::Product(sets) => sets.iter().all(scalars),
            _ => false,
        },
        _ => false,
    }
}

/// Whether neither `v` nor a part of it has a source, as each value was marked when it was made.
/// [`holds_no_source`] tells from the form alone, which holds whatever later adopts the value
fn tracked_without_source(v: &Value) -> bool {
    v.sourced() == Some(false)
        && match v {
            Value::Set(xs) | Value::Seq(xs, _) => xs.iter().all(tracked_without_source),
            Value::Rec(fs, _) => fs.iter().all(|(_, x)| tracked_without_source(x)),
            Value::Fun(kv, _) => kv
                .iter()
                .all(|(k, x)| tracked_without_source(k) && tracked_without_source(x)),
            Value::Misread(m) => m.both().into_iter().all(tracked_without_source),
            Value::Lazy(_) | Value::LazyFun(_) => false,
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        }
}

/// Whether the error comparing `a` with `b` leaves through a value holding a source, `None`
/// where that is unknown. TLC's `compareTo` raises through each receiver around the parts
/// that do not compare, all of them parts of `a`
pub(crate) fn compared_through_source(a: &Value, b: &Value, budget: Budget<'_>) -> Option<bool> {
    if a.sourced()? {
        return Some(true);
    }
    if tracked_without_source(a) {
        return Some(false);
    }
    let parts: Vec<(&Value, &Value)> = match (a, b) {
        (Value::Fun(xs, _), Value::Fun(ys, _)) if xs.len() == ys.len() => {
            let pairs = || xs.iter().zip(ys.iter());
            let keys = pairs().map(|(x, y)| (&x.0, &y.0));
            keys.chain(pairs().map(|(x, y)| (&x.1, &y.1))).collect()
        }
        (Value::Seq(xs, _), Value::Seq(ys, _)) if xs.len() == ys.len() => {
            xs.iter().zip(ys.iter()).collect()
        }
        (Value::Rec(xs, _), Value::Rec(ys, _))
            if xs.iter().map(|x| &x.0).eq(ys.iter().map(|y| &y.0)) =>
        {
            let pairs = xs.iter().zip(ys.iter());
            pairs.map(|(x, y)| (&x.1, &y.1)).collect()
        }
        _ => return None,
    };
    // the first two that differ decide the order, or fail
    for (x, y) in parts {
        match value::cmp(x, y, budget) {
            Ok(Ordering::Equal) => {}
            Ok(Ordering::Less | Ordering::Greater) => return None,
            Err(_) => return compared_through_source(x, y, budget),
        }
    }
    None
}

/// Whether TLC can print the value without normalizing a set or materializing a lazy value
fn formats_without_source(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        Value::Misread(m) => formats_without_source(m.look()),
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().all(formats_without_source),
        Value::Rec(fs, _) => fs.stored().iter().all(|(_, x)| formats_without_source(x)),
        Value::Fun(kv, _) => kv
            .iter()
            .all(|(k, x)| formats_without_source(k) && formats_without_source(x)),
        Value::Lazy(l) => match &**l {
            Lazy::Any | Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => true,
            Lazy::Seq(s) => formats_without_source(s),
            // a set enumeration of at most one member does zero comparisons in `normalize()`
            Lazy::Unreduced(xs, _, Origin::Enum) if xs.len() <= 1 => {
                xs.iter().all(formats_without_source)
            }
            _ => false,
        },
        Value::LazyFun(_) => false,
    }
}

/// The sources of `permuted`, the state SYMMETRY puts in place of the `built` one a pass holds:
/// `permute` makes a new value, with no source, of each it changes. One that is equal may still
/// be new, as a set of permuted members is
pub(crate) fn permuted_sources(built: &[Value], permuted: &[Value]) -> Vec<Held> {
    built
        .iter()
        .zip(permuted)
        .map(|(old, new)| match old == new {
            true => Held::UNKNOWN,
            false => Held::from(ValueSource::Unsourced),
        })
        .collect()
}

impl Machine<'_> {
    pub(crate) fn start_diagnostic(&self, pass: DiagnosticPass) {
        self.calls.pass.set(Some(pass));
        self.calls.failure.take();
        self.forget_values();
    }

    pub(crate) fn finish_diagnostic(&self) -> Option<EvaluationDiagnostic> {
        self.calls.pass.set(None);
        self.forget_values();
        self.calls.failure.take().map(|f| f.diagnostic)
    }

    /// Drops what a pass knew of the values it held
    fn forget_values(&self) {
        self.calls.gone_on.take();
        self.calls.built.borrow_mut().clear();
        self.calls.adopted.borrow_mut().clear();
        self.calls.anew.borrow_mut().clear();
    }

    /// Records that the walk building the pass's state assigned variable `var` the value `held`,
    /// giving the one it held before, which the walk restores as it backtracks
    pub(crate) fn hold_source(&self, var: usize, held: Held) -> Held {
        let Some(pass) = self.calls.pass.get() else {
            return Held::UNKNOWN;
        };
        let mut built = self.calls.built.borrow_mut();
        if built.len() <= var {
            built.resize(var + 1, Held::from(pass.unassigned()));
        }
        std::mem::replace(&mut built[var], held)
    }

    /// Each variable's value in the state the walk has built so far, which its checks read once the walk has moved on ([`Self::checking_built`])
    pub(crate) fn built_sources(&self) -> Vec<Held> {
        self.calls.built.borrow().clone()
    }

    /// Runs `check` over a state the pass built, whose variables hold values from `sources`
    pub(crate) fn checking_built<T>(&self, sources: Vec<Held>, check: impl FnOnce() -> T) -> T {
        let walk = self.calls.built.replace(sources);
        let result = check();
        self.calls.built.replace(walk);
        result
    }

    /// The source of the value of variable `var` read in `cx`, `primed` for a read of `x'`:
    /// a read of the state the pass builds has the source its walk recorded, and one of the
    /// state a step leaves, which the search built before the pass, has none
    pub(crate) fn var_source(&self, var: usize, primed: bool, cx: &Ctx<'_>) -> ValueSource {
        let Some(pass) = self.calls.pass.get() else {
            return ValueSource::Unknown;
        };
        // with no next state the evaluation reads only the state the pass builds: Init's
        // predicate, a check of that state, or the inside of a prime
        if primed || matches!(cx.next, St::None) {
            let built = self.calls.built.borrow();
            built.get(var).map_or(pass.unassigned(), |held| held.source)
        } else {
            ValueSource::Unsourced
        }
    }

    /// What is known of the value of variable `var`, read as in [`Self::var_source`]
    pub(crate) fn var_made(&self, var: usize, primed: bool, cx: &Ctx<'_>) -> Made {
        if !primed && !matches!(cx.next, St::None) {
            return Made::Unknown;
        }
        let built = self.calls.built.borrow();
        built.get(var).map_or(Made::Unknown, |v| v.made.clone())
    }

    /// Notes whether an evaluation of `e`, an `EXCEPT` or a `\o`, made a new value
    pub(crate) fn note_made(&self, e: ExprId, anew: bool) {
        if self.in_diagnostic() {
            let mut noted = self.calls.anew.borrow_mut();
            noted
                .entry(e)
                .and_modify(|all| *all &= anew)
                .or_insert(anew);
        }
    }

    /// Whether every evaluation of `e` in this pass made a new value ([`Self::note_made`])
    pub(crate) fn always_made_anew(&self, e: ExprId) -> bool {
        self.calls.anew.borrow().get(&e).copied().unwrap_or(false)
    }

    /// Whether a diagnostic pass is running, where values hold their sources
    pub(crate) fn in_diagnostic(&self) -> bool {
        self.calls.pass.get().is_some()
    }

    /// `v`, which a tuple, record or set literal made now, with the source the pass gives it: a
    /// definition computed as at startup gets none wherever the run is
    pub(crate) fn literal(&self, v: Value) -> Value {
        match self.gives_sources() {
            true => v.with_source(true),
            false => v,
        }
    }

    /// `v`, which a set operator returned now, with the source the pass gives it
    pub(crate) fn operator_result(&self, v: Value) -> R<Value> {
        match self.gives_sources() {
            true => v.at_source().with_operator_source(self.budget()),
            false => Ok(v.at_source()),
        }
    }

    /// Whether the call-stack tool evaluates now, outside what it computed at startup
    fn gives_sources(&self) -> bool {
        self.in_diagnostic() && !self.untraced() && !self.in_fold()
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

    /// Runs `run` as TLC's `FastTool`, which gives no value a source, so no value's handler
    /// replaces an exception and its class is the one it was raised with. TLC checks and
    /// fingerprints initial states this way, and liveness atoms. Only the diagnostic Init pass
    /// wraps errors in values it built with a source
    pub(crate) fn fast_tool<T>(&self, run: impl FnOnce() -> T) -> T {
        match self.calls.pass.get() {
            Some(DiagnosticPass::Init | DiagnosticPass::Liveness) => run(),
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
                (fault, Some(Thrown::UnknownSource)) => {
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
        let built = self.calls.built.borrow().get(var).map(|v| v.source);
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
            Some(ValueSource::Parts | ValueSource::Closure(_) | ValueSource::Unknown) | None => {
                return false;
            }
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

    /// `fault`, raised comparing the images of state `built` under the SYMMETRY's `perms`. TLC
    /// raises it through the innermost value holding a source, which a part a permutation
    /// leaves as it is keeps
    pub(crate) fn orbit_fault(&self, fault: Fault, built: &[Value], perms: &Permutations) -> Fault {
        if self.calls.pass.get() != Some(DiagnosticPass::Init) || !matches!(fault, Fault::Eval(_)) {
            return fault;
        }
        // TLC computed these before the pass, whose values share them
        let unsourced = &mut |x: &Value| {
            if x.sourced().is_none() {
                drop(x.clone().with_source(false));
            }
        };
        for cache in &self.prog.caches {
            if let Some(v) = cache.memo.borrow().value() {
                v.each_listed_part(unsourced);
            }
        }
        for v in &self.prog.consts {
            v.each_listed_part(unsourced);
        }
        let through = match built.iter().all(tracked_without_source) {
            true => Some(false),
            false => failing_images(built, perms, self.budget(), compared_through_source),
        };
        match through {
            Some(true) => return fault.sourced(),
            Some(false) => self.raised_here(&fault),
            None => {}
        }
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
    /// does. A VIEW gives what it builds none, but a part of that value may be one the state
    /// holds, whose own source an error can leave through
    pub(crate) fn built_at(&self, e: &Expr) -> ValueSource {
        match self.value_sources() {
            ValueSources::Tracked => ValueSource::Built(BuildSite(e.id())),
            ValueSources::Inherited => ValueSource::Unknown,
            ValueSources::None => ValueSource::Unsourced,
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
                (_, Some(Doubt::Receiver | Doubt::Closure(_) | Doubt::Message)) => {
                    Thrown::UnknownSource
                }
                (DiagnosticStack::Fingerprint { .. } | DiagnosticStack::State { .. }, None) => {
                    Thrown::Fingerprint
                }
                (DiagnosticStack::Nested(_), None) => Thrown::Nested,
            })
    }

    /// How TLC's retry of a liveness step under its call-stack tool raises the error `run`
    /// raised, none inside another diagnostic pass or where `run` raises nothing again
    pub(crate) fn retry_liveness<T>(&self, run: impl FnOnce() -> T) -> Option<Thrown> {
        if self.in_diagnostic() {
            return None;
        }
        let rng = self.rng_state();
        self.start_diagnostic(DiagnosticPass::Liveness);
        run();
        let thrown = self.thrown();
        self.finish_diagnostic();
        self.set_rng_state(rng);
        thrown
    }

    /// [`Self::retry_liveness`] of `run` once `before` has run in the same retry, none where
    /// `before` gave no value it was given a source
    pub(crate) fn retry_liveness_after<T>(
        &self,
        before: impl FnOnce(),
        run: impl FnOnce() -> T,
    ) -> Option<Thrown> {
        let mut adopts = false;
        let thrown = self.retry_liveness(|| {
            before();
            self.calls.failure.take();
            adopts = !self.calls.adopted.borrow().is_empty();
            if adopts {
                run();
            }
        });
        thrown.filter(|_| adopts)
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
            return match self.reads_no_source(e) {
                true => self.unsourced(run),
                false => run(),
            };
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
        formatted: &[&Value],
    ) {
        if self.calls.pass.get().is_some() {
            let doubt = self.prints(formatted);
            self.calls
                .failure
                .replace(Some(self.capture(fault, source, doubt)));
        }
    }

    /// The doubt over a message that prints `formatted`. An error printing one is raised in place
    /// of the message's, through the source of whichever value inside it failed
    fn prints(&self, formatted: &[&Value]) -> Option<Doubt> {
        let known = formatted.iter().all(|v| self.prints_without_error(v));
        (!known).then_some(Doubt::Message)
    }

    /// Whether TLC is known to print `v` with no error, which could leave through any part of it
    fn prints_without_error(&self, v: &Value) -> bool {
        formats_without_source(v) || tlc_prints(v, self.budget())
    }

    /// The error `reason` TLC raises in place of an exception it caught where it is, outside
    /// any value's source. Its call stack stays frozen where the caught one unwound, if it did
    pub(crate) fn replaces_caught(&self, formatted: &[&Value], reason: String) -> Fault {
        if self.calls.pass.get().is_some() {
            let fault = CheckError::Raised(TlcError::Eval(reason.clone()));
            let doubt = self.prints(formatted);
            let mut failure = self.calls.failure.borrow_mut();
            match failure.as_mut() {
                Some(held) if held.unwound => {
                    held.diagnostic.fault = fault;
                    held.doubt = doubt;
                }
                _ => *failure = Some(self.capture(fault, None, doubt)),
            }
        }
        Fault::eval(reason)
    }

    /// The evaluator's own error `reason`, which TLC's `Tool` raises where it is, outside any
    /// value's source
    pub(crate) fn evaluator_fault(&self, reason: String) -> Fault {
        self.evaluator_fault_formatting(&[], reason)
    }

    pub(crate) fn evaluator_fault_formatting(&self, formatted: &[&Value], reason: String) -> Fault {
        self.freeze_formatting(
            CheckError::Raised(TlcError::Eval(reason.clone())),
            None,
            formatted,
        );
        Fault::eval(reason)
    }

    /// Holds `fault`, which TLC's `Tool` raises itself where it is, outside any value's source
    pub(crate) fn raised_here(&self, fault: &Fault) {
        self.raised_here_formatting(&[], fault);
    }

    pub(crate) fn raised_here_formatting(&self, formatted: &[&Value], fault: &Fault) {
        if let Ok(fault) = CheckError::raised(fault.clone()) {
            self.freeze_formatting(fault, None, formatted);
        }
    }

    /// The source of an error listing what `set` holds, for a bound or a `CHOOSE`: a set lists
    /// itself, and `Tool` refuses any other value
    pub(crate) fn listing_source(&self, set: &Value) -> ValueSource {
        match set.is_set() {
            true => self.source_of(set),
            false => ValueSource::Unsourced,
        }
    }

    /// Notes that an operator whose result TLC gives a source, a `\cup` with an empty set or a
    /// `DOMAIN`, returned a value it did not make. Every expression `v` reaches, or already
    /// shares it, meets that source from here on
    pub(crate) fn adopt(&self, v: &Value) {
        if self.in_diagnostic() && !self.untraced() {
            self.calls.adopted.borrow_mut().insert(v.clone());
        }
    }

    /// Whether `v` may be a value that holds the source of an operator that returned it
    /// ([`Self::adopt`]), which an equal value is not told apart from
    pub(crate) fn adopted(&self, v: &Value) -> bool {
        let adopted = self.calls.adopted.borrow();
        !adopted.is_empty() && adopted.contains(v)
    }

    /// Whether a part of `v` may hold such a source, as `v` itself does in [`Self::adopted`]
    pub(crate) fn adopted_within(&self, v: &Value) -> bool {
        if self.calls.adopted.borrow().is_empty() {
            return false;
        }
        let part = |x: &Value| self.adopted(x) || self.adopted_within(x);
        match v {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => false,
            Value::Set(xs) | Value::Seq(xs, _) => xs.iter().any(part),
            Value::Rec(fs, _) => fs.iter().any(|(_, x)| part(x)),
            Value::Fun(kv, _) => kv.iter().any(|(k, x)| part(k) || part(x)),
            Value::Lazy(_) => match warpspec_tlc_value::set_enum_items(v) {
                Some(xs) => xs.iter().any(part),
                None => true,
            },
            Value::Misread(m) => m.both().into_iter().any(part),
            Value::LazyFun(_) => true,
        }
    }

    /// [`ValueSource::of`] for a value whose parts may have been adopted
    pub(crate) fn with_parts(&self, source: ValueSource, v: &Value) -> ValueSource {
        match source.of(v) {
            ValueSource::Unsourced if source == ValueSource::Parts && self.adopted_within(v) => {
                ValueSource::Unknown
            }
            known => known,
        }
    }

    /// The source of `v` as far as the value alone tells: no evaluator gives one to a scalar, to
    /// a function, though its parts may hold one, or to a filter or a function TLC keeps lazy,
    /// which `CallStackTool` copies without its source
    pub(crate) fn source_of(&self, v: &Value) -> ValueSource {
        match Self::closure_source(v) {
            Some(closure) => closure,
            None if self.adopted(v) => ValueSource::Unknown,
            None if is_scalar(v) => ValueSource::Unsourced,
            None if is_built_function(v) => ValueSource::Parts,
            None => ValueSource::Unknown,
        }
    }

    /// The source of a filter or a function TLC keeps lazy. Each evaluation that gives one copies
    /// it, so not even a `\cup` that returned it leaves it a source
    fn closure_source(v: &Value) -> Option<ValueSource> {
        match v {
            Value::LazyFun(id) => Some(ValueSource::Closure(Handle::Function(*id))),
            Value::Lazy(l) => match &**l {
                Lazy::Filter(id) => Some(ValueSource::Closure(Handle::Filter(*id))),
                Lazy::FailedFilter(_, _, failure) => {
                    Some(failure.filter().map_or(ValueSource::Unsourced, |id| {
                        ValueSource::Closure(Handle::Filter(id))
                    }))
                }
                Lazy::Unreduced(_, _, Origin::Filter(..)) => Some(ValueSource::Unsourced),
                _ => None,
            },
            _ => None,
        }
    }

    /// Notes that `fault` leaves an operation on a receiver from `source`, which TLC's handler
    /// there (`if (hasSource())`) raises as a `FingerprintException` where it holds one. It
    /// owns that rule for every operation the interpreter runs on a value, whether the error
    /// arose in the operation, whose message prints `formatted`, or in an expression inside it
    pub(crate) fn raised_on(&self, source: ValueSource, formatted: &[&Value], fault: &Fault) {
        if self.calls.pass.get().is_none() {
            return;
        }
        let Ok(raised) = CheckError::raised(fault.clone()) else {
            return;
        };
        let receiver = match (source, fault) {
            (ValueSource::Built(site), _) => {
                Receiver::Sourced(self.prog.locations.get(&site.expr()))
            }
            (
                ValueSource::Unsourced
                | ValueSource::Parts
                | ValueSource::Decoded
                | ValueSource::Closure(_)
                | ValueSource::Unknown,
                Fault::Sourced(_),
            ) => match self.value_sources() {
                // the value itself knew it holds a source
                ValueSources::Tracked => Receiver::Sourced(None),
                // a value raises as if it held one here, built by the VIEW or read from the state
                ValueSources::Inherited => Receiver::Unknown,
                ValueSources::None => Receiver::Unsourced,
            },
            (ValueSource::Unsourced | ValueSource::Decoded, _) => Receiver::Unsourced,
            (ValueSource::Closure(id), _) => Receiver::Closure(id),
            (ValueSource::Parts | ValueSource::Unknown, _) => Receiver::Unknown,
        };
        if self.calls.failure.borrow().is_none() {
            // printing may evaluate, so it runs before the failure is held
            let doubt = self.prints(formatted);
            let built = match source {
                ValueSource::Built(site) => Some(site.expr()),
                ValueSource::Unsourced
                | ValueSource::Parts
                | ValueSource::Decoded
                | ValueSource::Closure(_)
                | ValueSource::Unknown => None,
            };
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

    /// Whether TLC can print `v`, and convert it to compare it, with no error that may leave
    /// through a part of it. It sorts a function's keys to convert it, and only a key raises an
    /// error there
    fn converts_without_source(&self, v: &Value) -> bool {
        self.sorts_without_source(v)
            && formats_without_source(v)
            && match v {
                Value::Set(xs) | Value::Seq(xs, _) => {
                    xs.iter().all(|x| self.converts_without_source(x))
                }
                Value::Rec(fs, _) => fs.iter().all(|(_, x)| self.converts_without_source(x)),
                Value::Fun(kv, _) => kv.iter().all(|(k, x)| {
                    self.converts_without_source(k) && self.converts_without_source(x)
                }),
                Value::Misread(m) => {
                    (m.both().into_iter()).all(|x| self.converts_without_source(x))
                }
                Value::Bool(_)
                | Value::Int(_)
                | Value::Str(_)
                | Value::Model(_)
                | Value::Lazy(_)
                | Value::LazyFun(_) => true,
            }
    }

    /// Whether no key of `v`, where it is a function, raises an error that may leave through a
    /// source as TLC sorts its keys
    fn sorts_without_source(&self, v: &Value) -> bool {
        match v {
            Value::Fun(kv, _) => {
                kv.iter().all(|(k, _)| is_scalar(k)) || v.graph(self.budget()).is_ok()
            }
            // converting it evaluates its entries
            Value::LazyFun(_) => false,
            _ => true,
        }
    }

    /// The source `source` of `v` as the right operand of a comparison, which prints or converts
    /// it without asking any of its parts more
    pub(crate) fn asked(&self, source: ValueSource, v: &Value) -> ValueSource {
        match source {
            ValueSource::Parts if self.converts_without_source(v) => ValueSource::Unsourced,
            ValueSource::Parts
            | ValueSource::Built(_)
            | ValueSource::Unsourced
            | ValueSource::Decoded
            | ValueSource::Closure(_)
            | ValueSource::Unknown => source,
        }
    }

    /// Whether the error `x.equals(y)` raises meets no value on its way out that may hold a
    /// source, where `x` holds none and `made` tells of its parts. TLC asks each
    /// part of the left operand about its counterpart, so only the values of `x` around the pair
    /// that fails have a handler: a function adds none, and a tuple, record or set may. An error
    /// printing a side could leave through any part of it, so both must print without one
    pub(crate) fn equality_meets_no_source(&self, x: &Value, y: &Value, made: &Made) -> bool {
        if !self.prints_without_error(x) || !self.prints_without_error(y) {
            return false;
        }
        let budget = self.budget();
        match x {
            Value::Seq(xs, Dom::Tuple) => match y.tuple_items(budget) {
                Ok(Some(ys)) => {
                    let parts = (1..).map(|i| made.part(Some(&Value::Int(i))));
                    xs.len() == ys.len() && self.refused_pair(xs.iter().zip(ys.iter()).zip(parts))
                }
                // the tuple refuses a value of any other kind itself, once it has sorted the keys
                // of a function
                Ok(None) => self.sorts_without_source(y),
                Err(_) => false,
            },
            Value::Rec(xs, RecordForm::Record) => match y {
                // the record refuses what it cannot convert to one itself, once it has sorted the
                // keys of a function
                Value::Rec(ys, _) => {
                    let pairs = xs.iter().zip(ys.iter()).map(|((name, p), (_, q))| {
                        ((p, q), made.part(Some(&Value::Str(name.clone()))))
                    });
                    xs.len() == ys.len() && self.refused_pair(pairs)
                }
                _ => self.sorts_without_source(y),
            },
            // the set refuses a value of any other kind itself, and TLC sorts both sets before
            // it compares their members in turn
            Value::Set(xs) => {
                !y.is_set()
                    || self.listed_beside(y, xs.len()).is_some_and(|ys| {
                        let members = std::iter::repeat(made.part(None));
                        self.refused_pair(xs.iter().zip(ys.iter()).zip(members))
                    })
            }
            Value::Lazy(l) if matches!(**l, Lazy::Unreduced(_, _, Origin::Enum)) => !y.is_set(),
            _ => self.refused_plain(x, y, made),
        }
    }

    /// The `len` members of the set `y` in TLC's order, none where it holds another number of
    /// them, or listing them could fail or evaluate a predicate
    fn listed_beside(&self, y: &Value, len: usize) -> Option<crate::value::Items<Value>> {
        let budget = self.budget();
        match y {
            Value::Set(_) => {}
            Value::Lazy(l) => match &**l {
                Lazy::Interval(..)
                | Lazy::Subset(Value::Set(_))
                | Lazy::Unreduced(_, _, Origin::Enum) => {}
                _ => return None,
            },
            _ => return None,
        }
        if crate::value::tlc_size(y, budget).ok()? != len as u64 {
            return None;
        }
        y.members(budget).ok()
    }

    /// [`Self::equality_meets_no_source`] where the first of `pairs` TLC cannot compare fails, each
    /// with what is known of its left part
    fn refused_pair<'v>(
        &self,
        mut pairs: impl Iterator<Item = ((&'v Value, &'v Value), Made)>,
    ) -> bool {
        pairs
            .find_map(
                |((p, q), made)| match crate::value::eq(p, q, self.budget()) {
                    Ok(true) => None,
                    Ok(false) => Some(false),
                    Err(_) => Some(self.refused_part(p, q, &made)),
                },
            )
            .unwrap_or(false)
    }

    /// [`Self::equality_meets_no_source`] for a part `x` of a value, which may hold a source
    /// unless it is a scalar or a function, or `made` tells that TLC gives it none
    fn refused_part(&self, x: &Value, y: &Value, made: &Made) -> bool {
        match made.unsourced() && !self.adopted(x) {
            true => self.equality_meets_no_source(x, y, made),
            false => self.refused_plain(x, y, made),
        }
    }

    /// [`Self::refused_part`] for a scalar or a function, the values TLC gives no source
    fn refused_plain(&self, x: &Value, y: &Value, made: &Made) -> bool {
        if self.adopted(x) {
            return false;
        }
        if is_scalar(x) {
            return true;
        }
        if !is_built_function(x) || x.unbuilt() || y.unbuilt() {
            return false;
        }
        // the function refuses a value of any other kind itself
        if !y.is_fcn() {
            return true;
        }
        let budget = self.budget();
        let (Ok(Some(f)), Ok(Some(g))) = (x.graph(budget), y.graph(budget)) else {
            return self.sorts_without_source(x) && self.sorts_without_source(y);
        };
        let on_interval = matches!(
            y,
            Value::Seq(_, Dom::Tuple | Dom::Interval) | Value::Fun(_, Dom::Interval)
        );
        if on_interval && f.iter().any(|(k, _)| !matches!(k, Value::Int(_))) {
            // the function tests its keys against the other's interval itself
            return true;
        }
        let keys = (f.iter().zip(&g)).map(|((p, _), (q, _))| ((p, q), made.key()));
        let values = (f.iter().zip(&g)).map(|((k, p), (_, q))| ((p, q), made.part(Some(k))));
        self.refused_pair(keys.chain(values))
    }

    /// Notes that `fault` left looking `k` up in the function `f`, whose source is `own`. It
    /// refuses a key outside its interval's kind or its domain itself, and any other key is
    /// refused by a key of `f`, asked in turn whether it equals `k`, whose source `made` or
    /// `key_source` tells where the value alone does not
    pub(crate) fn raised_by_lookup(
        &self,
        (f, k): (&Value, &Value),
        (own, made): (ValueSource, &Made),
        key_source: impl Fn(&Value) -> ValueSource,
        fault: &Fault,
    ) {
        if self.calls.pass.get().is_none() {
            return;
        }
        let own = match own {
            ValueSource::Built(_) => own,
            _ if self.adopted(f) => ValueSource::Unknown,
            _ => own,
        };
        match own {
            ValueSource::Built(_) | ValueSource::Closure(_) | ValueSource::Unknown => {
                self.raised_on(own, &[f, k], fault);
                return;
            }
            // no part of the function holds one either, and neither does any the key raises
            ValueSource::Unsourced | ValueSource::Decoded if self.converts_without_source(k) => {
                self.raised_on(own, &[f, k], fault);
                return;
            }
            ValueSource::Unsourced | ValueSource::Decoded | ValueSource::Parts => {}
        }
        // the keys of any other function are all numbers, or all strings
        let (pairs, scalar) = match f {
            Value::Fun(kv, _) => (&kv[..], None),
            Value::Seq(xs, _) => (&[][..], xs.first().map(|_| Value::Int(1))),
            Value::Rec(fs, _) => (
                &[][..],
                fs.first().map(|(name, _)| Value::Str(name.clone())),
            ),
            _ => (&[][..], None),
        };
        let keys = || pairs.iter().map(|(key, _)| key).chain(&scalar);
        // a longer domain is searched by comparing, whose order decides which key refuses `k`
        let in_turn = pairs.len() < LINEAR_SEARCH_THRESHOLD || keys().all(is_scalar);
        let prints =
            self.prints_without_error(k) && keys().all(|key| self.prints_without_error(key));
        if f.unbuilt() || self.lazy.built_early.get() || !prints {
            self.raised_on(ValueSource::Unknown, &[], fault);
            return;
        }
        let on_interval = matches!(
            f,
            Value::Fun(_, Dom::Interval) | Value::Seq(_, Dom::Interval)
        );
        if on_interval && !matches!(k, Value::Int(_)) {
            self.raised_on(ValueSource::Unsourced, &[k], fault);
            return;
        }
        let refuses = |key: &&Value| crate::value::eq(key, k, self.budget()).is_err();
        let refusing: Vec<&Value> = keys().filter(refuses).collect();
        let compares = |key: &Value| crate::value::cmp(key, k, self.budget()).is_ok();
        if refusing.is_empty() && (in_turn || keys().all(compares)) {
            self.raised_on(ValueSource::Unsourced, &[f, k], fault);
            return;
        }
        let converts = self.converts_without_source(k);
        let known = |key: &&Value| self.refused_part(key, k, &made.key());
        let unsourced = |key: &Value| key_source(key) == ValueSource::Unsourced;
        let source = match &refusing[..] {
            [] => ValueSource::Unknown,
            asked if in_turn && asked.iter().all(known) => ValueSource::Unsourced,
            asked if in_turn && converts && asked.iter().all(|key| unsourced(key)) => {
                ValueSource::Unsourced
            }
            _ if converts && keys().all(unsourced) => ValueSource::Unsourced,
            [key] if in_turn && converts => key_source(key),
            _ => ValueSource::Unknown,
        };
        self.raised_on(source, &[k], fault);
    }

    /// Notes that `fault` left updating `v`, whose source is `own` and of which `made` tells, at the
    /// path `keys` (`EXCEPT`), whose top level's keys have the source `key_source` tells. TLC walks the whole
    /// path first (`Value.select`), each value on it looking up the next key itself with only the
    /// handler of `v` around that, then evaluates the right side outside every value
    pub(crate) fn raised_by_update(
        &self,
        (v, keys): (&Value, &[Value]),
        (own, made): (ValueSource, &Made),
        key_source: impl Fn(&Value) -> ValueSource,
        fault: &Fault,
    ) {
        if self.calls.pass.get().is_none() {
            return;
        }
        if matches!(v, Value::LazyFun(_)) {
            // an error no value of the path placed may have left through one that holds a source
            let source = match self.calls.failure.borrow().is_some() {
                true => self.source_of(v),
                false => ValueSource::Unknown,
            };
            self.raised_on(source, &[], fault);
            return;
        }
        match self.calls.failure.borrow().as_ref() {
            // the right side raised it
            Some(held) if held.unwound => return,
            Some(_) | None => {}
        }
        let sourceless = matches!(
            own,
            ValueSource::Unsourced | ValueSource::Decoded | ValueSource::Parts
        );
        if !self.raised_on_path((v, keys), (own, made), key_source, fault) || !sourceless {
            let through = match own {
                // only the handler of `v` is around the walk, whatever value of the path refused it
                ValueSource::Built(_) => own,
                ValueSource::Unsourced
                | ValueSource::Parts
                | ValueSource::Decoded
                | ValueSource::Closure(_)
                | ValueSource::Unknown => ValueSource::Unknown,
            };
            self.raised_on(through, &[], fault);
        }
    }

    /// Notes that `fault` left selecting the key `k` of `at`, a value an unbuilt function gave as
    /// `EXCEPT` walked its path. One that is unbuilt itself notes its own
    pub(crate) fn raised_inside_closure(&self, at: &Value, k: &Value, fault: &Fault) {
        if self.calls.pass.get().is_none() || self.calls.failure.borrow().is_some() {
            return;
        }
        match at {
            Value::LazyFun(_) => {}
            // `Value.select` refuses it with no handler of its own
            at if !at.is_fcn() => self.raised_on(ValueSource::Unsourced, &[at], fault),
            at if is_built_function(at) => {
                let unknown = |_: &Value| ValueSource::Unknown;
                self.raised_by_lookup(
                    (at, k),
                    (self.source_of(at), &Made::Unknown),
                    unknown,
                    fault,
                );
            }
            _ => self.raised_on(ValueSource::Unknown, &[], fault),
        }
    }

    /// Places `fault`, met walking the path `keys` from `v`, at the value of the path that raised
    /// it, false where that value may hold a source
    fn raised_on_path(
        &self,
        (v, keys): (&Value, &[Value]),
        (own, made): (ValueSource, &Made),
        key_source: impl Fn(&Value) -> ValueSource,
        fault: &Fault,
    ) -> bool {
        if self.calls.failure.borrow().is_some()
            || !keys.iter().all(|k| self.prints_without_error(k))
        {
            return false;
        }
        let (mut at, mut made) = (v.clone(), made.clone());
        for (depth, k) in keys.iter().enumerate() {
            if !at.is_fcn() {
                // `Value.select` refuses it with only the handler of `v` around
                self.raised_on(ValueSource::Unsourced, &[&at], fault);
                return true;
            }
            let record = match &at {
                Value::Seq(_, Dom::Tuple) | Value::Rec(_, RecordForm::Record) => true,
                at if is_built_function(at) => false,
                _ => return false,
            };
            if let Ok(Some(next)) = at.apply(k, self.budget()) {
                at = next;
                made = made.part(Some(k));
                continue;
            }
            if record {
                // a tuple or record a set made refuses the key itself, and holds no source
                // however that set is written
                let unsourced = match depth {
                    0 => own == ValueSource::Parts,
                    _ => made.unsourced() && !self.adopted(&at),
                };
                if unsourced {
                    self.raised_on(ValueSource::Unsourced, &[&at, k], fault);
                }
                return unsourced;
            }
            let known = |key: &Value| match depth {
                0 => key_source(key),
                _ => ValueSource::Unknown,
            };
            // the handler of `v` is the caller's, and one further down may be adopted
            let own = match (depth, own) {
                (0, ValueSource::Unsourced | ValueSource::Decoded) => own,
                (0, _) => ValueSource::Parts,
                _ => self.source_of(&at),
            };
            self.raised_by_lookup((&at, k), (own, &made), known, fault);
            return true;
        }
        false
    }

    /// The source the error now held leaves through where the value at `receiver` asked the one
    /// at `operand`. A lazy closure lists itself with no handler between, so an error it raised
    /// listing its own members meets none, whatever the operand holds
    pub(crate) fn between(&self, receiver: ValueSource, operand: ValueSource) -> ValueSource {
        match self.listing_failed(receiver) {
            true => receiver,
            false => (self.past_listing(receiver)).with_operand(self.past_listing(operand)),
        }
    }

    /// Whether the error now held is one the lazy closure at `source` raised listing itself
    pub(crate) fn listing_failed(&self, source: ValueSource) -> bool {
        match (source, self.calls.failure.borrow().as_ref()) {
            (ValueSource::Closure(id), Some(held)) => held.doubt == Some(Doubt::Closure(id)),
            _ => false,
        }
    }

    /// `source` once a lazy closure there is listed without an error. The values it listed then
    /// stand in its place, and any of them that holds a source wraps what it raises
    fn past_listing(&self, source: ValueSource) -> ValueSource {
        match source {
            ValueSource::Closure(id)
                if !self.listing_failed(source) && !self.lists_no_source(id) =>
            {
                ValueSource::Unknown
            }
            known => known,
        }
    }

    /// Whether nothing the lazy closure `id` lists can hold a source
    fn lists_no_source(&self, id: Handle) -> bool {
        match id {
            Handle::Function(id) => self
                .built_graph(id)
                .is_some_and(|graph| parts_hold_no_source(&graph) && !self.adopted_within(&graph)),
            Handle::Filter(id) => {
                let set = self.filter_set(id);
                !set.is_set() || members_hold_no_source(&set) && !self.adopted_members(&set)
            }
        }
    }

    /// Whether a member `set` holds may have been adopted. A set that lists its members anew
    /// holds none
    pub(crate) fn adopted_members(&self, set: &Value) -> bool {
        warpspec_tlc_value::set_enum_items(set).is_some() && self.adopted_within(set)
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
        if let Some(held) = self.calls.failure.borrow_mut().as_mut()
            && let Ok(raised) = CheckError::raised(fault.clone())
        {
            held.diagnostic.fault = raised;
            if matches!(held.doubt, Some(Doubt::Receiver | Doubt::Closure(_))) {
                held.doubt = None;
            }
            if let DiagnosticStack::Fingerprint { frames, source, .. } = &mut held.diagnostic.stack
            {
                let mut frames = std::mem::take(frames);
                frames.extend(source.take());
                held.diagnostic.stack = DiagnosticStack::Nested(frames);
            }
        }
        fault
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
