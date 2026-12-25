//! Expression frames belong to one diagnostic evaluation on one machine

use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, OpId};
use warpspec_tlc_value::RuntimeClass;

use crate::{
    CheckError,
    error::{Fault, R, TlcError},
    eval::{Ctx, Machine, St},
    load::SpecLoc,
    value::{Lazy, Origin, Value, tlc_prints},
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

/// A failure held with whether the site that raised it could tell its receiver's source
struct Frozen {
    diagnostic: EvaluationDiagnostic,
    unknown_source: bool,
    /// The last expression of the stack held, which TLC prints once when pushed again next
    top: Option<ExprId>,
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
    /// The pass built it at this tuple or record (`Tool.evalAppl` sets its source): the
    /// operation's error is a `FingerprintException` naming the expression
    Built(ExprId),
    /// TLC holds it with no source, as a constant computed at startup or a value of the state
    /// a step leaves: the operation's error is raised where the operation is
    Unsourced,
    /// The interpreter cannot tell which ([`Thrown::UnknownSource`])
    Unknown,
}

#[derive(Default)]
pub(crate) struct CallStack {
    pass: Cell<Option<DiagnosticPass>>,
    /// Whether the pass is fingerprinting a state ([`Machine::fingerprinting`]), outside the
    /// call-stack tool
    untraced: Cell<bool>,
    frames: RefCell<Vec<ExprId>>,
    failure: RefCell<Option<Frozen>>,
    /// The source of each variable's value in the state the pass builds: Init's state, or
    /// the successor of the step it replays
    built: RefCell<Vec<ValueSource>>,
    /// The frozen stack of a pass going past its failure
    gone_on: RefCell<Option<GoneOn>>,
    /// Whether this diagnostic pass built or observed a function that TLC holds lazily as a
    /// `FcnLambdaValue` whose domain may hold a source
    unbuilt_function: Cell<bool>,
}

/// Whether `v` is a value TLC's call-stack tool never gives a source
fn is_scalar(v: &Value) -> bool {
    matches!(
        v,
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
    )
}

/// Whether no part of `v` can hold a source: TLC's evaluator gives one to the tuples, records,
/// sets and lazy functions it builds, while scalars and built `FcnRcdValue`s never receive one.
/// When `allow_fcn_rcd` is false (because the pass built or observed a function that TLC holds
/// as a `FcnLambdaValue`), `FcnRcd` values are treated as potentially sourced
fn holds_no_source(v: &Value, allow_fcn_rcd: bool) -> bool {
    match v.runtime_class() {
        RuntimeClass::Bool | RuntimeClass::Int | RuntimeClass::String | RuntimeClass::Model => true,
        RuntimeClass::FcnRcd if allow_fcn_rcd => match v {
            Value::Fun(kv, _) => kv.iter().all(|(k, x)| {
                holds_no_source(k, allow_fcn_rcd) && holds_no_source(x, allow_fcn_rcd)
            }),
            Value::Seq(xs, _) => xs.iter().all(|x| holds_no_source(x, allow_fcn_rcd)),
            Value::Rec(fs, _) => fs.iter().all(|(_, x)| holds_no_source(x, allow_fcn_rcd)),
            _ => false,
        },
        _ => false,
    }
}

/// Whether comparing or normalizing `v` as a secondary operand of an operation on an unsourced
/// receiver cannot raise through any source held inside `v`
fn compares_without_source(v: &Value, allow_fcn_rcd: bool) -> bool {
    if !formats_without_source(v) {
        return false;
    }
    match v.runtime_class() {
        RuntimeClass::FcnLambda => return false,
        RuntimeClass::FcnRcd if !allow_fcn_rcd => return false,
        _ => {}
    }
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        Value::Set(xs) | Value::Seq(xs, _) => {
            xs.iter().all(|x| compares_without_source(x, allow_fcn_rcd))
        }
        Value::Rec(fs, _) => fs
            .iter()
            .all(|(_, x)| compares_without_source(x, allow_fcn_rcd)),
        Value::Fun(kv, _) => {
            (v.is_sorted_or_normalized()
                || kv.iter().all(|(k, _)| holds_no_source(k, allow_fcn_rcd)))
                && kv.iter().all(|(k, x)| {
                    compares_without_source(k, allow_fcn_rcd)
                        && compares_without_source(x, allow_fcn_rcd)
                })
        }
        Value::Lazy(l) => match &**l {
            Lazy::Any | Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => true,
            Lazy::Seq(s) => compares_without_source(s, allow_fcn_rcd),
            Lazy::Unreduced(xs, _, Origin::Enum) if xs.len() <= 1 => {
                xs.iter().all(|x| compares_without_source(x, allow_fcn_rcd))
            }
            _ => false,
        },
        Value::LazyFun(_) => false,
    }
}

/// Whether TLC can print the value without normalizing a set or materializing a lazy value
fn formats_without_source(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().all(formats_without_source),
        Value::Rec(fs, _) => fs.iter().all(|(_, x)| formats_without_source(x)),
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
pub(crate) fn permuted_sources(built: &[Value], permuted: &[Value]) -> Vec<ValueSource> {
    built
        .iter()
        .zip(permuted)
        .map(|(old, new)| match old == new {
            true => ValueSource::Unknown,
            false => ValueSource::Unsourced,
        })
        .collect()
}

impl Machine<'_> {
    pub(crate) fn start_diagnostic(&self, pass: DiagnosticPass) {
        self.calls.pass.set(Some(pass));
        self.calls.failure.take();
        self.calls.gone_on.take();
        self.calls.built.borrow_mut().clear();
        self.calls.unbuilt_function.set(false);
        self.prog.clear_eval_caches();
    }

    pub(crate) fn finish_diagnostic(&self) -> Option<EvaluationDiagnostic> {
        self.calls.pass.set(None);
        self.calls.gone_on.take();
        self.calls.built.borrow_mut().clear();
        self.calls.unbuilt_function.set(false);
        self.calls.failure.take().map(|f| f.diagnostic)
    }

    /// Records that this diagnostic pass built or observed a function that TLC holds lazily as
    /// a `FcnLambdaValue`, so `FcnRcd` values may stand for a sourced `FcnLambdaValue` in TLC
    pub(crate) fn note_unbuilt_function(&self) {
        if self.calls.pass.get().is_some() {
            self.calls.unbuilt_function.set(true);
        }
    }

    /// Records that the walk building the pass's state assigned variable `var` a value from
    /// `source`, giving the source it held before, which the walk restores as it backtracks
    pub(crate) fn hold_source(&self, var: usize, source: ValueSource) -> ValueSource {
        if self.calls.pass.get().is_none() {
            return ValueSource::Unknown;
        }
        let mut built = self.calls.built.borrow_mut();
        if built.len() <= var {
            built.resize(var + 1, ValueSource::Unknown);
        }
        std::mem::replace(&mut built[var], source)
    }

    /// The source of each variable of the state the walk has built so far, which its checks
    /// read once the walk has moved on ([`Self::checking_built`])
    pub(crate) fn built_sources(&self) -> Vec<ValueSource> {
        self.calls.built.borrow().clone()
    }

    /// Runs `check` over a state the pass built, whose variables hold values from `sources`
    pub(crate) fn checking_built<T>(
        &self,
        sources: Vec<ValueSource>,
        check: impl FnOnce() -> T,
    ) -> T {
        let walk = self.calls.built.replace(sources);
        let result = check();
        self.calls.built.replace(walk);
        result
    }

    /// The source of the value of variable `var` read in `cx`, `primed` for a read of `x'`:
    /// a read of the state the pass builds has the source its walk recorded, and one of the
    /// state a step leaves, which the search built before the pass, has none
    pub(crate) fn var_source(&self, var: usize, primed: bool, cx: &Ctx<'_>) -> ValueSource {
        if self.calls.pass.get().is_none() {
            return ValueSource::Unknown;
        }
        // with no next state the evaluation reads only the state the pass builds: Init's
        // predicate, a check of that state, or the inside of a prime
        if primed || matches!(cx.next, St::None) {
            let built = self.calls.built.borrow();
            built.get(var).copied().unwrap_or(ValueSource::Unknown)
        } else {
            ValueSource::Unsourced
        }
    }

    /// Whether a diagnostic pass is running, where values hold their sources
    pub(crate) fn in_diagnostic(&self) -> bool {
        self.calls.pass.get().is_some()
    }

    /// Whether the pass is fingerprinting a state, where TLC evaluates with no call-stack
    /// tool: it pushes no frame and gives the values it builds no source
    pub(crate) fn untraced(&self) -> bool {
        self.calls.untraced.get()
    }

    /// Runs `run`, an evaluation TLC makes fingerprinting a state (`TLCState.fingerPrint`,
    /// which evaluates a VIEW), outside the call-stack tool
    pub(crate) fn fingerprinting<T>(&self, run: impl FnOnce() -> T) -> T {
        let outer = self.calls.untraced.replace(true);
        let result = run();
        self.calls.untraced.set(outer);
        result
    }

    /// `fault`, raised by `view` evaluated on state `t` outside the call-stack tool
    /// ([`Self::fingerprinting`]). What the VIEW builds has no source, so an error is raised
    /// where it is unless the VIEW reads a value the pass may have built, whose source the
    /// failure held already names or leaves unknown
    pub(crate) fn unsourced(&self, fault: Fault, view: &Expr, t: St<'_>) -> Fault {
        let fault = match fault {
            Fault::Sourced(why) => Fault::Eval(why),
            other => other,
        };
        if self.calls.pass.get() == Some(DiagnosticPass::Init)
            && !self.reads_sourced(view, t, &mut HashSet::new())
            && let Ok(raised) = CheckError::raised(fault.clone())
        {
            self.freeze(raised, None);
        }
        fault
    }

    /// `fault`, raised comparing the permuted images of state `built` under SYMMETRY. TLC
    /// raises it through the innermost value holding a source, which a part a permutation
    /// leaves as it is keeps, so an error is raised where it is only where no part of the
    /// state can hold one
    pub(crate) fn orbit_fault(&self, fault: Fault, built: &[Value]) -> Fault {
        let allow_fcn_rcd = !self.calls.unbuilt_function.get();
        if self.calls.pass.get() == Some(DiagnosticPass::Init)
            && built.iter().all(|v| holds_no_source(v, allow_fcn_rcd))
        {
            self.raised_here(&fault);
        }
        fault
    }

    /// Whether `e` may read a value holding a source from state `t` or from what an evaluation
    /// before it left, such as a register
    fn reads_sourced(&self, e: &Expr, t: St<'_>, seen: &mut HashSet<OpId>) -> bool {
        let sourced = match &e.kind {
            ExprKind::Var(v) | ExprKind::Primed(v) => match t {
                St::None => false,
                St::Full(t) => !is_scalar(&t[v.index()]),
                St::Partial(t) => t[v.index()].as_ref().is_some_and(|v| !is_scalar(v)),
            },
            ExprKind::Builtin(b, _) => b.impure(),
            ExprKind::Call(id, _) | ExprKind::OpRef(id) => {
                seen.insert(*id) && self.reads_sourced(&self.prog.hir.ops[*id].body, t, seen)
            }
            _ => false,
        };
        if sourced {
            return true;
        }
        let mut any = false;
        e.each_child(&mut |c| any = any || self.reads_sourced(c, t, seen));
        any
    }

    /// How TLC raises the failure the diagnostic evaluation holds, none when it holds none
    pub(crate) fn thrown(&self) -> Option<Thrown> {
        self.calls.failure.borrow().as_ref().map(|f| {
            match (&f.diagnostic.stack, f.unknown_source) {
                (_, true) => Thrown::UnknownSource,
                (DiagnosticStack::Fingerprint { .. } | DiagnosticStack::State { .. }, false) => {
                    Thrown::Fingerprint
                }
                (DiagnosticStack::Nested(_), false) => Thrown::Nested,
            }
        })
    }

    /// Runs `run` outside the diagnostic pass, which TLC's call-stack tool does not follow into
    pub(crate) fn off_stack<T>(&self, run: impl FnOnce() -> T) -> T {
        let pass = self.calls.pass.take();
        let result = run();
        self.calls.pass.set(pass);
        result
    }

    pub(crate) fn frame<T>(&self, e: &Expr, run: impl FnOnce() -> R<T>) -> R<T> {
        if self.calls.pass.get().is_none() || self.untraced() {
            return run();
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
            Err(f) if self.calls.failure.borrow().is_none() => {
                if let Ok(fault) = CheckError::raised(f.clone()) {
                    let unknown = raises_through_values(&e.kind);
                    self.calls
                        .failure
                        .replace(Some(self.capture(fault, None, unknown)));
                }
            }
            // a speculative evaluation may catch a fault and return a value
            Ok(_) => {
                self.calls.failure.take();
            }
            Err(_) => {}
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
        self.calls.gone_on.replace(Some(GoneOn {
            top: held.top,
            pushed: Vec::new(),
        }));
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
            .unwrap_or_else(|| self.capture(fault.clone(), None, true))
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
            let unknown = !formatted.iter().all(|v| {
                formats_without_source(v)
                    // an error printing a value inside one the pass built goes through that
                    // source too, so only whether it prints matters
                    || source.is_some() && tlc_prints(v, self.budget())
            });
            self.calls
                .failure
                .replace(Some(self.capture(fault, source, unknown)));
        }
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

    /// Holds `fault`, raised by an operation on `receiver`, unless a frame inside the
    /// operation already holds it: as raised where it is when neither `receiver` nor its
    /// parts can hold a source in TLC's call-stack tool (scalars and built `FcnRcdValue`s)
    /// and every secondary operand in `formatted` can be formatted and compared without
    /// raising through a source, and as of unknown source otherwise
    pub(crate) fn raised_on(&self, receiver: &Value, fault: &Fault) {
        self.raised_on_with(receiver, &[], fault);
    }

    pub(crate) fn raised_on_with(&self, receiver: &Value, formatted: &[&Value], fault: &Fault) {
        if self.calls.pass.get().is_none() || self.calls.failure.borrow().is_some() {
            return;
        }
        if let Ok(fault) = CheckError::raised(fault.clone()) {
            let unknown = if is_scalar(receiver) {
                !formatted.iter().all(|v| formats_without_source(v))
            } else {
                let allow_fcn_rcd = !self.calls.unbuilt_function.get();
                !holds_no_source(receiver, allow_fcn_rcd)
                    || !formatted
                        .iter()
                        .all(|v| compares_without_source(v, allow_fcn_rcd))
            };
            self.calls
                .failure
                .replace(Some(self.capture(fault, None, unknown)));
        }
    }

    /// Holds `fault`, raised by `EXCEPT` on `receiver` along `keys`: TLC's
    /// `FcnRcdValue.takeExcept` compares `key.equals(domain[i])` with each key as receiver,
    /// so an error stays unsourced only when neither `receiver` nor any key can hold a source
    pub(crate) fn raised_on_except(&self, receiver: &Value, keys: &[Value], fault: &Fault) {
        if self.calls.pass.get().is_none() || self.calls.failure.borrow().is_some() {
            return;
        }
        if let Ok(fault) = CheckError::raised(fault.clone()) {
            let allow_fcn_rcd = !self.calls.unbuilt_function.get();
            let unknown = !holds_no_source(receiver, allow_fcn_rcd)
                || !keys.iter().all(|k| holds_no_source(k, allow_fcn_rcd));
            self.calls
                .failure
                .replace(Some(self.capture(fault, None, unknown)));
        }
    }

    /// Normalizes `v`, attributing any normalization error to `v`'s source provenance
    pub(crate) fn normalize_diagnostic(
        &self,
        v: Value,
        budget: crate::value::Budget<'_>,
    ) -> R<Value> {
        let allow_fcn_rcd = !self.calls.unbuilt_function.get();
        let unsourced = !self.in_diagnostic() || holds_no_source(&v, allow_fcn_rcd);
        v.normalized(budget).inspect_err(|f| {
            if self.calls.pass.get().is_some()
                && self.calls.failure.borrow().is_none()
                && let Ok(fault) = CheckError::raised(f.clone())
            {
                self.calls
                    .failure
                    .replace(Some(self.capture(fault, None, !unsourced)));
            }
        })
    }

    fn capture(&self, fault: CheckError, source: Option<ExprId>, unknown_source: bool) -> Frozen {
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
            unknown_source,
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
