//! Expression frames belong to one diagnostic evaluation on one machine

use std::cell::{Cell, RefCell};
use warpspec_sema::hir::{Expr, ExprId};

use crate::{
    CheckError,
    error::{Fault, R},
    eval::Machine,
    load::SpecLoc,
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
        /// The expression that constructed the receiver
        source: SpecLoc,
        /// Expressions TLC's frozen stack kept after the source, as its pass went past the
        /// failure
        pushed: Vec<SpecLoc>,
    },
}

impl DiagnosticStack {
    /// Adds the expressions TLC's frozen stack kept after the failure, in push order
    fn keep(&mut self, later: Vec<SpecLoc>) {
        match self {
            DiagnosticStack::Nested(frames) => frames.extend(later),
            DiagnosticStack::Fingerprint { pushed, .. } => pushed.extend(later),
        }
    }
}

/// How TLC's call-stack tool raises the failure a diagnostic evaluation holds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Thrown {
    /// A `FingerprintException`: an operation on a value the replay built, with its source
    Fingerprint,
    /// An exception the raising site placed outside any value's source
    Nested,
    /// Caught only where it left an expression's frame, so the operation that raised it is
    /// unknown: TLC raises it as a `FingerprintException` when that operation's receiver is a
    /// value its replay built, which the interpreter does not track
    Unplaced,
}

/// A failure held with how the site that raised it placed it
struct Frozen {
    diagnostic: EvaluationDiagnostic,
    placed: bool,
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

/// What a diagnostic evaluation replays, which decides whether the values it builds hold
/// the expression that built them
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DiagnosticPass {
    /// TLC's second pass over Init, with its call-stack tool: a variable holds the value
    /// object the pass built, with its source
    Init,
    /// A step from a state the search kept, whose variables hold values built before the
    /// replay, with no source
    Step,
}

#[derive(Default)]
pub(crate) struct CallStack {
    pass: Cell<Option<DiagnosticPass>>,
    frames: RefCell<Vec<ExprId>>,
    failure: RefCell<Option<Frozen>>,
    /// The expression that built each variable's value in the Init pass, where the
    /// interpreter knows it
    origins: RefCell<Vec<Option<ExprId>>>,
    /// The frozen stack of a pass going past its failure
    gone_on: RefCell<Option<GoneOn>>,
}

impl Machine<'_> {
    pub(crate) fn start_diagnostic(&self, pass: DiagnosticPass) {
        self.calls.pass.set(Some(pass));
        self.calls.failure.take();
        self.calls.gone_on.take();
        self.calls.origins.borrow_mut().clear();
    }

    pub(crate) fn finish_diagnostic(&self) -> Option<EvaluationDiagnostic> {
        self.calls.pass.set(None);
        self.calls.gone_on.take();
        self.calls.origins.borrow_mut().clear();
        self.calls.failure.take().map(|f| f.diagnostic)
    }

    /// Records that Init's pass assigned variable `var` the value `origin` built, or a value
    /// the interpreter cannot trace to one expression when `origin` is none
    pub(crate) fn assigned_from(&self, var: usize, origin: Option<ExprId>) {
        if self.calls.pass.get() != Some(DiagnosticPass::Init) {
            return;
        }
        let mut origins = self.calls.origins.borrow_mut();
        if origins.len() <= var {
            origins.resize(var + 1, None);
        }
        origins[var] = origin;
    }

    /// The expression that built the value variable `var` holds, when Init's pass built it
    /// there with its source
    pub(crate) fn origin(&self, var: usize) -> Option<ExprId> {
        if self.calls.pass.get() != Some(DiagnosticPass::Init) {
            return None;
        }
        self.calls.origins.borrow().get(var).copied().flatten()
    }

    /// How TLC raises the failure the diagnostic evaluation holds, none when it holds none
    pub(crate) fn thrown(&self) -> Option<Thrown> {
        self.calls
            .failure
            .borrow()
            .as_ref()
            .map(|f| match (&f.diagnostic.stack, f.placed) {
                (DiagnosticStack::Fingerprint { .. }, _) => Thrown::Fingerprint,
                (DiagnosticStack::Nested(_), true) => Thrown::Nested,
                (DiagnosticStack::Nested(_), false) => Thrown::Unplaced,
            })
    }

    pub(crate) fn frame<T>(&self, e: &Expr, run: impl FnOnce() -> R<T>) -> R<T> {
        if self.calls.pass.get().is_none() {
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
                    self.calls
                        .failure
                        .replace(Some(self.capture(fault, None, false)));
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
            .unwrap_or_else(|| self.capture(fault.clone(), None, false))
    }

    /// Holds `fault` as raised here, by an operation on a value built at `source`, or outside
    /// any value's source when `source` is none
    pub(crate) fn freeze(&self, fault: CheckError, source: Option<ExprId>) {
        if self.calls.pass.get().is_some() {
            self.calls
                .failure
                .replace(Some(self.capture(fault, source, true)));
        }
    }

    fn capture(&self, fault: CheckError, source: Option<ExprId>, placed: bool) -> Frozen {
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
            Some(source) => DiagnosticStack::Fingerprint {
                frames,
                source: source.clone(),
                pushed: Vec::new(),
            },
            None => DiagnosticStack::Nested(frames),
        };
        Frozen {
            diagnostic: EvaluationDiagnostic { fault, stack },
            placed,
            top,
        }
    }

    pub(crate) fn empty_sequence(&self, op: &str) -> Fault {
        let message = format!("Attempted to apply {op} to the empty sequence.");
        self.freeze(CheckError::EmptySequence(message.clone()), None);
        Fault::module(message)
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
