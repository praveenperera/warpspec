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
    },
}

#[derive(Default)]
pub(crate) struct CallStack {
    active: Cell<bool>,
    frames: RefCell<Vec<ExprId>>,
    failure: RefCell<Option<EvaluationDiagnostic>>,
}

impl Machine<'_> {
    pub(crate) fn start_diagnostic(&self) {
        self.calls.active.set(true);
        self.calls.failure.take();
    }

    pub(crate) fn finish_diagnostic(&self) -> Option<EvaluationDiagnostic> {
        self.calls.active.set(false);
        self.calls.failure.take()
    }

    pub(crate) fn frame<T>(&self, e: &Expr, run: impl FnOnce() -> R<T>) -> R<T> {
        if !self.calls.active.get() {
            return run();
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
                    self.freeze(fault, None);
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
        self.calls
            .failure
            .take()
            .unwrap_or_else(|| self.capture(fault.clone(), None))
    }

    pub(crate) fn freeze(&self, fault: CheckError, source: Option<ExprId>) {
        if self.calls.active.get() {
            self.calls
                .failure
                .replace(Some(self.capture(fault, source)));
        }
    }

    fn capture(&self, fault: CheckError, source: Option<ExprId>) -> EvaluationDiagnostic {
        let frames = self
            .calls
            .frames
            .borrow()
            .iter()
            .filter_map(|id| self.prog.locations.get(id).cloned())
            .collect();
        let stack = match source.and_then(|id| self.prog.locations.get(&id)) {
            Some(source) => DiagnosticStack::Fingerprint {
                frames,
                source: source.clone(),
            },
            None => DiagnosticStack::Nested(frames),
        };
        EvaluationDiagnostic { fault, stack }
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
