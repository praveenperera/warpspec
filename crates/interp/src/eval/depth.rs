//! Names the operator whose recursion was too deep for the interpreter's stack

use std::collections::HashMap;

use warpspec_sema::hir::{Expr, ExprId, ExprKind};
use warpspec_sema::startup::Definitions;

use super::Machine;
use super::env::{Binding, Closure, Env, lookup};
use crate::error::{Fault, R};
use crate::uses::{Analysis, Uses};

const TOO_DEEP: &str = "evaluation recursed deeper than the interpreter allows";

/// The recursive calls a fault of too deep an evaluation has left on its way out, by the body
/// each entered. The operator most of them called is the one that did not end: the innermost
/// call may be a helper of it, and the outermost one of its callers
#[derive(Default)]
pub(crate) struct Unwinding {
    calls: HashMap<ExprId, u32>,
    most: u32,
    /// What the calls may do, as often as the stack lets them recurse
    repeats: Uses,
    /// The fault's message as it now reads, which tells it from any other
    message: String,
}

impl Unwinding {
    pub(super) fn start(&mut self) -> Fault {
        *self = Self {
            message: TOO_DEEP.into(),
            ..Self::default()
        };
        Fault::unsupported(TOO_DEEP)
    }

    /// Counts a call of the definition over `body`, and whether it is now the one called most
    fn leave(&mut self, body: ExprId) -> bool {
        let calls = self.calls.entry(body).or_default();
        *calls += 1;
        let leads = *calls > self.most;
        self.most = self.most.max(*calls);
        leads
    }
}

impl<'p> Machine<'p> {
    /// The fault `f` once it leaves the evaluation of `e`
    #[cold]
    pub(super) fn leaves_call(&self, e: &'p Expr, env: &Env<'p>, f: Fault) -> Fault {
        let Fault::Unsupported(message) = &f else {
            return f;
        };
        let mut unwinding = self.limits.unwinding.borrow_mut();
        if *message != unwinding.message {
            return f;
        }
        let Some(body) = self.recursive_body(e, env) else {
            return f;
        };
        if !unwinding.calls.contains_key(&body) {
            let uses = Analysis::after_startup(self.prog).scoped(e, env);
            unwinding.repeats = unwinding.repeats.with(uses);
        }
        if !unwinding.leave(body) {
            return f;
        }
        let Some(operator) = self.prog.locations.definition(body) else {
            return f;
        };
        unwinding.message = format!("{TOO_DEEP}, in {operator}");
        Fault::unsupported(unwinding.message.clone())
    }

    /// Why an evaluation that ended with `f` was too deep, which Java's smaller stack overflows
    /// on too. Any other fault comes back, as does a recursion that prints or writes, since
    /// Java's stack would decide how often it did
    pub(crate) fn endless(&self, f: Fault) -> R<String> {
        let unwinding = self.limits.unwinding.borrow();
        match f {
            Fault::Unsupported(why)
                if why == unwinding.message
                    && !unwinding.calls.is_empty()
                    && !unwinding.repeats.observable() =>
            {
                Ok(why)
            }
            f => Err(f),
        }
    }

    /// The body `e` enters by calling a recursive definition
    fn recursive_body(&self, e: &'p Expr, env: &Env<'p>) -> Option<ExprId> {
        let global = |id| {
            let op = &self.prog.hir.ops[id];
            op.recursive.then(|| op.body.id())
        };
        match &e.kind {
            ExprKind::Call(id, _) => global(*id),
            ExprKind::CallLocal(slot, _) => match lookup(env, *slot).0 {
                Binding::Let(def, ..) | Binding::Op(Closure::Let(def, _)) => {
                    def.recursive.then(|| def.body.id())
                }
                Binding::Op(Closure::Global(id)) => global(*id),
                _ => None,
            },
            _ => None,
        }
    }
}
