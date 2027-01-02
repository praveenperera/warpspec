//! Which arguments must be read where a definition uses them, and not once before its call
//!
//! An action handed to an operator, as in `NoStutter(Lock(self))`, assigns the next state where
//! the operator names its parameter. Its primes can be in a definition the argument calls, in a
//! LET around the call, or in an argument of an outer call, so [`CallFacts`] follows each

use std::cell::RefCell;
use std::collections::HashSet;

use warpspec_sema::hir::{
    CallFacts, CallHost, Expr, ExprId, ExprKind, LetDefinitions, LocalSlot, OpId, Reached,
};
use warpspec_sema::startup::CompilerInput;

use super::super::callgraph::kept;
use super::frames::{Callee, Slot};
use super::{Cx, EnvId, Infer};

/// What of a step an expression may read or assign
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Touched {
    /// The next state
    next: bool,
    /// A state variable without a prime, which Init assigns
    state: bool,
}

impl Reached for Touched {
    fn join(&mut self, other: &Self) {
        self.next |= other.next;
        self.state |= other.state;
    }
}

/// Answers [`Touched`] for what the search evaluates
pub(super) struct Touches {
    /// The operators whose value startup kept, by [`OpId`]
    kept: Vec<bool>,
}

impl CallHost for Touches {
    type Fact = Touched;

    fn direct(&self, e: &Expr) -> Touched {
        Touched {
            next: matches!(
                e.kind,
                ExprKind::Primed(_)
                    | ExprKind::Prime(_)
                    | ExprKind::Unchanged(_)
                    | ExprKind::SquareAct(..)
                    | ExprKind::AngleAct(..)
                    | ExprKind::Compose(..)
            ),
            state: matches!(e.kind, ExprKind::Var(_)),
        }
    }

    /// An operator passed on counts where it is passed
    fn unknown(&self) -> Touched {
        Touched::default()
    }

    fn enters(&self, op: OpId) -> bool {
        !self.kept[op.index()]
    }

    fn lets(&self) -> LetDefinitions {
        LetDefinitions::Named
    }
}

/// What each definition of `input` may read or assign of a step
pub(super) fn touched<'a>(input: &'a CompilerInput<'_>) -> CallFacts<'a, Touches> {
    let kept = input.program.ops.iter().map(|(id, _)| kept(input, id));
    let kept = kept.collect();
    CallFacts::of(input.program.ops.as_slice(), Touches { kept })
}

impl<'a> Infer<'a, '_> {
    /// Whether the argument `e` must be read where it is used: it may read or assign a next state
    pub(super) fn reads_next(&self, e: &'a Expr, cx: Cx) -> bool {
        let found = self.touches(e, &[], cx.env, &RefCell::default());
        found.next || cx.init && found.state
    }

    /// What `e` touches, the names around it read in `env`. Each body `seen` holds is counted
    /// where it was met first
    fn touches(
        &self,
        e: &'a Expr,
        params: &[u32],
        env: EnvId,
        seen: &RefCell<HashSet<(ExprId, EnvId)>>,
    ) -> Touched {
        if !seen.borrow_mut().insert((e.id(), env)) {
            return Touched::default();
        }
        self.touched.expr_in(e, params, &|slot: LocalSlot| {
            let called = match self.lookup(env, slot) {
                Some((Slot::Lazy(scoped), _)) => {
                    return self.touches(scoped.expr, &[], scoped.env, seen);
                }
                Some((Slot::Let(d), at)) => Callee::Let(d, at),
                Some((Slot::Op(called), _)) => called,
                Some((Slot::Shape(_), _)) | None => return Touched::default(),
            };
            match called {
                Callee::Global(op) => *self.touched.op(op),
                Callee::Let(d, at) => self.touches(&d.body, &d.params, at, seen),
                Callee::Lambda(l, at) => {
                    self.touches(&l.body, &vec![0; l.params as usize], at, seen)
                }
            }
        })
    }
}
