//! Guards with several branches, whose continuation would otherwise be written once for each
//!
//! TLC walks a disjunction in an action as alternatives and goes on with the rest of the path
//! from each that holds. Where the guard only tests the state every one of them goes on alike,
//! so what matters is how many hold: one at most, or, for an ENABLED, whether any does

use std::collections::HashSet;
use std::rc::Rc;

use warpspec_abi::packed::{MULT_MAX, multiply_copies};
use warpspec_sema::hir::{Expr, ExprKind, OpId};

use super::action::{Cont, one_path};
use super::env::{Bound, Callable, Env, FrameId};
use super::{Halt, Mode, R, Spec, St};
use crate::pipeline::core_ir::{Action, CoreVal, Seek, action_needs_runtime, action_raises};

/// The number of unconditional paths, only when no statement, test or fault intervenes
fn copies(action: &Action) -> Option<i32> {
    match action {
        Action::Disabled => Some(0),
        Action::Found => Some(1),
        Action::Choose(xs) => xs.iter().try_fold(0i32, |n, x| n.checked_add(copies(x)?)),
        Action::Do(..)
        | Action::If { .. }
        | Action::ForEach { .. }
        | Action::Raise(_)
        | Action::Generate(_) => None,
    }
}

impl<'a> Spec<'a> {
    /// The factors of an effect-free universal guard proven to overflow the packed count
    pub(super) fn guard_factors(
        &mut self,
        body: &'a Expr,
        first: &Env<'a>,
        rest: &[Env<'a>],
        st: &St<'a>,
    ) -> R<Option<Vec<i32>>> {
        // ENABLED and fairness need one witness, not a packed successor count
        if rest.is_empty() || st.mode != Mode::Next || !self.only_tests(body, first) {
            return Ok(None);
        }
        // each member sees the earlier reads, but an ordinary unrolled walk
        // must start again with the argument uses from before the first member
        self.try_fold(|s| {
            let done = Rc::new(Cont::Passed(st.primed.iter().flatten().count()));
            let mut factors = Vec::new();
            for env in std::iter::once(first).chain(rest.iter().rev()) {
                let n = s.try_fold(|s| {
                    let paths = s.scoped(body, env, done.clone(), st.clone())?;
                    Ok(copies(&paths))
                });
                match n {
                    Ok(Some(1)) => {}
                    Ok(Some(n @ 2..)) => factors.push(n),
                    Err(h @ Halt::Halted(_)) => return Err(h),
                    Ok(_) | Err(Halt::Fails(_) | Halt::Decline(_)) => return Ok(None),
                }
            }
            // in-range products must keep their ordinary slots and expansion limit
            let product = factors
                .iter()
                .fold(1, |n, &f| multiply_copies(n, f.cast_unsigned()));
            Ok((product > MULT_MAX).then_some(factors))
        })
    }

    /// The truth of the guard `e`, tested once before the conjuncts of `k` where that is all
    /// the path from it needs, or none where the walk has to go on from each of its branches
    pub(super) fn guard_test(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        k: &Cont<'a>,
        st: &St<'a>,
    ) -> R<Option<CoreVal>> {
        let branches = matches!(
            e.kind,
            ExprKind::Or(_)
                | ExprKind::Implies(..)
                | ExprKind::If(..)
                | ExprKind::Case(..)
                | ExprKind::Quant(..)
        );
        // the end of a search is as short as the test of its witness
        let short = matches!(k, Cont::Found | Cont::Passed(_));
        if !branches
            || short
            || !st.mode.action()
            || self.branching.contains(&e.id())
            || !self.only_tests(e, env)
        {
            return Ok(None);
        }
        let mark = self.mark();
        let assigned = st.primed.iter().flatten().count();
        let done = Rc::new(Cont::Passed(assigned));
        match self.scoped(e, env, done, st.clone()) {
            Ok(search) if self.one_test(&search, st.mode) => {
                self.keep(mark);
                return Ok(Some(self.witness(Seek::Any, search)));
            }
            Err(h @ Halt::Halted(_)) => {
                self.forget(mark);
                return Err(h);
            }
            Ok(_) | Err(Halt::Fails(_) | Halt::Decline(_)) => {}
        }
        self.forget(mark);
        if self.branching.insert(e.id())
            && let Some(log) = &mut self.changes
        {
            log.branches.push(e.id());
        }
        Ok(None)
    }

    /// Whether the rest of a path runs as TLC runs it when it follows one test of whether
    /// `search` finds a witness
    fn one_test(&self, search: &Action, mode: Mode) -> bool {
        // past the first alternative that holds, TLC evaluates another only where the rest
        // failed after it, so an error in one shows only then
        ends(search) > 1
            && !action_needs_runtime(search)
            && (one_path(search) || mode == Mode::Witness && !action_raises(search))
    }

    /// Whether `e` reads no part of a successor, so it assigns no variable: false also where
    /// what a name stands for is not followed
    fn only_tests(&self, e: &'a Expr, env: &Env<'a>) -> bool {
        let mut seen = Seen::default();
        self.unprimed(e, &mut seen) && self.unprimed_names(env, &mut seen)
    }

    /// A cached value and a fresh walk must give the same answer on every path.
    /// Init can bind an unprimed name, so this proof applies only to Next
    pub(super) fn repeatable_guard(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<bool> {
        let mut seen = Seen {
            check: Check::Single,
            ..Seen::default()
        };
        if st.mode != Mode::Next
            || !self.unprimed(e, &mut seen)
            || !self.unprimed_names(env, &mut seen)
        {
            return Ok(false);
        }
        if matches!(seen.check, Check::Universal) {
            // a universal action visits the tail in reverse order. A fault can
            // then precede a false test that would have hidden it as a value
            let current = St {
                mode: Mode::Next,
                primed: vec![None; st.primed.len()],
            };
            let walk = self.trial(|s| s.scoped(e, env, Rc::new(Cont::Passed(0)), current))?;
            let value = self
                .trial(|s| s.region(|s| s.truth(e, env, st, "an action").map(|_| Action::Found)))?;
            return Ok([walk, value]
                .iter()
                .all(|a| !action_raises(a) && !action_needs_runtime(a)));
        }
        Ok(true)
    }

    fn unprimed(&self, e: &'a Expr, seen: &mut Seen) -> bool {
        if !matches!(seen.check, Check::Unprimed) {
            // the level stands while a successor is built, and so does a register nothing writes
            let effects = self.facts.effects.at(e.id());
            if effects.any()
                && (!effects.only_reads() || self.facts.effects.reached().writes_registers)
            {
                return false;
            }
            match e.kind {
                ExprKind::Or(_) | ExprKind::Quant(false, ..) => return false,
                ExprKind::Quant(true, ..) => seen.check = Check::Universal,
                _ => {}
            }
        }
        let op = |op: OpId, seen: &mut Seen| {
            !seen.ops.insert(op)
                || (self.input.program.ops.get(op)).is_some_and(|op| self.unprimed(&op.body, seen))
        };
        match &e.kind {
            ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => return false,
            ExprKind::Call(id, _) if !op(*id, seen) => return false,
            ExprKind::OpRef(id) if !op(*id, seen) => return false,
            _ => {}
        }
        let mut plain = true;
        e.each_child(&mut |x| plain = plain && self.unprimed(x, seen));
        plain
    }

    /// Whether no name `env` holds stands for a part of a successor
    fn unprimed_names(&self, env: &Env<'a>, seen: &mut Seen) -> bool {
        let mut at = env.as_ref();
        while let Some(frame) = at {
            if let Some(id) = frame.id()
                && !seen.frames.insert(id)
            {
                return true;
            }
            for slot in &frame.slots {
                let plain = match slot {
                    // a value was read before, by the conjunct that bound the name
                    Bound::Val(_) => true,
                    Bound::Held(_) => false,
                    Bound::Lazy(scoped) => {
                        self.unprimed(scoped.expr, seen) && self.unprimed_names(&scoped.env, seen)
                    }
                    Bound::Let(def) => self.unprimed(&def.body, seen),
                    Bound::Op(Callable::Global(id)) => {
                        !seen.ops.insert(*id)
                            || (self.input.program.ops.get(*id))
                                .is_some_and(|op| self.unprimed(&op.body, seen))
                    }
                    Bound::Op(Callable::Lambda(l, lenv)) => {
                        self.unprimed(&l.body, seen) && self.unprimed_names(lenv, seen)
                    }
                    Bound::Op(Callable::Let(def, denv)) => {
                        self.unprimed(&def.body, seen) && self.unprimed_names(denv, seen)
                    }
                };
                if !plain {
                    return false;
                }
            }
            at = frame.next.as_ref();
        }
        true
    }
}

/// What a guard walk has left to prove
#[derive(Default)]
enum Check {
    #[default]
    Unprimed,
    Single,
    Universal,
}

/// The operators and frames one walk has followed
#[derive(Default)]
struct Seen {
    check: Check,
    ops: HashSet<OpId>,
    frames: HashSet<FrameId>,
}

/// How many places of `a` go on with the rest of the path
fn ends(a: &Action) -> usize {
    match a {
        Action::Disabled | Action::Raise(_) | Action::Generate(_) => 0,
        Action::Found => 1,
        Action::Do(_, rest) => ends(rest),
        Action::If { then, els, .. } => ends(then).saturating_add(ends(els)),
        Action::Choose(xs) => xs.iter().map(ends).fold(0, usize::saturating_add),
        Action::ForEach { body, .. } => ends(body),
    }
}
