//! Names whose evaluation has an effect, and when TLC evaluates one again
//!
//! TLC binds an operator argument and a LET definition to a `LazyValue`, which keeps the value its
//! first use computes, so an effect in it happens once however often the value is read. It keeps
//! nothing where it walks an action's LET, whose definitions it leaves out of its context, nor
//! under a prime. A walk of the name as an action uses a value already kept and keeps none itself
//!
//! Which use comes first is known here only where one dominates the others. Elsewhere a read that
//! gives the same value again is repeated, and any other effect is declined

use std::collections::HashSet;

use warpspec_sema::hir::{Expr, ExprId};

use super::entries::Evaluated;
use super::env::{Bound, Callable, Env, Frame, FrameId, Named, NamedKey, lookup};
use super::folds::free_slots;
use super::value::Demand;
use super::{FunctionTarget, Halt, Mode, R, Spec, St, unsupported};
use crate::pipeline::analysis::EffectSummary;
use crate::pipeline::types::DeclineReason;

/// A name: the frame that binds it and its place there
pub(super) type NameId = (FrameId, u32);

impl<'a> Spec<'a> {
    /// What evaluating `e` may do, with what the names it reads in `env` stand for
    pub(super) fn effects_of(&self, e: &Expr, env: &Env<'a>) -> EffectSummary {
        self.effects_under(e, 0, env)
    }

    /// [`Self::effects_of`] for an `e` inside `frames` more frames of values than `env` has
    pub(super) fn effects_under(&self, e: &Expr, frames: u32, env: &Env<'a>) -> EffectSummary {
        if !self.facts.effects.reached().any() {
            return EffectSummary::default();
        }
        self.effects_from(e, frames, env, &mut HashSet::new())
    }

    /// What reading a name bound to `bound` in the innermost frame of `at` may do
    pub(super) fn effects_bound(&self, bound: &Bound<'a>, at: &Env<'a>) -> EffectSummary {
        if !self.facts.effects.reached().any() {
            return EffectSummary::default();
        }
        self.bound_effects(bound, at, &mut HashSet::new())
    }

    fn effects_from(
        &self,
        e: &Expr,
        frames: u32,
        env: &Env<'a>,
        seen: &mut HashSet<(ExprId, Option<FrameId>)>,
    ) -> EffectSummary {
        let mut out = self.facts.effects.at(e.id());
        if !seen.insert((e.id(), env.as_ref().and_then(|f| f.id()))) {
            return out;
        }
        let mut slots = Vec::new();
        free_slots(e, frames, &mut slots);
        for slot in slots {
            if let Some((bound, at)) = lookup(env, slot) {
                out = out.and(self.bound_effects(&bound, &at, seen));
            }
        }
        out
    }

    fn bound_effects(
        &self,
        bound: &Bound<'a>,
        at: &Env<'a>,
        seen: &mut HashSet<(ExprId, Option<FrameId>)>,
    ) -> EffectSummary {
        match bound {
            Bound::Val(_) => EffectSummary::default(),
            Bound::Lazy(arg) => self.effects_from(arg.expr, 0, &arg.env, seen),
            Bound::Let(def) => {
                self.effects_from(&def.body, u32::from(!def.params.is_empty()), at, seen)
            }
            Bound::Op(Callable::Global(op)) => self.facts.effects.op(*op),
            Bound::Op(Callable::Lambda(l, env)) => self.effects_from(&l.body, 1, env, seen),
            Bound::Op(Callable::Let(def, env)) => {
                self.effects_from(&def.body, u32::from(!def.params.is_empty()), env, seen)
            }
        }
    }

    /// The value of the name `idx` of `frame`, bound to `expr` written in `env`, whose evaluation
    /// does `effects`
    pub(super) fn effectful_name(
        &mut self,
        (frame, idx): (&Frame<'a>, u32),
        (expr, env): (&'a Expr, &Env<'a>),
        effects: EffectSummary,
        st: &St<'a>,
        d: Demand,
    ) -> R<Evaluated> {
        let evaluate = |s: &mut Self, d| s.unfold(|s| s.evaluated(expr, env, st, d));
        if frame.evaluates_per_use()
            || matches!(st.mode, Mode::Primed | Mode::Post | Mode::WitnessPrime)
        {
            return evaluate(self, d);
        }
        let Some(id) = frame.id() else {
            return unsupported("a name with effects in a frame the walk does not follow");
        };
        let name = (id, idx);
        // an assignment lists the set as it is written, and an application may keep the function
        // unbuilt, which a kept value tells neither of
        let whole = self.target != FunctionTarget::KeepLazy
            && !matches!(d, Demand::Assignment | Demand::Injectivity(_));
        if whole && let Some(kept) = self.kept_name(name, st) {
            return self.demanded(kept, d, None);
        }
        let in_loop = self.frames.loops > frame.loops;
        if (in_loop || self.evaluated.contains_key(&name))
            && !self.reads_alike(name, effects, in_loop, st)
        {
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: "a name with effects TLC may have evaluated before".into(),
            }));
        }
        self.evaluates(name);
        if !whole {
            return evaluate(self, d);
        }
        let (result, reads) = self.track_primed_reads(|s| evaluate(s, Demand::Value));
        let result = result?;
        let key = NamedKey {
            frame: id,
            idx,
            mode: st.mode,
            demand: Demand::Value,
            raising: self.raising,
            stage: self.stage,
            phase: self.phase,
            primed: reads.into_deps(st, self.changing),
        };
        if let Some(scope) = self.names.last_mut() {
            scope.push(Named {
                key,
                result: result.clone(),
            });
        }
        self.demanded(result, d, None)
    }

    /// The value TLC keeps for `name` wherever the walk stands. The states only grow along a
    /// path, so they hold what the evaluation read
    pub(super) fn kept_name(&self, (frame, idx): NameId, st: &St<'a>) -> Option<Evaluated> {
        self.names
            .iter()
            .rev()
            .flatten()
            .find(|n| {
                let key = &n.key;
                (key.frame, key.idx, key.mode, key.demand) == (frame, idx, st.mode, Demand::Value)
                    && (key.stage, key.phase) == (self.stage, self.phase)
            })
            .map(|n| n.result.clone())
    }

    /// Whether evaluating `name` again gives the value TLC may have kept: it only reads, and no
    /// register changed since. Init's level depends on what evaluates it
    fn reads_alike(
        &self,
        name: NameId,
        effects: EffectSummary,
        in_loop: bool,
        st: &St<'a>,
    ) -> bool {
        let unchanged = if in_loop {
            !self.facts.effects.reached().writes_registers
        } else {
            self.evaluated.get(&name) == Some(&self.register_writes)
        };
        unchanged && effects.only_reads() && st.mode != Mode::Init
    }

    /// Notes that a path evaluates `name` from here
    fn evaluates(&mut self, name: NameId) {
        let previous = self.evaluated.insert(name, self.register_writes);
        if let Some(changes) = &mut self.changes {
            changes.evaluated.push((name, previous));
        }
    }
}
