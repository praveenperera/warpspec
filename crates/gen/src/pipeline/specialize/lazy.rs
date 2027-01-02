//! Names whose evaluation has an effect, and when TLC evaluates one again
//!
//! TLC binds an operator argument and a LET definition to a `LazyValue`, which keeps the value its
//! first use computes, so an effect in it happens once however often the value is read. It keeps
//! nothing where it walks an action's LET, whose definitions it leaves out of its context, nor
//! under a prime. A walk of the name as an action uses a value already kept and keeps none itself
//!
//! Which use comes first is known here only where one dominates the others. Elsewhere Next writes
//! the effects again under the numbers of the earlier evaluation, as the runtime does each number
//! once for a state expanded, and the iterations of the loops between the name and its use share
//! them. A read that gives the same value again is repeated. Any other use is declined

use std::collections::{HashMap, HashSet};

use warpspec_sema::hir::{Expr, ExprId};

use super::entries::Evaluated;
use super::env::{Bound, Callable, Env, Frame, FrameId, Named, NamedKey, lookup};
use super::folds::free_slots;
use super::value::Demand;
use super::{FunctionTarget, Halt, Mode, R, Spec, St, unsupported};
use crate::pipeline::DeclineRule;
use crate::pipeline::analysis::EffectSummary;
use crate::pipeline::core_ir::{CoreVal, EffectPhase};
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
            // its entries run where they are applied
            Bound::Held(_) => EffectSummary {
                unknown_call: true,
                ..EffectSummary::default()
            },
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
        if anew(frame, st) {
            return evaluate(self, d);
        }
        let Some(id) = frame.id() else {
            return unsupported(
                DeclineRule::EffectPlacement,
                "a name with effects in a frame the walk does not follow",
            );
        };
        let name = (id, idx);
        // an assignment lists the set as it is written, and an application may keep the function
        // unbuilt, which a kept value tells neither of
        let whole = self.target != FunctionTarget::KeepLazy
            && !matches!(d, Demand::Assignment | Demand::Injectivity(_));
        if whole && let Some(kept) = self.kept_name(name, st) {
            return self.demanded(kept, d, None);
        }
        let Some(next) = self.next_evaluation(name, frame.loops, effects, st) else {
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: "a name with effects TLC may have evaluated before".into(),
            }));
        };
        if !whole {
            return self.as_evaluation(name, next, st, |s| evaluate(s, d));
        }
        let asked = match d {
            Demand::Listed => Demand::Listed,
            Demand::Value
            | Demand::Assignment
            | Demand::Truth(_)
            | Demand::Invariant
            | Demand::Injectivity(_) => Demand::Value,
        };
        let (result, reads) =
            self.track_primed_reads(|s| s.as_evaluation(name, next, st, |s| evaluate(s, asked)));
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

    /// Whether walking the arms of the name `idx` of `frame` does its effects where TLC does,
    /// in the one evaluation TLC does of it
    pub(super) fn evaluates_here(&self, (frame, idx): (&Frame<'a>, u32), st: &St<'a>) -> bool {
        if anew(frame, st) {
            return true;
        }
        // no walk entered an untracked frame yet, so none evaluated a name in it
        let Some(id) = frame.id() else {
            return true;
        };
        let name = (id, idx);
        self.frames.loops == frame.loops
            && self.evaluations.of(name).is_empty()
            && self.kept_name(name, st).is_none()
    }

    /// Notes the evaluation of the name `idx` of `frame` the walk of its arms starts. Nothing
    /// numbers its effects, so a later use TLC has the value for is declined
    pub(super) fn enter_evaluation(&mut self, (frame, idx): (&Frame<'a>, u32), st: &St<'a>) {
        if let Some(id) = frame.id()
            && !anew(frame, st)
        {
            let evaluation = self.evaluation(st, 0, None);
            self.evaluations.push((id, idx), evaluation);
        }
    }

    fn evaluation(&self, st: &St<'a>, sharing: u64, numbers: Option<Numbers>) -> Evaluation {
        Evaluation {
            mode: st.mode,
            primed: (st.primed.iter())
                .map(|a| a.as_ref().map(|a| a.value.clone()))
                .collect(),
            composed: self.intermediate.is_some(),
            source: self.level_source(),
            loops: self.frames.loops,
            sharing,
            numbers,
            register_writes: self.register_writes,
        }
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

    /// How to evaluate `name`, bound inside `bound` loops, so that its effects happen where TLC
    /// has no value for it, which a run alone may tell. None where no numbering of them does
    fn next_evaluation(
        &self,
        name: NameId,
        bound: u32,
        effects: EffectSummary,
        st: &St<'a>,
    ) -> Option<Next> {
        let now = self.frames.loops;
        let earlier = self.evaluations.of(name);
        let sharing = loops_between(bound, now)?;
        if (now == bound && earlier.is_empty())
            || self.reads_alike(earlier, effects, now > bound, st)
        {
            return Some(Next::Fresh { sharing: 0 });
        }
        // the runtime tells no effect outside Next from an earlier one
        let counted = self.phase == EffectPhase::Successor;
        if earlier
            .iter()
            .any(|e| !e.comparable(st, self.intermediate.is_some()))
        {
            return None;
        }
        let kept: Vec<Kept> = earlier.iter().map(|e| e.kept(st)).collect();
        if kept.contains(&Kept::Maybe) {
            return None;
        }
        let replaced = kept.iter().all(|k| *k == Kept::No);
        let mut inside = (st.primed.iter().flatten())
            .filter(|a| a.loops > bound)
            .peekable();
        if now > bound && inside.peek().is_some() {
            // the iteration before kept a value for another assignment
            let differs = now == bound + 1 && inside.any(|a| self.b.varies(&a.value, bound));
            return (replaced && differs).then_some(Next::Fresh { sharing: 0 });
        }
        if replaced {
            // one an iteration replaced would be missing in the next
            let alone = now == bound || (counted && earlier.iter().all(|e| e.loops <= bound));
            return alone.then_some(Next::Fresh { sharing });
        }
        let first = earlier.first()?;
        let same = (earlier.iter().zip(&kept))
            .all(|(e, k)| *k == Kept::Yes && e.numbers == first.numbers && e.shared_from(bound));
        let numbers = first.numbers.filter(|_| same && counted)?;
        Some(Next::Again { sharing, numbers })
    }

    /// Runs `f` as the evaluation `next` of `name`
    fn as_evaluation<T>(
        &mut self,
        name: NameId,
        next: Next,
        st: &St<'a>,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        let (sharing, again) = match next {
            Next::Fresh { sharing } => (sharing, None),
            Next::Again { sharing, numbers } => (sharing, Some(numbers)),
        };
        let before = self.b.last_effect();
        if let Some(numbers) = again {
            self.b.number_from(numbers.after);
        }
        let first = self.b.last_effect();
        let outer = self.sharing;
        self.sharing |= sharing;
        let result = f(self);
        self.sharing = outer;
        let numbers = Numbers {
            after: first,
            last: self.b.last_effect(),
        };
        if let Some(given) = again {
            // a composition walks its first action from the same number each time
            if before != given.after {
                self.b.number_from(before);
            }
            if result.is_ok() && numbers != given {
                return unsupported(
                    DeclineRule::EffectPlacement,
                    "a name with effects whose evaluations write different ones",
                );
            }
        }
        let numbers = result.is_ok().then_some(numbers);
        let evaluation = self.evaluation(st, sharing, numbers);
        self.evaluations.push(name, evaluation);
        result
    }

    /// Whether evaluating `name` here gives what every earlier evaluation in the walk of Next gave.
    /// TLC reads the value it kept in the state a composition's first action leads to, where that
    /// state is the one it started from
    pub(super) fn reads_as_before(
        &self,
        name: NameId,
        effects: EffectSummary,
        st: &St<'a>,
    ) -> bool {
        self.reads_alike(self.evaluations.of(name), effects, false, st)
    }

    /// Whether evaluating a name again gives the value TLC may have kept: it only reads, from a
    /// state of the same level, and no register changed since. Init's level depends on what
    /// evaluates it
    fn reads_alike(
        &self,
        earlier: &[Evaluation],
        effects: EffectSummary,
        in_loop: bool,
        st: &St<'a>,
    ) -> bool {
        let unchanged = (!in_loop || !self.facts.effects.reached().writes_registers)
            && (earlier.iter()).all(|e| {
                e.register_writes == self.register_writes && e.source == self.level_source()
            });
        unchanged && effects.only_reads() && st.mode != Mode::Init
    }

    /// The state an action starts from, in steps past the one Next expands
    fn level_source(&self) -> Option<u32> {
        self.action_levels.map(|levels| levels.source)
    }
}

/// Whether TLC keeps no value of a name in `frame` between its uses in `st`
fn anew(frame: &Frame<'_>, st: &St<'_>) -> bool {
    frame.evaluates_per_use() || matches!(st.mode, Mode::Primed | Mode::Post | Mode::WitnessPrime)
}

/// The evaluations of names with effects that may come before a point of the walk
#[derive(Clone, Default)]
pub(super) struct Evaluations(HashMap<NameId, Vec<Evaluation>>);

impl Evaluations {
    fn of(&self, name: NameId) -> &[Evaluation] {
        self.0.get(&name).map_or(&[], Vec::as_slice)
    }

    fn push(&mut self, name: NameId, evaluation: Evaluation) {
        let known = self.0.entry(name).or_default();
        if !known.contains(&evaluation) {
            known.push(evaluation);
        }
    }

    /// Adds those of a path that ends where this one does
    pub(super) fn join(&mut self, other: Self) {
        for (name, evaluations) in other.0 {
            for evaluation in evaluations {
                self.push(name, evaluation);
            }
        }
    }
}

/// An evaluation of a name that TLC may have kept the value of
#[derive(Clone, PartialEq, Eq)]
struct Evaluation {
    mode: Mode,
    /// What the successor's variables held
    primed: Vec<Option<CoreVal>>,
    /// Whether it read the state a composition's first action leads to
    composed: bool,
    /// The level it read, as [`Spec::level_source`] gives it
    source: Option<u32>,
    /// How many run-time loops were around it
    loops: u32,
    /// Those whose iterations shared its effects
    sharing: u64,
    /// The numbers of its effects, none where it always raises
    numbers: Option<Numbers>,
    /// How many register writes the walk had written by its end
    register_writes: u32,
}

/// Whether TLC reads the value an evaluation kept rather than evaluating the name again
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kept {
    Yes,
    No,
    Maybe,
}

impl Evaluation {
    /// Whether the states it read can be compared with `st`
    fn comparable(&self, st: &St<'_>, composed: bool) -> bool {
        self.mode == st.mode && !self.composed && !composed
    }

    /// TLC compares each variable the evaluation found assigned with its value now
    fn kept(&self, st: &St<'_>) -> Kept {
        let mut kept = Kept::Yes;
        for (then, now) in self.primed.iter().zip(&st.primed) {
            match (then, now.as_ref().map(|a| &a.value)) {
                (None, _) => {}
                (Some(_), None) => return Kept::No,
                (Some(then), Some(now)) if then == now => {}
                (Some(CoreVal::Static(_)), Some(CoreVal::Static(_))) => return Kept::No,
                (Some(_), Some(_)) => kept = Kept::Maybe,
            }
        }
        kept
    }

    /// Whether the iterations of every loop around it past the first `bound` shared its effects
    fn shared_from(&self, bound: u32) -> bool {
        loops_between(bound, self.loops.max(bound)) == Some(self.sharing)
    }
}

/// The numbers of the effects an evaluation writes: those past `after`, to `last`
#[derive(Clone, Copy, PartialEq, Eq)]
struct Numbers {
    after: u64,
    last: u64,
}

/// How a name is evaluated at a use
enum Next {
    /// With effects of its own, which the loops in `sharing` do once
    Fresh { sharing: u64 },
    /// With the effects of an earlier evaluation, which happen only where that one did not run
    Again { sharing: u64, numbers: Numbers },
}

/// The loops from place `first` to before `end`, as [`crate::pipeline::core_ir::Loops`] holds them
fn loops_between(first: u32, end: u32) -> Option<u64> {
    let below = |n: u32| match n {
        0..64 => Some((1u64 << n) - 1),
        _ => None,
    };
    Some(below(end)? & !below(first)?)
}
