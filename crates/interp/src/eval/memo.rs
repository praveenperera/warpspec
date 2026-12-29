//! The value a lazy argument or LET definition keeps, and the cycles its closures form

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use warpspec_sema::hir::{Bind, Expr, LetDef};

use crate::diagnostic::ValueSource;
use crate::eval::Machine;
use crate::eval::context::{Control, Ctx, St};
use crate::eval::env::{Binding, Env, Frame, LetFrom};
use crate::eval::lazy::{ArgumentWalk, Callable};
use crate::eval::recursion::EntryState;
use crate::value::{self, Value};

/// TLC supplies a LazyValue for expression and ENABLED definitions and
/// operator arguments. A walked definition can only reuse a plain result.
#[derive(Clone, Copy)]
enum Retention {
    Shared,
    Immutable,
    PerUse,
}

/// Environment stored inside a [`Memo`]'s cached lambda: [`CachedEnv::SelfFrame`] avoids
/// storing a strong `Rc` back to the owning `LET` frame (breaking the direct `Rc` cycle)
#[derive(Clone)]
pub(super) enum CachedEnv<'p> {
    SelfFrame,
    Env(Env<'p>),
}

/// Cached entry inside [`Memo`]: either a materialized [`Value`] or a lazy function closure
/// whose direct back-reference to its owning `LET` frame is replaced by [`CachedEnv::SelfFrame`]
#[derive(Clone)]
pub(super) enum Cached<'p> {
    Val(Value, ValueSource),
    Lambda {
        binds: &'p [Bind],
        sets: Vec<Value>,
        body: &'p Expr,
        env: CachedEnv<'p>,
        walk: ArgumentWalk,
        state: EntryState,
    },
}

impl<'p> Cached<'p> {
    fn from_callable(c: &Callable<'p>, owner: Option<&Rc<Frame<'p>>>) -> Self {
        match c {
            Callable::Val(v, at) => Cached::Val(v.clone(), *at),
            Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state,
                walk,
            } => {
                let cached_env = match (env, owner) {
                    (Some(f), Some(o)) if Rc::ptr_eq(f, o) => CachedEnv::SelfFrame,
                    _ => CachedEnv::Env(env.clone()),
                };
                Cached::Lambda {
                    binds,
                    sets: sets.clone(),
                    body,
                    env: cached_env,
                    walk: walk.clone(),
                    state: *state,
                }
            }
        }
    }

    fn into_callable(self, owner: Option<&Rc<Frame<'p>>>) -> Callable<'p> {
        match self {
            Cached::Val(v, at) => Callable::Val(v, at),
            Cached::Lambda {
                binds,
                sets,
                body,
                env,
                state,
                walk,
            } => {
                let env = match env {
                    CachedEnv::SelfFrame => owner.cloned(),
                    CachedEnv::Env(e) => e,
                };
                Callable::Lambda {
                    binds,
                    sets,
                    body,
                    env,
                    state,
                    walk,
                }
            }
        }
    }
}

/// Whether `target` appears anywhere in `start`'s parent chain (including `start` itself)
fn frame_reaches<'p>(start: &Rc<Frame<'p>>, target: &Rc<Frame<'p>>) -> bool {
    let mut cur = Some(start);
    while let Some(f) = cur {
        if Rc::ptr_eq(f, target) {
            return true;
        }
        cur = f.next.as_ref();
    }
    false
}

/// Breaks any strict-descendant `Cached::Lambda` `Rc` cycles recorded during a lazy `App` or
/// `DOMAIN` evaluation once the outermost lazy evaluation unwinds back to a materialized [`Value`].
/// Preserves all caches (including `SelfFrame` and nested `LET` lambdas) while any returned
/// closure is still live on the evaluation stack.
pub(super) struct LazyScope<'a, 'p>(&'a Machine<'p>);

pub(super) fn clear_frame_cyclic_lambdas(env: &Env<'_>) {
    if let Some(frame) = env {
        for slot in &frame.slots {
            if let Binding::Let(_, _, memo) = slot {
                memo.clear_cyclic_lambda(frame);
            }
        }
    }
}

impl Drop for LazyScope<'_, '_> {
    fn drop(&mut self) {
        let next = self.0.lazy.depth.get() - 1;
        self.0.lazy.depth.set(next);
        if next == 0 {
            let frames = std::mem::take(&mut *self.0.lazy.cyclic_frames.borrow_mut());
            for weak in frames {
                if let Some(frame) = weak.upgrade() {
                    clear_frame_cyclic_lambdas(&Some(frame));
                }
            }
        }
    }
}

/// The value (or lazy function closure) a lazy argument or LET definition keeps, as TLC's
/// `LazyValue` caches one. `EvalControl.semanticallyEquivalent` lets Init and Clear
/// share a value but distinguishes ENABLED and primed witness evaluation. Each
/// variable assigned when the value was computed must still hold the same value
pub(crate) struct Memo<'p>(pub(super) RefCell<Option<Kept<Cached<'p>>>>, Retention);

impl Default for Memo<'_> {
    fn default() -> Self {
        Memo(RefCell::new(None), Retention::Shared)
    }
}

pub(super) struct Kept<T> {
    pub(super) value: T,
    control: Control,
    /// The variables of the current state, then of the next, `None` where unassigned, as TLC
    /// copies both states into a `LazyValue`'s cache; one allocation, as a value is kept at
    /// every first use of an argument
    pub(super) seen: Vec<Option<Value>>,
    /// Where the next state's variables start in `seen`
    split: usize,
}

/// Appends the variables `st` assigns, `None` where it assigns none
pub(super) fn snapshot(st: St<'_>, out: &mut Vec<Option<Value>>) {
    match st {
        St::None => {}
        St::Full(s) => out.extend(s.iter().cloned().map(Some)),
        St::Partial(s) => out.extend_from_slice(s),
    }
}

/// Whether `st` assigns each variable `kept` assigns the same value, as TLC's
/// `TLCState.isSubset`: a pair TLC cannot compare is not the same
pub(super) fn within(
    kept: &[Option<Value>],
    st: St<'_>,
    same: impl Fn(&Value, &Value) -> bool,
) -> bool {
    for (i, k) in kept.iter().enumerate() {
        let Some(k) = k else { continue };
        let now = match st {
            St::None => None,
            St::Full(s) => s.get(i),
            St::Partial(s) => s.get(i).and_then(Option::as_ref),
        };
        if !now.is_some_and(|now| same(now, k)) {
            return false;
        }
    }
    true
}

/// How many variables `st` holds a slot for
fn width(st: St<'_>) -> usize {
    match st {
        St::None => 0,
        St::Full(s) => s.len(),
        St::Partial(s) => s.len(),
    }
}

impl<T: Clone> Kept<T> {
    /// `v`, computed in `cx`, with the states and control it was computed under
    pub(super) fn of(cx: &Ctx, v: &T) -> Self {
        let mut seen = Vec::with_capacity(width(cx.cur) + width(cx.next));
        snapshot(cx.cur, &mut seen);
        let split = seen.len();
        snapshot(cx.next, &mut seen);
        Kept {
            value: v.clone(),
            control: cx.control,
            seen,
            split,
        }
    }

    /// Reuse the value when both states extend the saved assignments and the
    /// controls are cache-equivalent, including reuse between Init and Clear
    pub(super) fn reuse(&self, cx: &Ctx, same: impl Fn(&Value, &Value) -> bool) -> Option<T> {
        let (cur, next) = self.seen.split_at(self.split);
        (self.control.cache_equivalent(cx.control)
            && within(cur, cx.cur, &same)
            && within(next, cx.next, same))
        .then(|| self.value.clone())
    }
}

impl<'p> Memo<'p> {
    pub(super) fn definition(from: LetFrom, d: &LetDef) -> Self {
        let retention = if from.in_tlc_context() {
            Retention::Shared
        } else if d.memo {
            Retention::Immutable
        } else {
            Retention::PerUse
        };
        Memo(RefCell::new(None), retention)
    }

    /// A walked argument captures the partial state. Reusing it as a value
    /// after assignment would evaluate its body on the wrong state.
    pub(super) fn argument(
        &self,
        cx: &Ctx,
        budget: value::Budget<'_>,
    ) -> crate::error::R<Option<Callable<'p>>> {
        let cached = self.get_callable(cx, budget, None);
        if let Some(Callable::Lambda { walk, .. }) = &cached {
            walk.check()?;
        }
        Ok(cached)
    }

    pub(super) fn may_keep(&self) -> bool {
        !matches!(self.1, Retention::PerUse)
    }

    fn accepts(&self, v: &Value) -> bool {
        match self.1 {
            Retention::Shared => true,
            Retention::Immutable => value::can_reuse(v),
            Retention::PerUse => false,
        }
    }
    /// The materialized value kept for evaluating in `cx`, if one may be reused there. TLC
    /// evaluates a primed expression with no next state, where it never caches
    pub(super) fn get(&self, cx: &Ctx, budget: value::Budget<'_>) -> Option<Value> {
        match self.get_callable(cx, budget, None)? {
            Callable::Val(v, _) => Some(v),
            Callable::Lambda { .. } => None,
        }
    }

    /// The kept value or lazy function closure for evaluating in `cx`, if one may be reused there
    pub(super) fn get_callable(
        &self,
        cx: &Ctx,
        budget: value::Budget<'_>,
        owner: Option<&Rc<Frame<'p>>>,
    ) -> Option<Callable<'p>> {
        if cx.primed {
            return None;
        }
        self.0
            .borrow()
            .as_ref()?
            .reuse(cx, |a, b| value::same(a, b, budget))
            .map(|c| c.into_callable(owner))
    }

    /// Keeps `v`, computed in `cx`, in place of any value kept before
    pub(super) fn put(&self, cx: &Ctx, v: &Value) {
        if cx.primed || !self.accepts(v) {
            return;
        }
        *self.0.borrow_mut() = Some(Kept::of(cx, &Cached::Val(v.clone(), ValueSource::Unknown)));
    }

    /// Keeps `c` (either a materialized value or a lazy function closure), computed in `cx`,
    /// in place of any value kept before. Records `owner` in `cyclic` whenever caching a
    /// strict-descendant frame lambda that forms an indirect `Rc` cycle so [`LazyScope`] breaks
    /// the cycle once the enclosing lazy evaluation finishes.
    pub(super) fn put_callable(
        &self,
        cx: &Ctx,
        c: &Callable<'p>,
        owner: Option<&Rc<Frame<'p>>>,
        cyclic: &RefCell<Vec<Weak<Frame<'p>>>>,
    ) {
        let accepted = match c {
            Callable::Val(v, _) => self.accepts(v),
            Callable::Lambda { .. } => matches!(self.1, Retention::Shared),
        };
        if cx.primed || !accepted {
            return;
        }
        if let (Callable::Lambda { env: Some(f), .. }, Some(o)) = (c, owner)
            && !Rc::ptr_eq(f, o)
            && frame_reaches(f, o)
        {
            cyclic.borrow_mut().push(Rc::downgrade(o));
        }
        *self.0.borrow_mut() = Some(Kept::of(cx, &Cached::from_callable(c, owner)));
    }

    /// Breaks a cached lambda cycle without evicting memoized values used by escaped closures
    fn clear_cyclic_lambda(&self, owner: &Rc<Frame<'p>>) {
        let mut slot = self.0.borrow_mut();
        if let Some(Kept {
            value:
                Cached::Lambda {
                    env: CachedEnv::Env(Some(f)),
                    ..
                },
            ..
        }) = slot.as_ref()
            && frame_reaches(f, owner)
        {
            *slot = None;
        }
    }
}

impl<'p> Machine<'p> {
    pub(super) fn enter_lazy(&self) -> LazyScope<'_, 'p> {
        self.lazy.depth.set(self.lazy.depth.get() + 1);
        LazyScope(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::env::{LetFrom, let_frame};
    use warpspec_sema::hir::{Expr, ExprKind, LetDef, LetGroup, Literal};

    fn dummy_let_group() -> LetGroup {
        LetGroup {
            defs: vec![LetDef {
                name: "f".into(),
                literal_body: true,
                params: Vec::new(),
                body: Expr::new(ExprKind::Lit(Literal::Int(0))),
                memo: true,
                uses_cfg_replace: false,
                recursive: false,
                instance: Default::default(),
            }],
        }
    }

    #[test]
    fn memo_cached_lambda_breaks_direct_and_nested_rc_cycles() {
        let g_outer = dummy_let_group();
        let g_inner = dummy_let_group();
        let binds: Vec<Bind> = Vec::new();
        let body = Expr::new(ExprKind::Lit(Literal::Int(0)));
        let cyclic: RefCell<Vec<Weak<Frame<'_>>>> = RefCell::new(Vec::new());

        // 1. Direct self-frame cycle: Memo stores CachedEnv::SelfFrame (not recorded in cyclic),
        // stays intact across clear_cyclic_lambda, and drops with strong_count == 0.
        let weak_direct = {
            let env = let_frame(&g_outer, &None, LetFrom::Expression);
            let frame = env.as_ref().expect("let frame");
            if let Binding::Let(_, _, memo) = &frame.slots[0] {
                let lam = Callable::Lambda {
                    binds: &binds,
                    sets: Vec::new(),
                    body: &body,
                    env: env.clone(),
                    state: EntryState::Use,
                    walk: Default::default(),
                };
                memo.put_callable(&Ctx::CONSTANT, &lam, Some(frame), &cyclic);
                assert!(cyclic.borrow().is_empty());
                memo.clear_cyclic_lambda(frame);
                assert!(matches!(
                    memo.get_callable(&Ctx::CONSTANT, value::Budget::TLC32_TEST, Some(frame)),
                    Some(Callable::Lambda { env: Some(ref e), .. }) if Rc::ptr_eq(e, frame)
                ));
            }
            Rc::downgrade(frame)
        };
        assert_eq!(weak_direct.strong_count(), 0);

        // 2. Indirect nested-frame cycle: outer frame memo holds inner frame whose `next` points
        // back to outer frame; `put_callable` records outer in `cyclic`, stays cached while the
        // enclosing lazy evaluation is active, and draining `cyclic` breaks the cycle.
        let (weak_outer, weak_inner) = {
            let outer = let_frame(&g_outer, &None, LetFrom::Expression);
            let inner = let_frame(&g_inner, &outer, LetFrom::Expression);
            let outer_frame = outer.as_ref().expect("outer frame");
            let inner_frame = inner.as_ref().expect("inner frame");
            if let Binding::Let(_, _, memo) = &outer_frame.slots[0] {
                let lam = Callable::Lambda {
                    binds: &binds,
                    sets: Vec::new(),
                    body: &body,
                    env: inner.clone(),
                    state: EntryState::Use,
                    walk: Default::default(),
                };
                memo.put_callable(&Ctx::CONSTANT, &lam, Some(outer_frame), &cyclic);
                assert_eq!(cyclic.borrow().len(), 1);
                assert!(matches!(
                    memo.get_callable(&Ctx::CONSTANT, value::Budget::TLC32_TEST, Some(outer_frame)),
                    Some(Callable::Lambda { env: Some(ref e), .. }) if Rc::ptr_eq(e, inner_frame)
                ));
            }
            let w_outer = Rc::downgrade(outer_frame);
            let w_inner = Rc::downgrade(inner_frame);
            for weak in std::mem::take(&mut *cyclic.borrow_mut()) {
                if let Some(frame) = weak.upgrade() {
                    for slot in &frame.slots {
                        if let Binding::Let(_, _, memo) = slot {
                            memo.clear_cyclic_lambda(&frame);
                        }
                    }
                }
            }
            (w_outer, w_inner)
        };
        assert_eq!(weak_outer.strong_count(), 0);
        assert_eq!(weak_inner.strong_count(), 0);
    }
}
