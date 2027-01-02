//! The value a lazy argument or LET definition keeps, and the cycles its closures form

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::{Rc, Weak};

use warpspec_sema::hir::{Bind, Expr, LetDef};

use crate::diagnostic::ValueSource;
use crate::eval::Machine;
use crate::eval::context::{Control, Ctx, St};
use crate::eval::env::{Binding, Closure, Env, Frame, LetFrom};
use crate::eval::lazy::{Callable, FunctionObject};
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
    SelfFrame(Weak<Frame<'p>>),
    Env(Env<'p>),
}

/// Cached entry inside [`Memo`]: either a materialized [`Value`] or a lazy function closure
/// whose direct back-reference to its owning `LET` frame is replaced by [`CachedEnv::SelfFrame`]
#[derive(Clone)]
pub(super) enum Cached<'p> {
    Val(Value, ValueSource),
    /// The value of a use that builds a function constructor at once
    Built(Value),
    Lambda {
        binds: &'p [Bind],
        sets: Vec<Value>,
        body: &'p Expr,
        env: CachedEnv<'p>,
        state: EntryState,
        object: FunctionObject,
    },
}

impl<'p> Cached<'p> {
    fn from_callable(cx: &Ctx, c: &Callable<'p>, owner: Option<&Rc<Frame<'p>>>) -> Self {
        match c {
            Callable::Val(v, at) => Cached::Val(v.clone(), *at),
            Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state,
                object,
            } => {
                let cached_env = match (env, owner) {
                    (Some(f), Some(o)) if Rc::ptr_eq(f, o) => {
                        CachedEnv::SelfFrame(Rc::downgrade(o))
                    }
                    _ => CachedEnv::Env(env.clone()),
                };
                Cached::Lambda {
                    binds,
                    sets: sets.clone(),
                    body,
                    env: cached_env,
                    state: state.kept_from(cx),
                    object: object.clone(),
                }
            }
        }
    }

    fn into_callable(self, owner: Option<&Rc<Frame<'p>>>) -> Callable<'p> {
        match self {
            Cached::Val(v, at) => Callable::Val(v, at),
            Cached::Built(v) => Callable::Val(v, ValueSource::Unknown),
            Cached::Lambda {
                binds,
                sets,
                body,
                env,
                state,
                object,
            } => {
                let env = match env {
                    CachedEnv::SelfFrame(frame) => owner.cloned().or_else(|| frame.upgrade()),
                    CachedEnv::Env(e) => e,
                };
                Callable::Lambda {
                    binds,
                    sets,
                    body,
                    env,
                    state,
                    object,
                }
            }
        }
    }
}

/// Every strong reference from a frame to another frame.
fn references<'p>(frame: &Frame<'p>, mut visit: impl FnMut(&Rc<Frame<'p>>)) {
    if let Some(next) = &frame.next {
        visit(next);
    }
    for slot in &frame.slots {
        match slot {
            Binding::Thunk(_, Some(env))
            | Binding::Arg(_, Some(env), _)
            | Binding::Op(Closure::Lambda(_, Some(env)) | Closure::Let(_, env)) => visit(env),
            _ => {}
        }
        if let Binding::Let(_, _, memo) | Binding::Arg(_, _, memo) = slot
            && let Some(Kept {
                value:
                    Cached::Lambda {
                        env: CachedEnv::Env(Some(env)),
                        ..
                    },
                ..
            }) = memo.0.borrow().as_ref()
        {
            visit(env);
        }
    }
}

fn frame_reaches<'p>(start: &Rc<Frame<'p>>, target: &Rc<Frame<'p>>) -> bool {
    let mut pending = vec![start.clone()];
    let mut visited = HashSet::new();
    while let Some(frame) = pending.pop() {
        if Rc::ptr_eq(&frame, target) {
            return true;
        }
        if visited.insert(Rc::as_ptr(&frame)) {
            references(&frame, |child| pending.push(child.clone()));
        }
    }
    false
}

/// At a lazy evaluation boundary, subtract internal references from each candidate's
/// strong count. References from the stack, the arenas and other environments are
/// roots. An unused cycle can then release its caches without disturbing a live memo.
fn collect_cycles<'p>(candidates: &mut Vec<Weak<Frame<'p>>>) {
    if candidates.is_empty() {
        return;
    }
    let mut frames = Vec::new();
    let mut indices = HashMap::new();
    let mut incoming = Vec::new();
    let mut add = |frame: &Rc<Frame<'p>>| {
        *indices.entry(Rc::as_ptr(frame)).or_insert_with(|| {
            let index = frames.len();
            frames.push(frame.clone());
            incoming.push(0);
            index
        })
    };
    for frame in candidates.iter().filter_map(Weak::upgrade) {
        add(&frame);
    }

    let mut at = 0;
    while at < frames.len() {
        let frame = frames[at].clone();
        references(&frame, |child| {
            let index = *indices.entry(Rc::as_ptr(child)).or_insert_with(|| {
                let index = frames.len();
                frames.push(child.clone());
                incoming.push(0);
                index
            });
            incoming[index] += 1;
        });
        at += 1;
    }
    let mut live = vec![false; frames.len()];
    let mut roots: Vec<_> = frames
        .iter()
        .enumerate()
        .filter_map(|(i, f)| (Rc::strong_count(f) > incoming[i] + 1).then_some(i))
        .collect();
    while let Some(i) = roots.pop() {
        if !std::mem::replace(&mut live[i], true) {
            references(&frames[i], |child| roots.push(indices[&Rc::as_ptr(child)]));
        }
    }
    candidates.retain(|weak| indices.get(&weak.as_ptr()).is_some_and(|&i| live[i]));
    for (frame, live) in frames.iter().zip(live) {
        if !live {
            for slot in &frame.slots {
                if let Binding::Let(_, _, memo) | Binding::Arg(_, _, memo) = slot {
                    *memo.0.borrow_mut() = None;
                }
            }
        }
    }
}

pub(super) struct LazyScope<'a, 'p>(&'a Machine<'p>);

impl Drop for LazyScope<'_, '_> {
    fn drop(&mut self) {
        let next = self.0.lazy.depth.get() - 1;
        self.0.lazy.depth.set(next);
        if next == 0 {
            self.0.collect_memo_cycles();
        }
    }
}

/// The value (or lazy function closure) a lazy argument or LET definition keeps, as TLC's
/// `LazyValue` caches one. `EvalControl.semanticallyEquivalent` lets Init and Clear
/// share a value but distinguishes ENABLED and primed witness evaluation. Each
/// variable assigned when the value was computed must still hold the same value
pub(crate) struct Memo<'p>(
    pub(super) RefCell<Option<Kept<Cached<'p>>>>,
    Retention,
    Cell<SetUse>,
);

/// What the uses of a kept set have done to the order TLC holds its members in. Every use after
/// the first takes the set from the memo of a name it is read through, so a set none of whose
/// names passed on a second time is as its enumeration wrote it
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum SetUse {
    /// Nothing but the use that reads it now, where there is one
    Fresh,
    /// The last use only tested members, which sorts nothing (`SetEnumValue.member`), nor did any
    /// before it
    Tested,
    /// Another use may have sorted it
    Taken,
    /// A use sorted it
    Sorted,
}

impl Default for Memo<'_> {
    fn default() -> Self {
        Self::retaining(Retention::Shared)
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
    pub(crate) fn definition(from: LetFrom, d: &LetDef) -> Self {
        let retention = if from.in_tlc_context() {
            Retention::Shared
        } else if d.memo {
            Retention::Immutable
        } else {
            Retention::PerUse
        };
        Self::retaining(retention)
    }

    fn retaining(retention: Retention) -> Self {
        Self(RefCell::new(None), retention, Cell::new(SetUse::Fresh))
    }

    /// What the uses of the kept set have done to its order. TLC holds no value between the uses
    /// of a definition it walks, which this memo may
    pub(super) fn set_use(&self) -> SetUse {
        match self.1 {
            Retention::Shared => self.2.get(),
            Retention::Immutable | Retention::PerUse => SetUse::Taken,
        }
    }

    /// Notes that the use which just read the kept set did `uses` to it
    pub(super) fn used(&self, uses: SetUse) {
        self.2.set(self.2.get().max(uses));
    }

    /// Notes that another use reads the kept value
    fn taken(&self, m: &Machine<'p>) {
        if m.lazy.unobserved.get() {
            return;
        }
        self.2.set(match self.2.get() {
            SetUse::Tested => SetUse::Fresh,
            SetUse::Fresh | SetUse::Taken => SetUse::Taken,
            SetUse::Sorted => SetUse::Sorted,
        });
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
    pub(super) fn get(&self, cx: &Ctx, m: &Machine<'p>) -> Option<Value> {
        match self.kept(cx, m.budget(), None)? {
            Callable::Val(v, _) => {
                self.taken(m);
                Some(v)
            }
            Callable::Lambda { .. } => None,
        }
    }

    /// The kept value or lazy function closure for evaluating in `cx`, if one may be reused
    /// there, a closure as its holders find it now
    pub(super) fn get_callable(
        &self,
        cx: &Ctx,
        m: &Machine<'p>,
        owner: Option<&Rc<Frame<'p>>>,
    ) -> Option<Callable<'p>> {
        self.kept(cx, m.budget(), owner).map(|target| {
            self.taken(m);
            m.as_held(target)
        })
    }

    fn kept(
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
            .reuse(cx, |now, kept| value::still_holds(now, kept, budget))
            .map(|c| c.into_callable(owner))
    }

    /// [`Self::get_callable`] for the target of an application, under which TLC leaves a
    /// constructor unbuilt. TLC evaluates a walked definition again at each use, so a function
    /// an earlier use built says nothing of this one
    pub(super) fn target(
        &self,
        cx: &Ctx,
        m: &Machine<'p>,
        owner: &Rc<Frame<'p>>,
    ) -> Option<Callable<'p>> {
        let built_apart = matches!(self.1, Retention::Immutable)
            && matches!(
                self.0.borrow().as_ref(),
                Some(Kept {
                    value: Cached::Built(Value::Fun(..) | Value::Seq(..) | Value::Rec(..)),
                    ..
                })
            );
        if built_apart {
            return None;
        }
        self.get_callable(cx, m, Some(owner))
    }

    /// Keeps `v`, computed in `cx`, in place of any value kept before
    pub(super) fn put(&self, cx: &Ctx, v: &Value) {
        if cx.primed || !self.accepts(v) {
            return;
        }
        *self.0.borrow_mut() = Some(Kept::of(cx, &Cached::Built(v.clone())));
        self.2.set(SetUse::Fresh);
    }

    /// Keeps `c` (either a materialized value or a lazy function closure), computed in `cx`,
    /// in place of any value kept before. Records `owner` in `cyclic` whenever caching a
    /// lambda that refers back to this frame so the collector can release the cycle
    /// after its last external reference goes away.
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
        *self.0.borrow_mut() = Some(Kept::of(cx, &Cached::from_callable(cx, c, owner)));
        self.2.set(SetUse::Fresh);
    }
}

impl<'p> Machine<'p> {
    pub(super) fn collect_memo_cycles(&self) {
        collect_cycles(&mut self.lazy.cyclic_frames.borrow_mut());
    }

    pub(super) fn enter_lazy(&self) -> LazyScope<'_, 'p> {
        self.lazy.depth.set(self.lazy.depth.get() + 1);
        LazyScope(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::env::{LetFrom, let_frame};
    use warpspec_sema::evaluation::FunctionTarget;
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
    fn cached_lambda_releases_a_cycle_through_an_argument_memo() {
        let group = dummy_let_group();
        let body = Expr::new(ExprKind::Lit(Literal::Int(0)));
        let cyclic = RefCell::new(Vec::new());
        let (outer_weak, inner_weak) = {
            let outer = let_frame(&group, &None, LetFrom::Expression);
            let inner = crate::eval::push(&None, vec![Binding::Arg(&body, None, Memo::default())]);
            let outer = outer.as_ref().unwrap();
            let inner = inner.as_ref().unwrap();
            let Binding::Arg(_, _, arg) = &inner.slots[0] else {
                panic!("expected an argument memo");
            };
            arg.put_callable(
                &Ctx::CONSTANT,
                &Callable::Lambda {
                    binds: &[],
                    sets: Vec::new(),
                    body: &body,
                    env: Some(outer.clone()),
                    state: EntryState::Use,
                    object: FunctionObject::made(FunctionTarget::Reduce),
                },
                Some(inner),
                &cyclic,
            );
            assert!(cyclic.borrow().is_empty());
            let Binding::Let(_, _, memo) = &outer.slots[0] else {
                panic!("expected a LET memo");
            };
            let lambda = Callable::Lambda {
                binds: &[],
                sets: Vec::new(),
                body: &body,
                env: Some(inner.clone()),
                state: EntryState::Use,
                object: FunctionObject::made(FunctionTarget::Reduce),
            };

            memo.put_callable(&Ctx::CONSTANT, &lambda, Some(outer), &cyclic);
            assert_eq!(cyclic.borrow().len(), 1);
            collect_cycles(&mut cyclic.borrow_mut());
            assert!(matches!(
                memo.kept(&Ctx::CONSTANT, value::Budget::TLC32_TEST, Some(outer)),
                Some(Callable::Lambda { env: Some(ref env), .. }) if Rc::ptr_eq(env, inner)
            ));
            (Rc::downgrade(outer), Rc::downgrade(inner))
        };
        collect_cycles(&mut cyclic.borrow_mut());
        assert!(cyclic.borrow().is_empty());
        assert!(outer_weak.upgrade().is_none());
        assert!(inner_weak.upgrade().is_none());
    }

    #[test]
    fn memo_cached_lambda_breaks_direct_and_nested_rc_cycles() {
        let g_outer = dummy_let_group();
        let g_inner = dummy_let_group();
        let body = Expr::new(ExprKind::Lit(Literal::Int(0)));
        let cyclic = RefCell::new(Vec::new());

        let weak_direct = {
            let env = let_frame(&g_outer, &None, LetFrom::Expression);
            let frame = env.as_ref().expect("let frame");
            let Binding::Let(_, _, memo) = &frame.slots[0] else {
                panic!("expected a LET memo");
            };
            let lam = Callable::Lambda {
                binds: &[],
                sets: Vec::new(),
                body: &body,
                env: env.clone(),
                state: EntryState::Use,
                object: FunctionObject::made(FunctionTarget::Reduce),
            };
            memo.put_callable(&Ctx::CONSTANT, &lam, Some(frame), &cyclic);
            assert!(cyclic.borrow().is_empty());
            assert!(matches!(
                memo.kept(&Ctx::CONSTANT, value::Budget::TLC32_TEST, Some(frame)),
                Some(Callable::Lambda { env: Some(ref e), .. }) if Rc::ptr_eq(e, frame)
            ));
            Rc::downgrade(frame)
        };
        assert_eq!(weak_direct.strong_count(), 0);

        let (weak_outer, weak_inner) = {
            let outer = let_frame(&g_outer, &None, LetFrom::Expression);
            let inner = let_frame(&g_inner, &outer, LetFrom::Expression);
            let outer_frame = outer.as_ref().expect("outer frame");
            let inner_frame = inner.as_ref().expect("inner frame");
            let Binding::Let(_, _, memo) = &outer_frame.slots[0] else {
                panic!("expected a LET memo");
            };
            let lam = Callable::Lambda {
                binds: &[],
                sets: Vec::new(),
                body: &body,
                env: inner.clone(),
                state: EntryState::Use,
                object: FunctionObject::made(FunctionTarget::Reduce),
            };
            memo.put_callable(&Ctx::CONSTANT, &lam, Some(outer_frame), &cyclic);
            assert_eq!(cyclic.borrow().len(), 1);
            collect_cycles(&mut cyclic.borrow_mut());
            assert!(matches!(
                memo.kept(&Ctx::CONSTANT, value::Budget::TLC32_TEST, Some(outer_frame)),
                Some(Callable::Lambda { env: Some(ref e), .. }) if Rc::ptr_eq(e, inner_frame)
            ));
            (Rc::downgrade(outer_frame), Rc::downgrade(inner_frame))
        };
        collect_cycles(&mut cyclic.borrow_mut());
        assert!(cyclic.borrow().is_empty());
        assert_eq!(weak_outer.strong_count(), 0);
        assert_eq!(weak_inner.strong_count(), 0);
    }
}
