//! The value of one atom of the temporal checks on a state or a step, or how it failed

use std::rc::Rc;

use crate::action::witnesses_changed;
use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Ctx, Deferral, Env, Frame, Machine, Memo, St};
use crate::live::formula::{Atom, AtomKind, Plan};
use crate::value::{self, Value};
use warpspec_sema::hir::Expr;
use warpspec_tableau::tlc_schedule::{ActionCheck, Read};

/// How a liveness atom failed to give a Boolean, which decides whether TLC's retry of its
/// liveness step under `CallStackTool` finds a call stack (`Worker.doNextCheckLiveness`)
#[derive(Clone, Debug)]
pub(crate) enum AtomFault {
    /// Evaluating it raised, inside the evaluator, which leaves a call stack
    Raised(Fault),
    /// TLC raised it once evaluation returned, leaving none: a predicate or `<<A>>_v`'s A
    /// whose value is not a Boolean (`LNStateAST.eval`, `LNAction.eval`), or `<<A>>_v`'s two
    /// values of v that cannot be compared. `[A]_v` is one action to TLC, `A \/ UNCHANGED
    /// v`, so all of its errors are raised inside the evaluator
    AfterEval(Fault),
    /// As [`Self::AfterEval`], where v's two values cannot be compared
    Incomparable(Fault),
}

impl AtomFault {
    /// The fault, whichever way the atom failed
    pub fn fault(&self) -> &Fault {
        match self {
            Self::Raised(f) | Self::AfterEval(f) | Self::Incomparable(f) => f,
        }
    }
}

/// An atom's evaluation, with no effect allowed and any error the interpreter's refusal
pub(super) fn guarded<T>(m: &Machine<'_>, a: &Atom<'_>, f: impl FnOnce() -> R<T>) -> R<T> {
    let _deferred = m.defer_as(Deferral::Liveness);
    f().map_err(|e| {
        if matches!(e, Fault::Internal(_)) {
            return e;
        }
        Fault::unsupported(format!(
            "an error evaluating the liveness atom {}, which TLC words its own way: {}",
            a.label,
            e.message()
        ))
    })
}

/// The value of state atom `a` on `s`
pub(crate) fn eval_state<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> R<bool> {
    guarded(m, a, || eval_state_body(m, a, s))
}

/// The value of state atom `a` on `s`, preserving the underlying evaluation fault (for
/// conformance checking, which distinguishes ordinary property evaluation errors from
/// interpreter refusals) while still deferring side effects.
pub(crate) fn eval_state_raw<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> R<bool> {
    let _deferred = m.defer_as(Deferral::Liveness);
    eval_state_body(m, a, s)
}

pub(super) fn eval_state_body<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> R<bool> {
    state_atom(m, a, s).map_err(|f| f.fault().clone())
}

/// The value of state atom `a` on `s`, or how it failed
pub(in crate::live) fn state_atom<'p>(
    m: &Machine<'p>,
    a: &Atom<'p>,
    s: &[Value],
) -> Result<bool, AtomFault> {
    m.fast_tool(|| state_value(m, a, s))
}

fn state_value<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> Result<bool, AtomFault> {
    let env = fresh(&a.env);
    match a.kind {
        AtomKind::Pred(e) => {
            match m
                .eval(e, &env, &Ctx::succ(None, St::Full(s)))
                .map_err(AtomFault::Raised)?
            {
                Value::Bool(b) => Ok(b),
                v => Err(AtomFault::AfterEval(Fault::eval(format!(
                    "its value is a {}",
                    v.describe()
                )))),
            }
        }
        AtomKind::Enabled { act, sub } => enabled(m, act, sub, &env, s).map_err(AtomFault::Raised),
        AtomKind::Angle { .. }
        | AtomKind::Square { .. }
        | AtomKind::Bare(_)
        | AtomKind::Implied { .. } => {
            unreachable!("a step atom among the state atoms")
        }
    }
}

/// The value of step atom `a` on the step from `s` to `t`, in TLC's order: `<<A>>_v` compares
/// v first, so a step that leaves it unchanged is false without evaluating A, while `[A]_v`
/// evaluates A first and compares v only where A is false, so an error in A is met on every
/// step. An action with no subscript is A alone
pub(super) fn eval_step<'p>(
    m: &Machine<'p>,
    plan: &Plan<'p>,
    k: usize,
    s: &[Value],
    t: &[Value],
) -> R<bool> {
    let a = &plan.step[k];
    if let Some(en) = a.kind.guard()
        && !eval_state(m, &plan.state[en], s)?
    {
        return Ok(false);
    }
    guarded(m, a, || eval_step_body(m, a, s, t))
}

/// The value of state atom or compound `k` on `s`, read as TLC reads it
pub(super) fn check_state<'p>(m: &Machine<'p>, plan: &Plan<'p>, k: usize, s: &[Value]) -> R<bool> {
    plan.schedule
        .check_state(k, |k| eval_state(m, &plan.state[k], s))
}

/// The bit `check` records on the step from `s` to `t`, read as TLC reads it
pub(super) fn check_action<'p>(
    m: &Machine<'p>,
    plan: &Plan<'p>,
    check: ActionCheck,
    s: &[Value],
    t: &[Value],
) -> R<Option<(usize, bool)>> {
    plan.schedule.check_action(check, |read| match read {
        Read::State(k) => eval_state(m, &plan.state[k], s),
        Read::Step(k) => eval_step(m, plan, k, s, t),
    })
}

/// What a refusal calls step bit `k`
pub(super) fn step_label<'a>(plan: &'a Plan<'_>, k: usize) -> &'a str {
    (plan.step.get(k)).map_or("of joined actions", |a| a.label.as_str())
}

pub(super) fn eval_step_body<'p>(
    m: &Machine<'p>,
    a: &Atom<'p>,
    s: &[Value],
    t: &[Value],
) -> R<bool> {
    step_atom(m, a, s, t).map_err(|f| f.fault().clone())
}

/// The value of step atom `a` on the step from `s` to `t`, or how it failed
pub(in crate::live) fn step_atom<'p>(
    m: &Machine<'p>,
    a: &Atom<'p>,
    s: &[Value],
    t: &[Value],
) -> Result<bool, AtomFault> {
    m.fast_tool(|| step_value(m, a, s, t))
}

fn step_value<'p>(
    m: &Machine<'p>,
    a: &Atom<'p>,
    s: &[Value],
    t: &[Value],
) -> Result<bool, AtomFault> {
    let env = fresh(&a.env);
    let step = Ctx::succ(Some(s), St::Full(t));
    let value = |e| m.eval(e, &env, &step).map_err(AtomFault::Raised);
    match a.kind {
        AtomKind::Angle { act: e, sub, .. } => {
            let (u, v) =
                values(m, sub, &env, St::Full(s), St::Full(t)).map_err(AtomFault::Raised)?;
            if value::eq(&u, &v, m.budget()).map_err(AtomFault::Incomparable)? {
                return Ok(false);
            }
            value(e)?.as_bool().map_err(AtomFault::AfterEval)
        }
        AtomKind::Square { act: e, sub } => {
            if value(e)?.as_bool().map_err(AtomFault::Raised)? {
                return Ok(true);
            }
            same(m, sub, &env, St::Full(s), St::Full(t)).map_err(AtomFault::Raised)
        }
        AtomKind::Bare(e) => value(e)?.as_bool().map_err(AtomFault::AfterEval),
        // tier 0 checks a PROPERTY's top-level [][A]_v as an action property, never as an
        // atom
        AtomKind::Pred(_) | AtomKind::Enabled { .. } | AtomKind::Implied { .. } => {
            unreachable!("a state atom among the step atoms")
        }
    }
}

/// Whether `sub` has one value on `s` and on `t`
fn same<'p>(m: &Machine<'p>, sub: &'p Expr, env: &Env<'p>, s: St<'_>, t: St<'_>) -> R<bool> {
    let (a, b) = values(m, sub, env, s, t)?;
    value::eq(&a, &b, m.budget())
}

/// The values of `sub` on `s` and on `t`
fn values<'p>(
    m: &Machine<'p>,
    sub: &'p Expr,
    env: &Env<'p>,
    s: St<'_>,
    t: St<'_>,
) -> R<(Value, Value)> {
    let a = m.eval(sub, env, &Ctx::succ(None, s))?;
    let b = m.eval(sub, env, &Ctx::succ(None, t))?;
    Ok((a, b))
}

/// `ENABLED <<act>>_sub` on `s`, as TLC's `enabled` computes it: pushes the subscript change onto
/// `act`'s continuation so `A \cdot B` compares `sub` against `A`'s intermediate state, and
/// stops on partial-state errors where TLC reports `TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE`
fn enabled<'p>(
    m: &Machine<'p>,
    act: &'p Expr,
    sub: &'p Expr,
    env: &Env<'p>,
    s: &[Value],
) -> R<bool> {
    witnesses_changed(m, act, sub, env, St::Full(s))
}

/// `env` with every frame copied and nothing a frame keeps once computed: an atom's frames
/// were made once, and what they keep for one state is not their value on the next
fn fresh<'p>(env: &Env<'p>) -> Env<'p> {
    env.as_ref().map(fresh_frame)
}

fn fresh_frame<'p>(f: &Rc<Frame<'p>>) -> Rc<Frame<'p>> {
    let slots = f
        .slots
        .iter()
        .map(|b| match b {
            Binding::Val(v) => Binding::Val(v.clone()),
            Binding::Thunk(x, e) => Binding::Thunk(x, fresh(e)),
            Binding::Arg(x, e, _) => Binding::Arg(x, fresh(e), Memo::default()),
            Binding::Op(c) => Binding::Op(match c {
                Closure::Global(id) => Closure::Global(*id),
                Closure::Undefined => Closure::Undefined,
                Closure::Lambda(l, e) => Closure::Lambda(l, fresh(e)),
                Closure::Let(d, fr) => Closure::Let(d, fresh_frame(fr)),
            }),
            Binding::Let(d, from, _) => Binding::Let(d, *from, Memo::default()),
        })
        .collect();
    Rc::new(Frame::new(slots, fresh(&f.next)))
}
