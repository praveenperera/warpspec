//! The value of one atom of the temporal checks on a state or a step, or how it failed

use std::rc::Rc;

use crate::action::witnesses_changed;
use crate::diagnostic::Thrown;
use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Ctx, Deferral, Env, Frame, Machine, Memo, St};
use crate::list::List;
use crate::live::formula::{Atom, AtomKind, Plan};
use crate::value::{self, Value};
use warpspec_sema::hir::Expr;

/// What TLC makes of an error raised inside the evaluator by its liveness step
/// (`Worker.doNextCheckLiveness`). It catches the evaluator's own two exceptions, runs the step
/// again under `CallStackTool` and catches them again, and only then finds the call stack
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Retried {
    /// It catches both, so it prints the call stack and clears `keepCallStack`
    Caught,
    /// One passes it: the first is the `WrongInvocationException` of a set past its bound, or the
    /// second is a `FingerprintException`, as the error left an operation on a value the retry
    /// built with its source. `keepCallStack` stands
    Passed,
    /// The interpreter cannot tell, as the operation applied to a value whose source it does not
    /// track
    Unknown,
}

impl From<Thrown> for Retried {
    fn from(thrown: Thrown) -> Self {
        match thrown {
            Thrown::Nested => Self::Caught,
            Thrown::Fingerprint => Self::Passed,
            Thrown::UnknownSource => Self::Unknown,
        }
    }
}

/// What a liveness atom was evaluated on
#[derive(Clone, Debug)]
pub(crate) enum On {
    State(List<Value>),
    Step(List<Value>, List<Value>),
}

/// An error raised inside the evaluator by a liveness atom
#[derive(Clone, Debug)]
pub(crate) struct Raised {
    pub(crate) fault: Fault,
    /// What TLC's retry makes of it where no atom before this one gave a value a source
    pub(crate) retried: Retried,
    pub(crate) on: On,
}

/// How a liveness atom failed to give a Boolean, which decides whether TLC's retry of its
/// liveness step under `CallStackTool` finds a call stack
#[derive(Clone, Debug)]
pub(crate) enum AtomFault {
    /// Evaluating it raised, inside the evaluator
    Raised(Raised),
    /// TLC raised it once evaluation returned, leaving none: a predicate or `<<A>>_v`'s A
    /// whose value is not a Boolean (`LNStateAST.eval`, `LNAction.eval`), or `<<A>>_v`'s two
    /// values of v that cannot be compared. `[A]_v` is one action to TLC, `A \/ UNCHANGED
    /// v`, so all of its errors are raised inside the evaluator
    AfterEval(Fault),
}

impl AtomFault {
    /// The fault, whichever way the atom failed
    pub fn fault(&self) -> &Fault {
        match self {
            Self::Raised(Raised { fault, .. }) | Self::AfterEval(fault) => fault,
        }
    }
}

/// How an evaluation of an atom failed, before TLC's retry of it
enum Failed {
    /// Inside the evaluator
    Raised(Fault),
    /// By the disjunction of `[A]_v`, whose A is not a Boolean. It applies no operation to the
    /// value, so no source of one matters
    Disjunct(Fault),
    /// Once evaluation returned ([`AtomFault::AfterEval`])
    AfterEval(Fault),
}

impl Failed {
    /// This failure on `on` with what TLC's retry, the evaluation `again`, makes of the error
    fn retried<T>(self, m: &Machine<'_>, on: On, again: impl FnOnce() -> T) -> AtomFault {
        let fault = match self {
            Self::Raised(fault) => fault,
            Self::Disjunct(fault) => {
                let retried = Retried::Caught;
                return AtomFault::Raised(Raised { fault, retried, on });
            }
            Self::AfterEval(fault) => return AtomFault::AfterEval(fault),
        };
        let retried = if fault.is_too_many_elements() {
            Retried::Passed
        } else if fault.is_tlc_error() {
            let _deferred = m.defer(Deferral::Liveness);
            m.retry_liveness(again)
                .map_or(Retried::Unknown, Retried::from)
        } else {
            Retried::Unknown
        };
        AtomFault::Raised(Raised { fault, retried, on })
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
    let value = || state_value(m, a, s);
    m.fast_tool(value)
        .map_err(|f| f.retried(m, On::State(s.into()), value))
}

fn state_value<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value]) -> Result<bool, Failed> {
    let env = fresh(&a.env);
    match a.kind {
        AtomKind::Pred(e) => {
            match m
                .eval(e, &env, &Ctx::succ(None, St::Full(s)))
                .map_err(Failed::Raised)?
            {
                Value::Bool(b) => Ok(b),
                v => Err(Failed::AfterEval(Fault::eval(format!(
                    "its value is a {}",
                    v.describe()
                )))),
            }
        }
        AtomKind::Enabled { act, sub } => enabled(m, act, sub, &env, s).map_err(Failed::Raised),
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
    let value = || step_value(m, a, s, t);
    m.fast_tool(value)
        .map_err(|f| f.retried(m, On::Step(s.into(), t.into()), value))
}

fn step_value<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value], t: &[Value]) -> Result<bool, Failed> {
    let env = fresh(&a.env);
    let step = Ctx::succ(Some(s), St::Full(t));
    let value = |e| m.eval(e, &env, &step).map_err(Failed::Raised);
    match a.kind {
        AtomKind::Angle { act: e, sub, .. } => {
            let (u, v) = values(m, sub, &env, St::Full(s), St::Full(t)).map_err(Failed::Raised)?;
            if value::eq(&u, &v, m.budget()).map_err(Failed::AfterEval)? {
                return Ok(false);
            }
            value(e)?.as_bool().map_err(Failed::AfterEval)
        }
        AtomKind::Square { act: e, sub } => {
            if value(e)?.as_bool().map_err(Failed::Disjunct)? {
                return Ok(true);
            }
            same(m, sub, &env, St::Full(s), St::Full(t)).map_err(Failed::Raised)
        }
        AtomKind::Bare(e) => value(e)?.as_bool().map_err(Failed::AfterEval),
        // tier 0 checks a PROPERTY's top-level [][A]_v as an action property, never as an
        // atom
        AtomKind::Pred(_) | AtomKind::Enabled { .. } | AtomKind::Implied { .. } => {
            unreachable!("a state atom among the step atoms")
        }
    }
}

/// The value of step atom `a`'s action on the step from `s` to `t`, whatever its subscript
pub(super) fn act_value<'p>(m: &Machine<'p>, a: &Atom<'p>, s: &[Value], t: &[Value]) -> R<Value> {
    match a.kind {
        AtomKind::Angle { act, .. } | AtomKind::Square { act, .. } | AtomKind::Bare(act) => {
            m.eval(act, &fresh(&a.env), &Ctx::succ(Some(s), St::Full(t)))
        }
        AtomKind::Pred(_) | AtomKind::Enabled { .. } | AtomKind::Implied { .. } => {
            unreachable!("a state atom among the step atoms")
        }
    }
}

/// Whether `sub` has one value on `s` and on `t`
fn same<'p>(m: &Machine<'p>, sub: &'p Expr, env: &Env<'p>, s: St<'_>, t: St<'_>) -> R<bool> {
    let (a, b) = values(m, sub, env, s, t)?;
    value::eq(&a, &b, m.budget()).inspect_err(|f| {
        let source = m.comparison([(sub, &a), (sub, &b)], env, &Ctx::succ(None, s));
        m.raised_on(source, &[&b], f);
    })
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
