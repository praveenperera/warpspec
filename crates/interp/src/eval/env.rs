//! The frames of local names, what a name is bound to, and operator values

use std::rc::Rc;

use warpspec_sema::hir::{Bind, Expr, Lambda, LetDef, LetGroup, LocalSlot, OpId};

use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::memo::Memo;
use crate::eval::provenance::Provenance;
use crate::eval::recursion::Activation;
use crate::load::{calls_local, op_effectful, reaches_global_effect};
use crate::value::{Dom, Value};

/// The frames of local names, innermost first
pub(crate) type Env<'p> = Option<Rc<Frame<'p>>>;

pub(crate) struct Frame<'p> {
    pub slots: Vec<Binding<'p>>,
    pub(super) activation: Option<Rc<Activation<'p>>>,
    pub next: Env<'p>,
}

impl<'p> Frame<'p> {
    pub(crate) fn new(slots: Vec<Binding<'p>>, next: Env<'p>) -> Self {
        Self {
            slots,
            next,
            activation: None,
        }
    }

    /// Whether the frame evaluates an entry of a recursive function being built
    pub(crate) fn in_function_entry(&self) -> bool {
        self.activation.is_some()
    }
}

/// What a local name is bound to
pub(crate) enum Binding<'p> {
    /// A value, with where it was built when a diagnostic pass bound it
    Val(Value, Option<Rc<Provenance>>),
    /// An argument not yet evaluated, as an action's operator gets one: it may read primed
    /// variables that only later conjuncts assign
    Thunk(&'p Expr, Env<'p>),
    /// An argument an expression passes to an operator, evaluated where the body first uses
    /// it, as TLC passes a `LazyValue`, so one the body never reads never runs; its value is
    /// kept for the states it was computed in
    Arg(&'p Expr, Env<'p>, Memo<'p>),
    /// An operator argument
    Op(Closure<'p>),
    /// A LET definition of the group whose frame holds it, with how the frame was entered,
    /// and the value it keeps for the states it was computed in
    Let(&'p LetDef, LetFrom, Memo<'p>),
}

impl Binding<'_> {
    /// A value from anywhere
    pub(crate) fn value(v: Value) -> Self {
        Self::Val(v, None)
    }
}

/// How a LET's frame was entered, which decides whether TLC keeps the values of its
/// zero-argument definitions
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LetFrom {
    /// Evaluated as an expression: TLC keeps each definition's value once computed in the
    /// frame, so an effect in it (`TLCSet`, `Print`, `TLCGet`) runs once however often it is
    /// read
    Expression,
    /// Walked as part of Init or an action: TLC evaluates a definition again at each use
    Action,
    /// The witness walk binds LazyValues in its own context.
    Enabled,
}

impl LetFrom {
    /// Whether TLC holds the frame's definitions in its `Context`: its walk of Init and of
    /// an action (`getInitStates`, `getNextStates`, `getActions`) takes a LET's body without
    /// them, which keeps `TLCEval`'s cache of a constant there
    pub(crate) fn in_tlc_context(self) -> bool {
        match self {
            LetFrom::Expression | LetFrom::Enabled => true,
            LetFrom::Action => false,
        }
    }
}

/// An operator value
#[derive(Clone)]
pub(crate) enum Closure<'p> {
    Global(OpId),
    Lambda(&'p Lambda, Env<'p>),
    /// A LET definition, with the LET's frame
    Let(&'p LetDef, Rc<Frame<'p>>),
    /// An operator constant no cfg value reaches, which fails only where it is applied
    Undefined,
}

impl<'p> Machine<'p> {
    /// Whether evaluating `body` in `env` may have an effect, directly or through any operator
    /// it can call
    pub(super) fn may_have_effects(&self, body: &Expr, env: &Env<'p>) -> bool {
        let effectful =
            (self.lazy.effectful).get_or_init(|| op_effectful(self.prog.hir.ops.defs()));
        reaches_global_effect(body, effectful)
            || calls_local(body) && scope_has_effects(env, effectful)
    }
}

/// Whether an operator that `env` defines or holds as an argument may have an effect
fn scope_has_effects(env: &Env<'_>, effectful: &[bool]) -> bool {
    let frames = std::iter::successors(env.as_deref(), |frame| frame.next.as_deref());
    let mut bindings = frames.flat_map(|frame| &frame.slots);
    bindings.any(|binding| match binding {
        Binding::Let(def, ..) => reaches_global_effect(&def.body, effectful),
        Binding::Op(Closure::Global(id)) => effectful[id.index()],
        Binding::Op(Closure::Lambda(lambda, scope)) => {
            reaches_global_effect(&lambda.body, effectful) || scope_has_effects(scope, effectful)
        }
        Binding::Op(Closure::Let(def, frame)) => {
            reaches_global_effect(&def.body, effectful)
                || scope_has_effects(&Some(frame.clone()), effectful)
        }
        Binding::Op(Closure::Undefined)
        | Binding::Val(..)
        | Binding::Thunk(..)
        | Binding::Arg(..) => false,
    })
}

/// Looks a slot up: its binding and the frame holding it
pub(crate) fn lookup<'e, 'p>(
    env: &'e Env<'p>,
    s: LocalSlot,
) -> (&'e Binding<'p>, &'e Rc<Frame<'p>>) {
    let mut f = env.as_ref().expect("a compiled slot is in scope");
    for _ in 0..s.depth {
        f = f.next.as_ref().expect("a compiled slot is in scope");
    }
    (&f.slots[s.idx as usize], f)
}

pub(crate) fn push<'p>(env: &Env<'p>, slots: Vec<Binding<'p>>) -> Env<'p> {
    Some(Rc::new(Frame::new(slots, env.clone())))
}

/// The frame of a LET's definitions
pub(crate) fn let_frame<'p>(g: &'p LetGroup, env: &Env<'p>, from: LetFrom) -> Env<'p> {
    push(
        env,
        g.defs
            .iter()
            .map(|d| Binding::Let(d, from, Memo::definition(from, d)))
            .collect(),
    )
}

/// `frame`, of a LET's definitions alone, as though entered as `from` says and with no value
/// kept yet
pub(crate) fn reentered<'p>(frame: &Frame<'p>, from: LetFrom) -> Env<'p> {
    let slots = frame.slots.iter().filter_map(|b| match b {
        Binding::Let(d, ..) => Some(Binding::Let(d, from, Memo::definition(from, d))),
        _ => None,
    });
    push(&frame.next, slots.collect())
}

/// The slots one bound binds for member `x`: the member, or a tuple's parts
pub(crate) fn bind_slots<'p>(b: &Bind, x: &Value) -> R<Vec<Binding<'p>>> {
    if b.tuple && !matches!(x, Value::Seq(_, Dom::Tuple)) {
        return Err(Fault::eval("Argument mismatch in operator application.%1"));
    }
    destructure_slots(b, x)
}

/// Tool's reducible filter and FcnLambdaValue.toFcnRcd read one TupleValue element per name. The
/// Java exception a value of another shape raises there is none of TLC's own, so the second pass
/// over Init goes past it as it does a `FingerprintException`
pub(super) fn enumeration_slots<'p>(b: &Bind, x: &Value) -> R<Vec<Binding<'p>>> {
    if !b.tuple {
        return Ok(vec![Binding::value(x.clone())]);
    }
    let Value::Seq(xs, Dom::Tuple) = x else {
        return Err(Fault::eval("Expected a tuple in a tuple bound").sourced());
    };
    let parts = xs.get(..b.n as usize).ok_or_else(|| {
        Fault::eval(format!(
            "Expected at least {} tuple elements, found {}",
            b.n,
            xs.len()
        ))
        .sourced()
    })?;
    Ok(parts.iter().cloned().map(Binding::value).collect())
}

pub(super) fn destructure_slots<'p>(b: &Bind, x: &Value) -> R<Vec<Binding<'p>>> {
    if !b.tuple {
        return Ok(vec![Binding::value(x.clone())]);
    }
    match x {
        Value::Seq(xs, _) if xs.len() == b.n as usize => {
            Ok(xs.iter().cloned().map(Binding::value).collect())
        }
        _ => Err(Fault::eval(format!(
            "Attempted to bind a tuple of {} names to {x}",
            b.n
        ))),
    }
}
