//! Guesses the [`Shape`] of every state variable by running Init and Next over shapes until
//! nothing grows
//!
//! The run follows the resolved program, not TLC's evaluation order: an argument is read once
//! before its call, the alternatives of a disjunction are joined, and a failed test only
//! narrows what the names in it may hold. A wrong guess costs a run its answer, never the
//! answer its truth (see [`super::shape`])

mod eval;
mod frames;
mod hold;
mod rounds;
mod step;

use std::collections::HashMap;
use std::rc::Rc;

use frames::{BinderSite, Frame, Scoped, SlotKey};
use hold::UnivBind;
use rounds::{Searched, steps};
use warpspec_sema::hir::{Expr, ExprId, ExprKind, VarId};
use warpspec_sema::startup::CompilerInput;

use super::LayoutHints;
use super::search::SearchPlan;
use super::shape::{Shape, ShapeId, Shapes};
use crate::pipeline::control::{Halt, Polling};
use crate::pipeline::symmetry::Group;

/// How the rounds of inference arrived at a variable's bounds. None of them proves the bounds of
/// every run, so every store checks its value against the layout
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundProof {
    /// The joined shapes stopped growing by themselves: the bounds are of the values the rounds made
    Settled,
    /// A range still grew after the exact rounds, and a side of it was moved out to a constant
    /// the model names or left open. Later rounds may have narrowed it again
    Widened,
    /// The rounds ran out while the shape still grew
    CutOff,
    /// A test stated the bounds
    Stated,
}

/// Calls nested before their arguments lose their known values
const EXACT_DEPTH: u32 = 24;

/// Calls nested before their result is given up on
const MAX_DEPTH: u32 = 64;

/// The place of a frame of local names in [`Infer::frames`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct EnvId(u32);

/// Where an expression is read: its names, and the shapes of the variables in the current
/// and the next state, each a tuple shape
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Cx {
    env: EnvId,
    now: ShapeId,
    next: ShapeId,
    init: bool,
    /// The conjuncts that follow the action being walked, which a composition in it walks too
    rest: RestId,
    /// Whether `now` is a state a composition left, which the conjuncts after it read
    walked: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct RestId(u32);

/// A conjunct still to walk, and those after it
#[derive(Clone, Copy)]
struct Rest<'a> {
    conjunct: Scoped<'a>,
    then: RestId,
}

/// What walking an action leaves
#[derive(Clone, Copy)]
struct End {
    next: ShapeId,
    /// The current state of the conjuncts that follow, where a composition moved it
    walked: Option<ShapeId>,
}

pub(super) struct Infer<'a, 'c> {
    input: &'a CompilerInput<'a>,
    s: Shapes<'a>,
    control: Polling<'c>,
    /// The stop the control asked for, after which every result is thrown away
    halted: Option<Halt>,
    frames: Vec<Frame<'a>>,
    env_ids: HashMap<(EnvId, BinderSite, Vec<SlotKey>), EnvId>,
    memo: HashMap<(ExprId, Cx), ShapeId>,
    acted: HashMap<(ExprId, Cx), Option<End>>,
    /// The keys of `memo` in the order they were added, so a round of a recursion can be undone
    log: Vec<(ExprId, Cx)>,
    /// Bodies being read, each with the result its recursive uses are given
    active: HashMap<(ExprId, Cx), (ShapeId, bool)>,
    /// Universally quantified bindings in scope during `assume`, each recording whether its
    /// domain may be empty
    univ: Vec<UnivBind<'a>>,
    depth: u32,
    steps: Vec<i64>,
    /// The check reaches an action composition
    composes: bool,
    rests: Vec<Rest<'a>>,
    rest_ids: HashMap<(ExprId, EnvId, RestId), RestId>,
}

const ROOT: EnvId = EnvId(0);
const NO_REST: RestId = RestId(u32::MAX);

/// How many lists of following conjuncts are told apart. Past it a composition is walked
/// without them, which can cost room in the layout but never a wrong answer
const MAX_RESTS: usize = 4096;

/// The shapes of the state variables `input`'s search generates
pub(super) fn infer<'a>(
    input: &'a CompilerInput<'a>,
    search: &SearchPlan<'a>,
    symmetry: Option<&Group>,
    composes: bool,
    control: Polling<'_>,
) -> Result<LayoutHints<'a>, Halt> {
    let mut run = Infer {
        input,
        s: Shapes::new(&input.startup.tree),
        control,
        halted: None,
        frames: vec![Frame {
            site: BinderSite::Root,
            slots: Rc::new([]),
            next: ROOT,
        }],
        env_ids: HashMap::new(),
        memo: HashMap::new(),
        acted: HashMap::new(),
        log: Vec::new(),
        active: HashMap::new(),
        univ: Vec::new(),
        depth: 0,
        steps: steps(input),
        composes,
        rests: Vec::new(),
        rest_ids: HashMap::new(),
    };
    let Searched {
        states,
        exact: exact_states,
        proofs,
    } = run.search(search);
    let mut vars = run.parts(states);
    let mut exact_vars = run.parts(exact_states);
    if let Some(group) = symmetry {
        vars = vars.into_iter().map(|v| run.s.closed(v, group)).collect();
        exact_vars = exact_vars
            .into_iter()
            .map(|v| run.s.closed(v, group))
            .collect();
    }
    let states = run.state(vars.clone());
    let exact_states = run.state(exact_vars.clone());
    let [view, exact_view] = [states, exact_states].map(|states| {
        input.plan.view.as_ref().map(|view| {
            let read = Cx {
                env: ROOT,
                now: states,
                next: states,
                init: false,
                rest: NO_REST,
                walked: false,
            };
            run.eval(view, read)
        })
    });
    match run.halted {
        Some(halt) => Err(halt),
        None => Ok(LayoutHints {
            shapes: run.s,
            vars,
            proofs,
            exact_vars,
            view,
            exact_view,
        }),
    }
}

impl<'a> Infer<'a, '_> {
    // states

    fn state(&mut self, vars: Vec<ShapeId>) -> ShapeId {
        self.s.add(Shape::Tuple(vars.into()))
    }

    fn parts(&self, state: ShapeId) -> Vec<ShapeId> {
        match self.s.get(state) {
            Shape::Tuple(xs) => xs.to_vec(),
            _ => Vec::new(),
        }
    }

    fn var(&self, state: ShapeId, v: VarId) -> ShapeId {
        match self.s.get(state) {
            Shape::Tuple(xs) => xs.get(v.index()).copied().unwrap_or(Shapes::DYNAMIC),
            _ => Shapes::DYNAMIC,
        }
    }

    fn set_var(&mut self, state: ShapeId, v: VarId, shape: ShapeId) -> ShapeId {
        let mut parts = self.parts(state);
        if let Some(slot) = parts.get_mut(v.index()) {
            *slot = shape;
        }
        self.state(parts)
    }

    /// The state an assignment writes
    fn read(&self, v: VarId, cx: Cx) -> ShapeId {
        self.var(if cx.init { cx.next } else { cx.now }, v)
    }
}

/// Whether an argument must be read where it is used: it may read or assign a next state
fn reads_next(e: &Expr, init: bool) -> bool {
    match &e.kind {
        ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..) => true,
        ExprKind::Var(_) => init,
        _ => {
            let mut found = false;
            e.each_child(&mut |c| found = found || reads_next(c, init));
            found
        }
    }
}

fn strip_label(mut e: &Expr) -> &Expr {
    while let ExprKind::Label(inner) = &e.kind {
        e = inner;
    }
    e
}
