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

use frames::{BinderSite, Frame, SlotKey};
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
    next: Next,
    init: bool,
}

/// What the conjuncts walked so far assigned
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Next {
    /// The shape of each variable, [`Shapes::BOTTOM`] where no path assigned it
    vars: ShapeId,
    /// The variables that some of the paths joined here assigned and others did not. The next
    /// equation on one tests it on the former and assigns it on the latter
    open: OpenId,
}

impl Next {
    /// The state `vars`, which every path assigned alike
    fn settled(vars: ShapeId) -> Self {
        Self {
            vars,
            open: NONE_OPEN,
        }
    }
}

/// A set of variables in [`Infer::opens`]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct OpenId(usize);

const NONE_OPEN: OpenId = OpenId(0);

pub(super) struct Infer<'a, 'c> {
    input: &'a CompilerInput<'a>,
    s: Shapes<'a>,
    control: Polling<'c>,
    /// The stop the control asked for, after which every result is thrown away
    halted: Option<Halt>,
    frames: Vec<Frame<'a>>,
    env_ids: HashMap<(EnvId, BinderSite, Vec<SlotKey>), EnvId>,
    memo: HashMap<(ExprId, Cx), ShapeId>,
    acted: HashMap<(ExprId, Cx), Option<Next>>,
    /// Each distinct set of variables left open, in order, with the empty one first
    opens: Vec<Rc<[VarId]>>,
    /// The keys of `memo` in the order they were added, so a round of a recursion can be undone
    log: Vec<(ExprId, Cx)>,
    /// Bodies being read, each with the result its recursive uses are given
    active: HashMap<(ExprId, Cx), (ShapeId, bool)>,
    /// Universally quantified bindings in scope during `assume`, each recording whether its
    /// domain may be empty
    univ: Vec<UnivBind<'a>>,
    depth: u32,
    steps: Vec<i64>,
}

const ROOT: EnvId = EnvId(0);

/// The shapes of the state variables `input`'s search generates
pub(super) fn infer<'a>(
    input: &'a CompilerInput<'a>,
    search: &SearchPlan<'a>,
    symmetry: Option<&Group>,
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
        opens: vec![Rc::new([])],
        log: Vec::new(),
        active: HashMap::new(),
        univ: Vec::new(),
        depth: 0,
        steps: steps(input),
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
                next: Next::settled(states),
                init: false,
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

    fn is_open(&self, next: Next, v: VarId) -> bool {
        self.opens[next.open.0].contains(&v)
    }

    fn open(&mut self, mut vars: Vec<VarId>) -> OpenId {
        vars.sort_unstable();
        vars.dedup();
        let known = self.opens.iter().position(|open| **open == *vars);
        OpenId(known.unwrap_or_else(|| {
            self.opens.push(vars.into());
            self.opens.len() - 1
        }))
    }

    /// `next` after every path of it has assigned `v` a value of `shape`
    fn assigned(&mut self, next: Next, v: VarId, shape: ShapeId) -> Next {
        let vars = self.set_var(next.vars, v, shape);
        let open = (self.opens[next.open.0].iter().copied())
            .filter(|open| *open != v)
            .collect();
        Next {
            vars,
            open: self.open(open),
        }
    }

    /// What the paths of `a` and `b` leave together
    fn either_next(&mut self, a: Next, b: Next) -> Next {
        if a == b {
            return a;
        }
        let (xs, ys) = (self.parts(a.vars), self.parts(b.vars));
        let some = (xs.iter().zip(&ys).enumerate())
            .filter(|(_, (x, y))| (**x == Shapes::BOTTOM) != (**y == Shapes::BOTTOM))
            .map(|(at, _)| VarId::from_index(at));
        let open = (some)
            .chain(self.opens[a.open.0].iter().copied())
            .chain(self.opens[b.open.0].iter().copied())
            .collect();
        Next {
            vars: self.join_states(a.vars, b.vars),
            open: self.open(open),
        }
    }

    /// The state an assignment writes
    fn read(&self, v: VarId, cx: Cx) -> ShapeId {
        self.var(if cx.init { cx.next.vars } else { cx.now }, v)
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
