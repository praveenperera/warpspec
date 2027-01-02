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
mod reads;
mod rounds;
mod step;

use std::collections::HashMap;
use std::rc::Rc;

use frames::{BinderSite, Frame, SlotKey};
use hold::UnivBind;
use reads::{Touches, touched};
use rounds::{Searched, steps};
use warpspec_sema::hir::{CallFacts, Expr, ExprId, ExprKind, VarId};
use warpspec_sema::startup::CompilerInput;

use super::LayoutHints;
use super::search::SearchPlan;
use super::shape::{Seen, Shape, ShapeId, Shapes};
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
}

pub(super) struct Infer<'a, 'c> {
    input: &'a CompilerInput<'a>,
    /// What each definition reads or assigns of a step
    touched: CallFacts<'a, Touches>,
    s: Shapes<'a>,
    control: Polling<'c>,
    /// The stop the control asked for, after which every result is thrown away
    halted: Option<Halt>,
    frames: Vec<Frame<'a>>,
    env_ids: HashMap<(EnvId, BinderSite, Vec<SlotKey>), EnvId>,
    memo: HashMap<(ExprId, Cx), ShapeId>,
    acted: HashMap<(ExprId, Cx), Option<ShapeId>>,
    /// Sets closed over constants with more members than a round reads one at a time
    closed: HashMap<ExprId, ShapeId>,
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
        touched: touched(input),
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
        closed: HashMap::new(),
        log: Vec::new(),
        active: HashMap::new(),
        univ: Vec::new(),
        depth: 0,
        steps: steps(input),
    };
    let Searched {
        states,
        exact,
        first,
        proofs,
    } = run.search(search);
    let [(vars, view), (exact, exact_view), (first, first_view)] =
        [states, exact, first].map(|s| {
            let mut vars = run.parts(s);
            if let Some(group) = symmetry {
                vars = vars.into_iter().map(|v| run.s.closed(v, group)).collect();
            }
            let states = run.state(vars.clone());
            let view = input.plan.view.as_ref().map(|view| {
                let read = Cx {
                    env: ROOT,
                    now: states,
                    next: states,
                    init: false,
                };
                run.eval(view, read)
            });
            (vars, view)
        });
    match run.halted {
        Some(halt) => Err(halt),
        None => Ok(LayoutHints {
            shapes: run.s,
            vars,
            proofs,
            seen: (exact.into_iter().zip(first))
                .map(|(exact, first)| Seen {
                    exact: Some(exact),
                    first: Some(first),
                })
                .collect(),
            view,
            seen_view: Seen {
                exact: exact_view,
                first: first_view,
            },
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

fn strip_label(mut e: &Expr) -> &Expr {
    while let ExprKind::Label(inner) = &e.kind {
        e = inner;
    }
    e
}
