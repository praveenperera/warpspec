//! Init as a run walks it, and what its text says of every state it can generate

use std::collections::BTreeSet;

use warpspec_abi::RunRegister;
use warpspec_sema::hir::VarId;
use warpspec_value::canon::{CanonValue, Node};

use super::{
    Action, CoreVal, Def, Domain, Effect, Generated, Judge, Stmt, action_needs_runtime,
    each_action_stmt, judge_needs_runtime, stmts_raise,
};

/// Init as a run walks it, apart from the checks on the states it generates
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Initial {
    /// Every path of Init, each complete state kept: nothing is judged on the way
    pub walk: Action,
    /// The CONSTRAINTs on one of its states, read back from the words it is stored in
    pub judge: Judge,
}

/// What the states a walk generates depend on
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitialSource {
    /// The model alone: another walk generates the same states in the same order
    Model,
    /// Registers as the walk reaches them, which the search changes, so another walk may
    /// generate other states
    Registers,
}

/// What a walk meets first
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opening {
    /// The walk ends with no state and no error
    Nothing,
    State,
    Error,
    /// Only the run knows
    Unknown,
}

impl Initial {
    /// The value every state gives each of `vars`, none where the walk may generate two or
    /// computes it
    pub fn agreed(&self, vars: &[VarId]) -> Vec<Option<CanonValue>> {
        let mut seen: Option<Vec<Option<CanonValue>>> = None;
        each_state(&self.walk, &mut |state| {
            let here = vars.iter().map(|v| match &state[v.index()] {
                CoreVal::Static(x) => Some(x),
                CoreVal::Dynamic(..) => None,
            });
            seen = Some(match seen.take() {
                None => here.map(Option::<&CanonValue>::cloned).collect(),
                Some(old) => (old.into_iter().zip(here))
                    .map(|(a, b)| a.filter(|a| Some(a) == b))
                    .collect(),
            });
        });
        seen.unwrap_or_else(|| vec![None; vars.len()])
    }

    /// What the walk's states depend on. A CONSTRAINT that reads a register changes which states
    /// are kept and not which are generated
    pub fn source(&self) -> InitialSource {
        let mut reads = false;
        each_action_stmt(&self.walk, &mut |s| {
            reads |= match s {
                Stmt::Let { def, .. } => match def {
                    Def::ReadRegister { .. } | Def::RegisterSet { .. } | Def::ReadLevel(_) => true,
                    Def::Expr(_) => false,
                },
                Stmt::Check { .. }
                | Stmt::Effect { .. }
                | Stmt::If { .. }
                | Stmt::Fold { .. }
                | Stmt::Witness { .. } => false,
            };
        });
        if reads {
            InitialSource::Registers
        } else {
            InitialSource::Model
        }
    }

    /// Whether the walk or a CONSTRAINT reads, prints or sets anything, so each state must be
    /// judged before the walk goes on
    pub fn calls_runtime(&self) -> bool {
        action_needs_runtime(&self.walk) || judge_needs_runtime(&self.judge)
    }

    /// What a run of the walk meets first
    pub fn opening(&self) -> Opening {
        opening(&self.walk)
    }
}

fn each_state<'w>(a: &'w Action, f: &mut impl FnMut(&'w [CoreVal])) {
    match a {
        Action::Generate(Generated::Complete { state, .. }) => f(state),
        Action::Disabled
        | Action::Raise(_)
        | Action::Found
        | Action::Generate(Generated::Intermediate | Generated::Incomplete { .. }) => {}
        Action::Do(_, rest) => each_state(rest, f),
        Action::Choose(xs) => xs.iter().for_each(|x| each_state(x, f)),
        Action::If { then, els, .. } => {
            each_state(then, f);
            each_state(els, f);
        }
        Action::ForEach { body, .. } => each_state(body, f),
    }
}

/// The registers every path of `walk` sets before it generates a state
pub(in crate::pipeline) fn registers_set(walk: &Action) -> BTreeSet<RunRegister> {
    set_before_state(walk).unwrap_or_default()
}

/// The registers each path that generates a state sets first, none where no path does
fn set_before_state(a: &Action) -> Option<BTreeSet<RunRegister>> {
    let both = |a: Option<BTreeSet<_>>, b: Option<BTreeSet<_>>| match (a, b) {
        (Some(a), Some(b)) => Some(a.intersection(&b).copied().collect()),
        (Some(a), None) | (None, Some(a)) => Some(a),
        (None, None) => None,
    };
    match a {
        Action::Generate(Generated::Complete { .. }) => Some(BTreeSet::new()),
        Action::Disabled
        | Action::Raise(_)
        | Action::Found
        | Action::Generate(Generated::Intermediate | Generated::Incomplete { .. }) => None,
        Action::Do(stmts, rest) => {
            let mut set = set_before_state(rest)?;
            set.extend(stmts.iter().filter_map(|s| match s {
                Stmt::Effect {
                    effect: Effect::WriteRegister { key, .. },
                    ..
                } => Some(*key),
                Stmt::Effect {
                    effect: Effect::Print { .. } | Effect::PrintT { .. },
                    ..
                }
                | Stmt::Let { .. }
                | Stmt::Check { .. }
                | Stmt::If { .. }
                | Stmt::Fold { .. }
                | Stmt::Witness { .. } => None,
            }));
            Some(set)
        }
        Action::Choose(xs) => xs.iter().map(set_before_state).fold(None, both),
        Action::If { then, els, .. } => both(set_before_state(then), set_before_state(els)),
        Action::ForEach { body, .. } => set_before_state(body),
    }
}

fn opening(a: &Action) -> Opening {
    match a {
        Action::Disabled => Opening::Nothing,
        Action::Raise(_) | Action::Generate(Generated::Incomplete { .. }) => Opening::Error,
        Action::Generate(Generated::Complete { .. }) => Opening::State,
        Action::Found | Action::Generate(Generated::Intermediate) => Opening::Unknown,
        // the statements raise their own errors where the rest would have begun with another
        // thing, so only an error after them is certain
        Action::Do(stmts, rest) => match opening(rest) {
            open if !stmts_raise(stmts) => open,
            Opening::Error => Opening::Error,
            Opening::Nothing | Opening::State | Opening::Unknown => Opening::Unknown,
        },
        Action::Choose(xs) => (xs.iter().map(opening))
            .find(|open| *open != Opening::Nothing)
            .unwrap_or(Opening::Nothing),
        Action::If { then, els, .. } => match (opening(then), opening(els)) {
            (a, b) if a == b => a,
            _ => Opening::Unknown,
        },
        Action::ForEach { plan, body } => match opening(body) {
            Opening::Nothing => Opening::Nothing,
            Opening::State | Opening::Error | Opening::Unknown
                if !plan.bounds.iter().all(|b| visits(&b.domain)) =>
            {
                Opening::Unknown
            }
            open @ (Opening::State | Opening::Error | Opening::Unknown) => open,
        },
    }
}

/// Whether the loop over `domain` is known to run
fn visits(domain: &Domain) -> bool {
    match domain {
        Domain::Set(CoreVal::Static(set)) => matches!(set.node(), Node::Set(xs) if !xs.is_empty()),
        Domain::Interval {
            lo: CoreVal::Static(lo),
            hi: CoreVal::Static(hi),
        } => matches!((lo.node(), hi.node()), (Node::Int(lo), Node::Int(hi)) if lo <= hi),
        Domain::Set(CoreVal::Dynamic(..)) | Domain::Interval { .. } => false,
    }
}
