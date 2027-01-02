//! Init as a run walks it, and what its text says of every state it can generate

use warpspec_sema::hir::VarId;
use warpspec_value::canon::{CanonValue, Node};

use super::{Action, CoreVal, Domain, Generated, Judge, stmts_raise};

/// Init as a run walks it, apart from the checks on the states it generates
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Initial {
    /// Every path of Init, each complete state kept: nothing is judged on the way
    pub walk: Action,
    /// The CONSTRAINTs on one of its states, read back from the words it is stored in
    pub judge: Judge,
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
            open => open,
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
