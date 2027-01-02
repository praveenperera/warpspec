//! The order in which TLC walks the entries of a set it has built
//!
//! A combination of sets walks the one it filters as it was written, repeats included, until
//! some operation sorts that set in place. A test of each member that prints or writes a
//! register shows which walk TLC makes

use std::cell::Cell;
use std::collections::HashSet;
use std::rc::Rc;

use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, OpId};
use warpspec_value::canon::{CanonValue, Node};

use super::entries::Evaluated;
use super::env::Env;
use super::value::{Demand, all_static};
use super::{Halt, Mode, R, Spec, St};
use crate::pipeline::core_ir::{CoreVal, SetOp};
use crate::pipeline::types::DeclineReason;

/// The order of the entries TLC holds in a set
#[derive(Clone, Default)]
pub(super) enum WalkOrder {
    /// Sorted, each member once
    Sorted,
    Written(Rc<Written>),
    #[default]
    Unknown,
}

/// Entries in the order they were written, until an operation may have sorted them in place.
/// Every name of the set shares them
pub(super) struct Written {
    entries: Rc<[CoreVal]>,
    /// How many run-time loops are around the set, which a later turn of a deeper one finds
    /// sorted by the fingerprint of an earlier turn's state
    loops: u32,
    used: Cell<bool>,
}

impl WalkOrder {
    pub(super) fn written(entries: Rc<[CoreVal]>, loops: u32) -> Self {
        if entries.len() <= 1 {
            return Self::Sorted;
        }
        Self::Written(Rc::new(Written {
            entries,
            loops,
            used: Cell::new(false),
        }))
    }

    /// Records a use that may sort the entries in place
    pub(super) fn used(&self) {
        if let Self::Written(w) = self {
            w.used.set(true);
        }
    }

    /// The order of a copy TLC makes of the entries now
    fn copied(&self, loops: u32) -> Self {
        match self {
            Self::Sorted => Self::Sorted,
            Self::Written(w) if !w.used.get() && w.loops == loops => {
                Self::written(w.entries.clone(), loops)
            }
            Self::Written(_) | Self::Unknown => Self::Unknown,
        }
    }

    /// The order of the entries that are in `value`, which holds no others
    pub(super) fn kept_in(&self, value: &CoreVal, loops: u32) -> Self {
        let Self::Written(w) = self.copied(loops) else {
            return self.copied(loops);
        };
        match (all_static(&w.entries), members(value)) {
            (Some(entries), Some(kept)) => Self::written(
                (entries.into_iter().filter(|m| kept.contains(m)))
                    .map(CoreVal::Static)
                    .collect(),
                loops,
            ),
            _ => Self::Unknown,
        }
    }

    /// The order of a union TLC builds at once: the left entries, then the right members that
    /// are not among them, sorted
    pub(super) fn joined(&self, [left, right]: [&CoreVal; 2], loops: u32) -> Self {
        let first = match self.copied(loops) {
            Self::Written(w) => all_static(&w.entries),
            Self::Sorted => members(left).map(<[_]>::to_vec),
            Self::Unknown => None,
        };
        let (Some(mut entries), Some(right)) = (first, members(right)) else {
            return Self::Unknown;
        };
        let held = entries.iter().cloned().collect::<HashSet<_>>();
        entries.extend(right.iter().filter(|m| !held.contains(*m)).cloned());
        Self::written(entries.into_iter().map(CoreVal::Static).collect(), loops)
    }
}

fn members(value: &CoreVal) -> Option<&[CanonValue]> {
    match value {
        CoreVal::Static(c) => match c.node() {
            Node::Set(xs) => Some(xs),
            _ => None,
        },
        CoreVal::Dynamic(..) => None,
    }
}

impl<'a> Spec<'a> {
    /// The value of `e`, with the order TLC walks it in. Naming the set a variable was assigned
    /// on this path is no use of it
    pub(super) fn held(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<Evaluated> {
        let named = self.named_order(e, env, st)?;
        let unused = matches!(&named, WalkOrder::Written(w) if !w.used.get());
        let mut v = self.evaluated(e, env, st, Demand::Value)?;
        if let WalkOrder::Written(w) = &named
            && unused
        {
            w.used.set(false);
        }
        if matches!(v.order, WalkOrder::Unknown) {
            v.order = named;
        }
        Ok(v)
    }

    /// The order of the set `e` names or certainly gives
    fn named_order(&self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<WalkOrder> {
        if let Some(v) = self.target(e, env, st)? {
            let assigned = st.primed.get(v.index()).and_then(Option::as_ref);
            return Ok(assigned.map_or(WalkOrder::Unknown, |a| a.order.clone()));
        }
        let sorted = match &e.kind {
            ExprKind::Label(x) => return self.named_order(x, env, st),
            ExprKind::Builtin(BuiltinId::Range, _) => true,
            ExprKind::SetFilter(..) => self.form(st, e, env).reduces() == Some(true),
            // TLC sorted the set to fingerprint the state
            ExprKind::Var(_) => {
                self.input.plan.view.is_none()
                    && self.intermediate.is_none()
                    && match st.mode {
                        Mode::Next
                        | Mode::Witness
                        | Mode::State
                        | Mode::Step
                        | Mode::Atom
                        | Mode::Edge => true,
                        Mode::Init
                        | Mode::WitnessPrime
                        | Mode::View
                        | Mode::Candidate
                        | Mode::Primed
                        | Mode::Post => false,
                    }
            }
            _ => false,
        };
        Ok(if sorted {
            WalkOrder::Sorted
        } else {
            WalkOrder::Unknown
        })
    }

    /// Whether TLC computed the definition `op` at startup, which sorts every set in its value.
    /// The value of one whose body has no effects may be left for its first use here. The body
    /// of another with no value failed at startup, so TLC evaluates it at each use
    pub(super) fn startup_sorts(&self, op: OpId) -> bool {
        let def = &self.input.program.ops[op];
        matches!(self.input.startup.memos.get(op.index()), Some(Some(_)))
            || def.startup.keeps_value()
                && !def.startup_reads_state
                && !self.effects_of(&def.body, &None).any()
    }

    /// The order of `op` on two sets TLC holds built
    pub(super) fn combined_order(
        &self,
        op: SetOp,
        [a, b]: [&Evaluated; 2],
        value: &CoreVal,
    ) -> WalkOrder {
        let loops = self.frames.loops;
        match op {
            SetOp::Union => a.order.joined([&a.value, &b.value], loops),
            SetOp::Intersect | SetOp::Difference => a.order.kept_in(value, loops),
        }
    }

    /// The entries a walk of `base` visits where the test of each member has effects, none
    /// where it visits the sorted members
    pub(super) fn walked_entries(
        &self,
        base: &Evaluated,
        id: Option<ExprId>,
    ) -> R<Option<Rc<[CoreVal]>>> {
        if members(&base.value).is_some_and(<[_]>::is_empty) {
            return Ok(None);
        }
        match base.order.copied(self.frames.loops) {
            WalkOrder::Sorted => Ok(None),
            WalkOrder::Written(w) => Ok(Some(w.entries.clone())),
            WalkOrder::Unknown => Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: id,
                why: "a test with effects of each entry of a set TLC may hold unsorted, in an \
                      order the syntax does not tell"
                    .into(),
            })),
        }
    }
}
