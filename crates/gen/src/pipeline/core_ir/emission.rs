//! Select the whole successor slot before any walk emits code. Only a packed
//! product can consume a factored guard. A witness has no emission plan

use crate::pipeline::DeclineRule;
use std::collections::HashSet;
use std::rc::Rc;

use warpspec_abi::wire::claim;
use warpspec_sema::startup::ExpansionPolicy;
use warpspec_value::canon::Node;

use super::{
    Action, Bound, CoreBinOp, CoreExpr, CoreProgram, CoreVal, Def, Domain, Generated, Judge,
    LoopPlan, Slot, Sort, Stmt, TempId, needs_runtime,
};
use crate::pipeline::SuccessorSink;

/// An executable slot retains the original action identity even when its body is split
pub(crate) struct ExecutableSlot<'a> {
    pub(crate) source: &'a Slot,
    pub(crate) prefix: Rc<[Prefix<'a>]>,
    pub(crate) body: Emission<'a>,
}

/// Shared, pure code leading to a static choice
pub(crate) enum Prefix<'a> {
    Statements(&'a [Stmt]),
    Guard(&'a CoreVal),
}

/// A factored guard must fit the successor plan before layout-specific checks.
/// Ordinary loops need no structural preflight
pub(crate) fn check_guards(program: &CoreProgram) -> Result<(), UnpackedGuard> {
    if program.next.iter().any(|slot| factored(&slot.body)) {
        executable_slots(program, true)?;
    }
    Ok(())
}

/// Split static alternatives under pure guards in TLC order. A runtime effect must
/// execute only once, and a dynamic iteration must keep its cursor across alternatives
pub(crate) fn executable_slots(
    program: &CoreProgram,
    packed: bool,
) -> Result<Vec<ExecutableSlot<'_>>, UnpackedGuard> {
    let runtime = needs_runtime(program);
    let plan = |body| Emission::plan(body, packed && program.view.is_none());
    let mut slots = Vec::new();
    for source in &program.next {
        let mut prefix = Vec::new();
        let mut action = &source.body;
        if !runtime {
            loop {
                match action {
                    Action::Do(stmts, rest) => {
                        prefix.push(Prefix::Statements(stmts));
                        action = rest;
                    }
                    Action::If { cond, then, els } if **els == Action::Disabled => {
                        prefix.push(Prefix::Guard(cond));
                        action = then;
                    }
                    Action::Disabled
                    | Action::Raise(_)
                    | Action::Choose(_)
                    | Action::If { .. }
                    | Action::ForEach { .. }
                    | Action::Generate(_)
                    | Action::Found => break,
                }
            }
        }
        if !runtime
            && let Action::Choose(xs) = action
            && xs.len() > 1
        {
            let prefix: Rc<[_]> = prefix.into();
            for body in xs {
                slots.push(ExecutableSlot {
                    source,
                    prefix: prefix.clone(),
                    body: plan(body)?,
                });
            }
        } else {
            slots.push(ExecutableSlot {
                source,
                prefix: prefix.into(),
                body: plan(action)?,
            });
        }
    }
    Ok(slots)
}

#[derive(Debug)]
pub(crate) struct UnpackedGuard;

impl From<UnpackedGuard> for super::DeclineReason {
    fn from(_: UnpackedGuard) -> Self {
        DeclineRule::IncompatibleRegisterForm
            .with_detail("a universal guard product without a packed successor")
    }
}

pub(crate) enum Emission<'a> {
    Walk(&'a Action),
    Packed(Repeated<'a>),
}

impl<'a> Emission<'a> {
    fn plan(body: &'a Action, packed: bool) -> Result<Self, UnpackedGuard> {
        if packed
            && matches!(body, Action::ForEach { .. })
            && let Some(product) = repeated(body)
        {
            return Ok(Self::Packed(product));
        }
        if factored(body) {
            return Err(UnpackedGuard);
        }
        Ok(Self::Walk(body))
    }
}

fn factored(a: &Action) -> bool {
    match a {
        Action::ForEach { plan, body } => {
            matches!(plan, LoopPlan::FactoredGuard(_)) || factored(body)
        }
        Action::Do(_, rest) => factored(rest),
        Action::Choose(xs) => xs.iter().any(factored),
        Action::If { then, els, .. } => factored(then) || factored(els),
        Action::Disabled | Action::Raise(_) | Action::Found | Action::Generate(_) => false,
    }
}

/// One independent factor of a slot whose only result is a repeated kept state
pub(crate) struct Factor<'a> {
    pub(crate) bound: &'a Bound,
    pub(crate) stmt: &'a Stmt,
    pub(crate) cond: &'a CoreVal,
}

/// A Cartesian product of total filters, with one identical emission per success
pub(crate) struct Repeated<'a> {
    pub(crate) copies: u32,
    /// Includes the full size of each filtered axis, capped at packed overflow
    max_copies: u32,
    pub(crate) reads: Vec<&'a Stmt>,
    pub(crate) factors: Vec<Factor<'a>>,
    pub(crate) state: Vec<&'a CoreVal>,
}

/// Only collapse a whole slot. Each filter may read its own integer and values
/// bound before the product, never an earlier factor. No effect, check or other
/// emission can intervene, and no factor can change the state or its admission
fn repeated(mut body: &Action) -> Option<Repeated<'_>> {
    let mut reads = Vec::new();
    // dominance is verified before lowering. Loop variables and filter
    // results cannot escape their axis or determine the repeated state
    let mut local = HashSet::new();
    let outer = |v: &CoreVal, local: &HashSet<TempId>| match v {
        CoreVal::Static(c) => matches!(c.node(), Node::Int(_)),
        CoreVal::Dynamic(id, sort) => *sort == Sort::Int && !local.contains(id),
    };
    let mut copies = 1;
    let mut max_copies = 1;
    let mut factors = Vec::new();
    while let Action::ForEach { plan, body: inner } = body {
        let [bound] = plan.bounds.as_slice() else {
            return None;
        };
        let Domain::Set(CoreVal::Static(set)) = &bound.domain else {
            return None;
        };
        let Node::Set(members) = set.node() else {
            return None;
        };
        if bound.sort != Sort::Int || !members.iter().all(|x| matches!(x.node(), Node::Int(_))) {
            return None;
        }
        local.insert(bound.elem);
        body = inner;
        let size = u32::try_from(members.len()).ok()?;
        max_copies = warpspec_abi::packed::multiply_copies(max_copies, size);
        if let Action::Do(stmts, rest) = body {
            let (stmt, before) = stmts.split_last()?;
            let Stmt::Let {
                dst,
                def: Def::Expr(CoreExpr::Binary(op, left, right)),
                ..
            } = stmt
            else {
                return None;
            };
            if !matches!(
                op,
                CoreBinOp::Lt
                    | CoreBinOp::Le
                    | CoreBinOp::Gt
                    | CoreBinOp::Ge
                    | CoreBinOp::Eq
                    | CoreBinOp::Ne
            ) {
                return None;
            }
            for read in before {
                let Stmt::Let {
                    sort: Sort::Int,
                    def: Def::Expr(CoreExpr::ReadVar(_)),
                    ..
                } = read
                else {
                    return None;
                };
                reads.push(read);
            }
            let integer = |v: &CoreVal| match v {
                CoreVal::Static(c) => matches!(c.node(), Node::Int(_)),
                CoreVal::Dynamic(id, sort) => {
                    *sort == Sort::Int && (*id == bound.elem || outer(v, &local))
                }
            };
            let Action::If { cond, then, els } = rest.as_ref() else {
                return None;
            };
            if !integer(left)
                || !integer(right)
                || **els != Action::Disabled
                || !matches!(cond, CoreVal::Dynamic(id, Sort::Bool) if id == dst)
            {
                return None;
            }
            body = then;
            local.insert(*dst);
            factors.push(Factor { bound, stmt, cond });
        } else {
            copies = warpspec_abi::packed::multiply_copies(copies, size);
        }
    }
    let Action::Generate(Generated::Complete {
        state,
        judge: Judge::Keep(_),
    }) = body
    else {
        return None;
    };
    let state: Vec<&CoreVal> = state.iter().map(Option::as_ref).collect::<Option<_>>()?;
    state.iter().all(|v| outer(v, &local)).then_some(Repeated {
        copies,
        max_copies,
        reads,
        factors,
        state,
    })
}

/// Retained words per parent. A pruned successor only needs its event tag or
/// claim entry. Packed state words belong only to successors the search keeps
#[derive(Clone, Copy, Debug)]
pub(crate) struct Storage {
    pub(crate) capacity: u64,
    pub(crate) event: u64,
    pub(crate) state: u64,
}

impl Storage {
    pub(crate) fn cost(self, kept: bool) -> u64 {
        self.event + if kept { self.state } else { 0 }
    }
}

/// Only a proven upper bound can remove a check. A large domain says nothing
/// about how many iterations will reach an emission
#[derive(Clone, Copy)]
pub(crate) enum Batch {
    Unchecked,
    /// Ordered replay can measure the row before restarting the walk
    Measure(Storage, Replay),
    /// Runtime effects cannot run ahead of the requested ordinal
    Inline(Storage),
}

/// When the host needs an ordered row, independently of its normal sink
#[derive(Clone, Copy)]
pub(crate) enum Replay {
    AfterOverflow,
    /// The host orders the first arena row even when later rows can stream
    ArenaFirst,
    Record,
}

impl Batch {
    /// All slots and chunks of a search share the same budget
    pub(crate) fn search_storage(self) -> Option<Storage> {
        match self {
            Self::Unchecked | Self::Measure(_, Replay::ArenaFirst) => None,
            Self::Measure(storage, Replay::AfterOverflow | Replay::Record)
            | Self::Inline(storage) => Some(storage),
        }
    }

    /// A stopping walk can settle the first build without replaying a prefix.
    /// Continued searches retain the whole row starting with the first slot
    pub(crate) fn check_at(self, slot: usize) -> Option<u64> {
        match self {
            Self::Measure(_, Replay::Record) => (slot == 0).then_some(0),
            Self::Measure(_, Replay::AfterOverflow | Replay::ArenaFirst) => Some(1),
            Self::Unchecked | Self::Inline(_) => None,
        }
    }

    pub(crate) fn plan(
        slots: &[ExecutableSlot<'_>],
        words: u64,
        sink: SuccessorSink,
        expansion: ExpansionPolicy,
        pure: bool,
        arena: bool,
    ) -> Self {
        let replay = match (expansion, sink) {
            (ExpansionPolicy::Continue, _) => Replay::Record,
            (ExpansionPolicy::StopOnViolation, SuccessorSink::Buffered) => Replay::AfterOverflow,
            (ExpansionPolicy::StopOnViolation, SuccessorSink::Streaming) if arena && pure => {
                Replay::ArenaFirst
            }
            (ExpansionPolicy::StopOnViolation, SuccessorSink::Streaming) => return Self::Unchecked,
        };
        let storage = match replay {
            Replay::AfterOverflow | Replay::ArenaFirst => Storage {
                capacity: 256 * 1024 * 1024 / 8,
                event: 1,
                state: words,
            },
            // ordered replay retains a claim entry even for a pruned candidate
            Replay::Record => Storage {
                capacity: 64 * 1024 * 1024 / 8,
                event: size_of::<claim::Emission>().div_ceil(size_of::<u64>()) as u64,
                state: words,
            },
        };
        let limit = storage.capacity / storage.cost(true);
        let total = slots.iter().try_fold(0u64, |sum, slot| {
            let n = match &slot.body {
                Emission::Walk(action) => emissions(action)?,
                // packed overflow delivers one candidate and then stops
                Emission::Packed(p)
                    if p.copies > warpspec_abi::MULT_MAX && p.factors.is_empty() =>
                {
                    1
                }
                Emission::Packed(p) => u64::from(p.max_copies),
            };
            Some(sum.saturating_add(n))
        });
        if total.is_some_and(|n| n <= limit) {
            Self::Unchecked
        } else if pure {
            Self::Measure(storage, replay)
        } else {
            Self::Inline(storage)
        }
    }
}

/// Maximum ordinary emissions, or a run-time count if a domain is dynamic
fn emissions(action: &Action) -> Option<u64> {
    match action {
        Action::Disabled | Action::Raise(_) | Action::Found => Some(0),
        Action::Generate(_) => Some(1),
        Action::Do(_, rest) => emissions(rest),
        Action::If { then, els, .. } => Some(emissions(then)?.max(emissions(els)?)),
        Action::Choose(xs) => xs
            .iter()
            .try_fold(0u64, |sum, x| Some(sum.saturating_add(emissions(x)?))),
        Action::ForEach { plan, body } => {
            plan.bounds.iter().try_fold(emissions(body)?, |n, bound| {
                let len = match &bound.domain {
                    Domain::Set(CoreVal::Static(set)) => {
                        let Node::Set(xs) = set.node() else {
                            return None;
                        };
                        u64::try_from(xs.len()).ok()?
                    }
                    Domain::Interval {
                        lo: CoreVal::Static(lo),
                        hi: CoreVal::Static(hi),
                    } => {
                        let (Node::Int(lo), Node::Int(hi)) = (lo.node(), hi.node()) else {
                            return None;
                        };
                        u64::try_from(i64::from(hi) - i64::from(lo) + 1).unwrap_or(0)
                    }
                    Domain::Set(CoreVal::Dynamic(..)) | Domain::Interval { .. } => return None,
                };
                Some(n.saturating_mul(len))
            })
        }
    }
}
