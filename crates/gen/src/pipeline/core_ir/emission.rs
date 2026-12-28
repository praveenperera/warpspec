//! Select the whole successor slot before any walk emits code. Only a packed
//! product can consume a factored guard. A witness has no emission plan

use std::collections::HashSet;
use std::rc::Rc;

use warpspec_abi::wire::claim;
use warpspec_sema::startup::ExpansionPolicy;

use super::{
    Action, Bound, CoreBinOp, CoreExpr, CoreProgram, CoreVal, Def, Domain, Generated, Judge,
    LoopPlan, Node, Slot, Sort, Stmt, TempId, needs_runtime,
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
        Self::UnsupportedFeature {
            why: "a universal guard product without a packed successor".into(),
        }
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
    pub(crate) state: &'a [CoreVal],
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
        judge: Judge::Keep,
    }) = body
    else {
        return None;
    };
    state.iter().all(|v| outer(v, &local)).then_some(Repeated {
        copies,
        max_copies,
        reads,
        factors,
        state,
    })
}

/// Room for state words and any claim entries in one parent's successor batch.
/// The ABI's multiplicity field bounds a count, not the space for its copies
const BATCH_WORDS: u32 = 64 * 1024 * 1024 / 8;

/// A proven bound needs no run-time check. Dynamic intervals, sets and
/// filtered products share one counter across all slots of the parent
#[derive(Clone, Copy)]
pub(crate) enum Batch {
    Unchecked,
    CountUntil(u32),
    Recorded { limit: u32, per_slot: u64 },
}

impl Batch {
    pub(crate) fn sink_limit(self) -> Option<u32> {
        match self {
            Self::Unchecked => None,
            Self::CountUntil(limit) | Self::Recorded { limit, .. } => Some(limit),
        }
    }

    /// Ordered replay visits slots independently, each with its own ordinal
    pub(crate) fn cursor_limit(self, body: &Emission<'_>) -> Option<u64> {
        if let Self::Recorded { per_slot, .. } = self
            && let Emission::Walk(action) = body
            && emissions(action).is_none()
        {
            return Some(per_slot);
        }
        None
    }

    pub(crate) fn plan(
        slots: &[ExecutableSlot<'_>],
        words: u64,
        sink: SuccessorSink,
        expansion: ExpansionPolicy,
    ) -> Result<Self, super::DeclineReason> {
        // continued searches retain a claim entry for every copy, even on a
        // streaming runner. Their ordered walk bypasses the ordinary sink
        let words = match expansion {
            ExpansionPolicy::StopOnViolation if sink == SuccessorSink::Streaming => {
                return Ok(Self::Unchecked);
            }
            ExpansionPolicy::StopOnViolation => words,
            ExpansionPolicy::Continue => {
                words.saturating_add(size_of::<claim::Emission>().div_ceil(size_of::<u64>()) as u64)
            }
        };
        let limit = BATCH_WORDS / u32::try_from(words).unwrap_or(u32::MAX).max(1);
        let mut total = 0u64;
        let mut dynamic = 0u64;
        for slot in slots {
            let count = match &slot.body {
                Emission::Walk(action) => emissions(action),
                // overflow delivers just the first state before stopping. A
                // packed slot knows its full count before copying, so even a
                // large product can wait until the search reaches that slot
                Emission::Packed(p) if p.copies > warpspec_abi::MULT_MAX => Some(1),
                Emission::Packed(p) if expansion == ExpansionPolicy::Continue => {
                    Some(u64::from(p.max_copies))
                }
                Emission::Packed(_) => None,
            };
            match count {
                Some(n) => total = total.saturating_add(n),
                None => dynamic += 1,
            }
        }
        if total > u64::from(limit) {
            return Err(super::DeclineReason::UnsupportedFeature {
                why: format!(
                    "a successor batch of up to {total} states exceeds the buffer limit of {limit}"
                ),
            });
        }
        if dynamic == 0 {
            return Ok(Self::Unchecked);
        }
        Ok(match expansion {
            ExpansionPolicy::StopOnViolation => Self::CountUntil(limit),
            ExpansionPolicy::Continue => Self::Recorded {
                limit,
                per_slot: (u64::from(limit) - total) / dynamic,
            },
        })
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
