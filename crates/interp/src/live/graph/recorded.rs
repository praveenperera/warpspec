//! What the graph can answer again without evaluating: the expansions that only computed
//! values, over states no evaluation can change

use super::rows::{Pending, STUTTER};
use crate::error::R;
use crate::eval::Machine;
use crate::list::List;
use crate::memory::BudgetedVec;
use crate::value::Value;
use warpspec_tlc_value::order::OrderStamp;

/// Whether no evaluation can change `state`: it holds no lazy value and no list TLC may still
/// normalize, so evaluating a predicate or Next on it again takes the same path to the same
/// value ([`OrderStamp`]), on this machine or on one that holds a copy
pub(crate) fn settled<'v>(state: impl IntoIterator<Item = &'v Value>) -> bool {
    let stamp = OrderStamp::of_all(state);
    !stamp.holds_lazy() && stamp.pending() == 0
}

/// What the graph already answers where the plan's evaluations compute nothing but values
/// ([`Repeats::Recorded`]) and the graph is not one of views
///
/// An expansion is exact where its state and every successor kept are [`settled`] and each
/// step reached its stored state's own representation, so Next, the successor checks and every
/// action check of the solutions that ran give on a revisit what they gave then
#[derive(Default)]
pub(super) struct Recorded {
    /// By expanded state, the one expanding last
    exact: BudgetedVec<bool>,
    /// Each expansion's edges by number from its first, in the order Next first generated
    /// their targets, then [`STUTTER`] where no action gave the self-loop
    order: BudgetedVec<u32>,
    /// The targets Next generated in the expansion under way, repeats included
    generated: BudgetedVec<u32>,
}

impl Recorded {
    /// Notes the targets of `pending` in the order Next generated them
    pub(super) fn generate(&mut self, m: &Machine<'_>, pending: &[Pending]) -> R<()> {
        self.generated.clear();
        for Pending { to, .. } in pending {
            self.generated.push(*to, Some(&m.limits.memory), || {
                "liveness successors in Next's order".into()
            })?;
        }
        Ok(())
    }

    /// Records the expansion of `from` into `edges`, sorted by target, whose Next finished
    /// where `finished`
    pub(super) fn expand(
        &mut self,
        m: &Machine<'_>,
        from: u32,
        edges: &[Pending],
        settled: &[bool],
        finished: bool,
    ) -> R<()> {
        let gate = &m.limits.memory;
        let settled = |s: u32| settled[s as usize];
        let exact = finished
            && settled(from)
            && (edges.iter()).all(|e| e.reached.is_none() && settled(e.to));
        self.exact
            .push(exact, Some(gate), || "exact expansions".into())?;
        let first = self.order.len();
        self.order
            .resize(first + edges.len(), STUTTER, Some(gate), || {
                "liveness steps in Next's order".into()
            })?;
        if !exact {
            return Ok(());
        }
        let mut met = vec![false; edges.len()];
        let mut at = first;
        for to in self.generated.iter() {
            let edge = edges.partition_point(|e| e.to < *to);
            if !std::mem::replace(&mut met[edge], true) {
                self.order[at] = u32::try_from(edge).expect("graph states are numbered in u32");
                at += 1;
            }
        }
        Ok(())
    }
}

/// The graph as an expansion reads it back: its completed expansions and the one under way
#[derive(Clone, Copy)]
pub(super) struct Kept<'a> {
    pub(super) recorded: Option<&'a Recorded>,
    pub(super) settled: &'a [bool],
    pub(super) states: &'a [List<Value>],
    pub(super) off: &'a [usize],
    pub(super) dst: &'a [u32],
    pub(super) pending: &'a [Pending],
}

impl Kept<'_> {
    pub(super) fn settled(&self, s: u32) -> bool {
        self.recorded.is_some() && self.settled[s as usize]
    }

    pub(super) fn exact(&self, s: u32) -> bool {
        self.recorded
            .is_some_and(|r| r.exact.get(s as usize).copied().unwrap_or(false))
    }

    /// The successors of `s`, whose expansion is exact, in Next's order
    pub(super) fn successors(&self, s: u32) -> impl Iterator<Item = u32> {
        let start = self.off[s as usize];
        let end = self.off.get(s as usize + 1);
        let edges = end.map_or(self.pending.len(), |end| end - start);
        let order = self
            .recorded
            .map_or(&[][..], |r| &r.order[start..start + edges]);
        (order.iter().copied().take_while(|&e| e != STUTTER)).map(move |e| match end {
            Some(_) => self.dst[start + e as usize],
            None => self.pending[e as usize].to,
        })
    }
}
