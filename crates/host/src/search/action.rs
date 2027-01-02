//! One of the actions TLC splits Next into, built again within another expansion

use warpspec_abi::wire::PrintedValues as Line;

use super::row::check_ordered_walk;
use crate::generated::{BuildOutcome, Spec};
use crate::rt::{self, ActionCut};

#[derive(Clone, Copy)]
pub(super) struct Action {
    id: u32,
    /// The last effect through it
    cut: u32,
}

/// A successor an [`Action`] built
pub(super) struct Built<'a, St> {
    pub(super) state: &'a St,
    pub(super) copies: u32,
    /// Whether the constraints keep it
    pub(super) kept: bool,
}

impl Action {
    /// The actions in TLC's order, where `through` holds the last effect of each slot
    pub(super) fn all<P: Spec>(through: &[u32]) -> Vec<Self> {
        let ids = P::meta().tlc_action_ids;
        let last = |&(slot, &id): &(usize, &u32)| id != warpspec_abi::NO_SLOT && ids.get(slot + 1) != Some(&id);
        ids.iter()
            .enumerate()
            .filter(last)
            .map(|(slot, &id)| Self { id, cut: through.get(slot).copied().unwrap_or(0) })
            .collect()
    }

    /// Builds the action's successors of `state`, whose effects happen now. `each` says whether
    /// the search goes on to check the successor it is given, and returns with what the constraints
    /// printed for each one it does. None where a build fails
    pub(super) fn build<P: Spec>(self, state: &P::St, mut each: impl FnMut(Built<'_, P::St>) -> bool) -> Option<Vec<Vec<Line>>> {
        let ids = P::meta().tlc_action_ids;
        let (mut visited, mut failed) = (0u64, false);
        let (walked, lines) = rt::generate(ActionCut::through(self.cut), || {
            P::ordered_builds(state, &mut |b| {
                visited = visited.saturating_add(u64::from(b.copies));
                match ids.get(b.slot as usize) {
                    Some(of) if *of == self.id => {}
                    Some(of) => {
                        rt::generated(false);
                        return *of > self.id;
                    }
                    None => {
                        failed = true;
                        return true;
                    }
                }
                let kept = match b.outcome {
                    BuildOutcome::Intermediate => return false,
                    BuildOutcome::Kept => true,
                    BuildOutcome::Pruned { .. } => false,
                    BuildOutcome::Failed { .. } | BuildOutcome::Fork => {
                        failed = true;
                        return true;
                    }
                };
                rt::generated(each(Built { state: b.state, copies: b.copies, kept }));
                false
            })
        });
        (!failed && check_ordered_walk(walked, visited).is_ok()).then_some(lines)
    }
}
