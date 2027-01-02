//! Replay each Init occurrence in TLC order, before the search decides which
//! states are distinct. The search owns admission and stop precedence

use crate::check_order::init_items_in_turn;
use crate::generated::{InitEffects, InitReplay, InvFailure, Spec, parse_inv_failure};
use crate::trace::PrunedChecks;
use warpspec_abi::check_order::CheckMode;

pub use crate::check_order::{
    Admit, Candidates, Checked, Cutoff, Gate, InitPropCheck, Item, Live, LiveFail, LiveInit,
    PropertyError, Safety, Stop, check_and_admit_init as check_and_admit,
    check_init_props, check_init_safety as check, distinct_init,
    eval_init_props as init_props, first_init_property_failure as first_property_failure,
    first_init_safety_failure as first_failure, init_items as items, live_init,
    simulator_init_property as simulator_property, simulator_init_safety as simulator_safety,
    stop_init_first as stop_first,
    temporal_init_error as temporal_error,
};

/// A replay cut belongs to an occurrence, not to its fingerprint
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Event<T> {
    EffectsThrough(u32),
    Candidate(u32, T),
}

fn ordered<T>(
    mode: CheckMode,
    items: impl IntoIterator<Item = (u32, T)>,
    mut advance: impl FnMut(u32),
) -> impl Iterator<Item = (u32, T)> {
    let constraint_first = mode.constraint_before_invariants();
    let mut through = None;
    items.into_iter().flat_map(move |(at, item)| {
        // passing pruned states have no candidate, but their constraints still ran
        let before = if constraint_first { Some(at) } else { at.checked_sub(1) };
        before.map(Event::EffectsThrough).into_iter()
            .chain([Event::Candidate(at, item)])
            .chain((!constraint_first).then_some(Event::EffectsThrough(at)))
    }).filter_map(move |event| match event {
        Event::EffectsThrough(at) => {
            if through.is_none_or(|last| at > last) {
                advance(at);
                through = Some(at);
            }
            None
        }
        Event::Candidate(at, item) => Some((at, item)),
    })
}

/// Which place in Init's order a run needs of a model that gives none
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Unplaced {
    /// Of what Init printed and set, which the checks of its states come between
    Effects,
    /// Of the initial state that fails a check, among those the constraints discard
    Failure,
}

impl std::fmt::Display for Unplaced {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Effects => {
                "Init prints or writes registers, and a library of a model ABI version before 12 does not say between which of the initial states, so nothing tells what TLC does before it checks each"
            }
            Self::Failure => {
                "an initial state fails a check, and a library of a model ABI version before 12 does not say which of the states the constraints discard come before it, so nothing tells the failure TLC meets first and its counts"
            }
        })
    }
}

/// What a run that does Init's effects as `fx` says needs and the model leaves out. The
/// runtime holds the recorded effects, none of them printed yet
pub(crate) fn unplaced<P: Spec>(fx: InitEffects) -> Option<Unplaced> {
    let meta = P::meta();
    match meta.init_replay {
        InitReplay::Indexed(_) => return None,
        InitReplay::AllBeforeFirstCheck => {}
    }
    let streamed = match fx {
        InitEffects::InOrder => true,
        InitEffects::InitFirst => false,
        // a log's match makes no check of Init's states
        InitEffects::Upfront => return None,
    };
    let checks = !meta.invariant_names.is_empty() || meta.live.on;
    if streamed && checks && meta.runtime.is_some() && (crate::rt::init_writes(0) || crate::rt::init_prints()) {
        return Some(Unplaced::Effects);
    }
    if meta.init_generated <= 1 || meta.init_generated == P::init().len() as u64 {
        return None;
    }
    let safety = first_failure::<P>(PrunedChecks::Checked, Candidates::Distinct)
        .map(|stop| (stop.item, !matches!(parse_inv_failure::<P>(stop.fail.inv), Ok(InvFailure::Violated(_)))));
    let property = || {
        first_property_failure::<P>(PrunedChecks::Checked, Candidates::Distinct)
            .map(|stop| (stop.item, !matches!(stop.fail, Live::Property(_))))
    };
    let (item, counted) = safety.or_else(property)?;
    // a pruned state's failure is met once every kept state passes, so only its place counts
    let other = matches!(item, Item::Kept(_)) && !meta.init_pruned.is_empty();
    (other || (streamed && counted)).then_some(Unplaced::Failure)
}

fn start_through<P: Spec>(at: u32) {
    crate::rt::start_through(P::meta().init_replay.effects_through(at));
}

/// Advance effects only as the search consumes the stream. A failed simulation
/// check stops before its constraint; a duplicate in BFS still runs its effects
pub(crate) fn replay<P: Spec>(mode: CheckMode) -> impl Iterator<Item = (u32, Item)> {
    ordered(mode, items::<P>(), |at| {
        if P::meta().runtime.is_some() {
            start_through::<P>(at);
        }
    })
}

/// Claim replay needs even a passing pruned row to account for every generation
pub(crate) enum ClaimRoot {
    Listed(Item),
    Unkeyed(warpspec_abi::wire::claim::UnkeyedInit),
}

pub(crate) fn claim_roots<P: Spec>(mode: CheckMode) -> impl Iterator<Item = (u32, ClaimRoot)> {
    use warpspec_abi::wire::claim::UnkeyedInit;
    let others = P::unkeyed_init();
    let listed = others.is_empty().then(|| init_items_in_turn::<P>().map(|(at, item)| (at, ClaimRoot::Listed(item))));
    let mut merged = Vec::new();
    if !others.is_empty() {
        merged.extend(
            items::<P>().into_iter()
                .filter(|(_, item)| matches!(item, Item::Kept(_)))
                .map(|(at, item)| (at, ClaimRoot::Listed(item))),
        );
        for row in others {
            let at = match row {
                UnkeyedInit::Pruned { at, .. } | UnkeyedInit::View { at, .. } | UnkeyedInit::Constraint { at, .. } => at,
            };
            merged.push((at, ClaimRoot::Unkeyed(row)));
        }
        merged.sort_by_key(|(at, _)| *at);
    }
    let roots = listed.into_iter().flatten().chain(merged);
    ordered(mode, roots, |at| {
        if P::meta().runtime.is_some() {
            start_through::<P>(at);
        }
    })
}

/// Report the prefix actually checked, or the size of a fully generated batch
pub(crate) fn claim_progress<P: Spec>(
    mode: CheckMode,
    emitted: u64,
    inserted: usize,
) -> warpspec_abi::search_counts::Progress {
    use warpspec_abi::check_order::InitBatch as Timing;
    use warpspec_abi::search_counts::{InitBatch, InitPrefix, Progress};
    let inserted = inserted as u64;
    match mode.init_batch() {
        Timing::Streamed => Progress::InitPrefix(InitPrefix { emitted, inserted }),
        Timing::Whole => Progress::InitBatch(InitBatch { size: P::meta().init_generated, inserted }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn duplicate_admission_cannot_skip_a_register_write() {
        use std::cell::Cell;
        use std::collections::HashSet;

        let occurrences = [(0, Item::Kept(0)), (1, Item::Kept(1))];
        let states = [0, 0];
        let register = Cell::new(2);
        let mut seen = HashSet::new();
        let mut checked = Vec::new();
        for (_, item) in ordered(CheckMode::Bfs, occurrences, |at| register.set(3 + at)) {
            let Item::Kept(i) = item else { panic!("unexpected pruning") };
            if seen.insert(states[i]) {
                checked.push(register.get());
            }
        }
        assert_eq!(checked, [3]);
        assert_eq!(register.get(), 4);
    }

    #[test]
    fn a_failed_simulation_check_stops_before_its_constraint() {
        let occurrences = [(0, Item::Kept(0)), (2, Item::Kept(1)), (3, Item::Pruned(0))];
        let mut effects = Vec::new();
        let failed = ordered(CheckMode::Simulate, occurrences, |at| effects.push(at))
            .find(|(_, item)| *item == Item::Kept(1));
        assert_eq!(failed, Some((2, Item::Kept(1))));
        assert_eq!(effects, [0, 1]);
    }

    #[test]
    fn a_pruned_first_state_runs_its_constraint_before_the_first_candidate() {
        let mut effects = Vec::new();
        let first = ordered(CheckMode::Simulate, [(1, Item::Kept(0))], |at| effects.push(at))
            .next();
        assert_eq!(first, Some((1, Item::Kept(0))));
        assert_eq!(effects, [0]);
    }

    #[test]
    fn consecutive_candidates_advance_each_constraint_only_once() {
        let mut effects = Vec::new();
        let items = [(0, Item::Kept(0)), (1, Item::Kept(1)), (2, Item::Kept(2))];
        let checked = ordered(CheckMode::Generate, items, |at| effects.push(at)).collect::<Vec<_>>();
        assert_eq!(checked, items);
        assert_eq!(effects, [0, 1, 2]);
    }
}
