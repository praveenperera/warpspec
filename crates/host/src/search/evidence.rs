//! What a stop needs to prove itself: the paths, steps and rows its claim names

use std::collections::HashMap;

use color_eyre::eyre::{Report, Result, bail, ensure, eyre};
use warpspec_abi::StopReason;
use warpspec_abi::walk::EmissionCounter;
use warpspec_abi::wire::claim::{
    Acceptance, Admission, Candidate, Edge, Emission, EngineStop, Expansion, History, Initial, Lasso, Later, Node,
    Passed, Path, Progress, RaisedStep, SearchExit, Standing, Step, Stop, StopPath, Visit,
};

use super::Discoveries;
use super::frontier::Discovered;
use super::lineage::{self, Lineage};
use super::row::{ACTIONS_OUT_OF_ORDER, RowStop, named_check, occurrence, raised_atom};
use super::visited::{IndexStop, Visited};
use crate::check_order::{AtomOn, AtomRaised};
use crate::generated::{BuildOutcome, OrderedWalk, Spec, claim_refusal};
use crate::liveness::claim::Cycle;

/// The successors `parent` generates after its first `listed`, up to a build that raises, with
/// what the search made of each. None from a model whose effects a second expansion repeats
pub(crate) fn later_successors<P: Spec>(
    states: &Discovered<P>,
    table: &Visited,
    parent: &P::St,
    listed: u64,
    keep_all: bool,
) -> Result<Vec<Later>> {
    if P::meta().runtime.is_some_and(|rt| rt.one_worker || rt.prints) {
        return Ok(Vec::new());
    }
    if P::meta().runtime.is_some() {
        crate::rt::expand_begin();
    }
    let mut met = 0u64;
    let mut later: Vec<(P::St, bool)> = Vec::new();
    P::ordered_builds(parent, &mut |b| {
        let kept = match b.outcome {
            BuildOutcome::Kept => true,
            BuildOutcome::Pruned { .. } => false,
            BuildOutcome::Failed { .. } | BuildOutcome::Fork => return true,
        };
        for _ in 0..b.copies {
            met += 1;
            if met > listed {
                later.push((*b.state, kept));
            }
        }
        false
    });
    let words = |s: &P::St| s.as_ref()[..P::words()].to_vec();
    if !keep_all {
        return later
            .iter()
            .map(|(state, kept)| {
                let standing = if !kept {
                    Standing::Pruned {}
                } else if table.contains::<P>(table.key::<P>(state))? {
                    Standing::Visited {}
                } else {
                    Standing::New {}
                };
                Ok(Later { state: words(state), standing })
            })
            .collect();
    }
    let mut known: HashMap<_, Option<u64>> =
        later.iter().filter(|l| l.1).map(|(state, _)| (table.key::<P>(state), None)).collect();
    // the index of a passing search need not say which discovery holds a key
    if !known.is_empty() {
        for (id, state) in states.range(0..states.len()).enumerate() {
            if let Some(found) = known.get_mut(&table.key::<P>(&state?)) {
                *found = Some(id as u64);
            }
        }
    }
    later
        .iter()
        .map(|(state, kept)| {
            let standing = match known.get(&table.key::<P>(state)).copied().flatten() {
                _ if !kept => Standing::Pruned {},
                None => Standing::New {},
                Some(discovery) => Standing::Repeats { discovery, representative: states.words(discovery as usize)? },
            };
            Ok(Later { state: words(state), standing })
        })
        .collect()
}

/// Builds a [`StopPath`] to `parent` by replaying its lineage stem and attaching `emissions`
pub(crate) fn stop_path<P: Spec>(
    lineage: &Lineage,
    visited: &Visited,
    parent: u64,
    expected_parent: Option<&P::St>,
    emissions: Vec<Emission>,
    before: Passed,
) -> Result<StopPath> {
    let path = lineage.path(parent)?;
    let stem = lineage::replay::<P>(&path, visited, expected_parent)?;
    Ok(StopPath {
        root: stem.root,
        root_state: stem.root_state,
        steps: stem.steps,
        last: Expansion { parent, visit: Visit::Dequeue, emissions },
        before,
    })
}

/// Replays `state`'s ordered builds for a completed row that discovered no new states (every
/// kept successor is already in the visited set)
pub(crate) fn emissions_all_visited<P: Spec>(state: &P::St, level: u64) -> Result<Vec<Emission>> {
    let meta = P::meta();
    if meta.runtime.is_some() {
        crate::rt::set_level(level);
        crate::rt::expand_begin();
    }
    let mut counter = EmissionCounter::default();
    let mut emissions = Vec::new();
    let mut bad: Option<&'static str> = None;
    let walked = P::ordered_builds(state, &mut |b| {
        if b.copies == 0 {
            bad = Some("malformed original build evidence");
            return true;
        }
        let Some(action) = meta
            .tlc_action_ids
            .get(b.slot as usize)
            .copied()
            .filter(|a| *a != warpspec_abi::NO_SLOT)
        else {
            bad = Some("missing TLC action evidence");
            return true;
        };
        let admission = match b.outcome {
            BuildOutcome::Kept => Admission::Visited,
            BuildOutcome::Pruned { .. } => Admission::Pruned,
            BuildOutcome::Failed { .. } | BuildOutcome::Fork => {
                bad = Some("unexpected build failure replaying final row");
                return true;
            }
        };
        for copy in 0..b.copies {
            let Some(number) = counter.number(action) else {
                bad = Some(ACTIONS_OUT_OF_ORDER);
                return true;
            };
            emissions.push(Emission {
                occurrence: occurrence(action, number, &b, copy),
                candidate: Candidate {
                    state: b.state.as_ref()[..P::words()].to_vec(),
                    admission: admission.clone(),
                },
            });
        }
        false
    });
    if let Some(why) = bad {
        bail!("checker error: {why}");
    }
    if matches!(walked, OrderedWalk::Missing | OrderedWalk::Malformed) {
        bail!("checker error: missing original build evidence replaying final row");
    }
    Ok(emissions)
}

/// The temporal step from discovery `source` to a state of `words`: the first successor
/// generated with them, else the stuttering step. `None` where neither reaches them
pub(crate) fn edge_to(
    history: &History,
    source: usize,
    from: &[u64],
    words: &[u64],
) -> Option<Edge> {
    let row = history.row_of(source as u64)?;
    edge_in(&row.emissions, from, words)
}

fn edge_in(emissions: &[Emission], from: &[u64], words: &[u64]) -> Option<Edge> {
    let real = emissions.iter().find(|e| e.candidate.admission.kept() && e.candidate.state == words);
    match real {
        Some(e) => Some(Edge::Real { occurrence: e.occurrence.clone() }),
        None => (from == words).then_some(Edge::Stutter {}),
    }
}

/// Replays `from` via `ordered_builds` to locate the first kept occurrence reaching `to_words`
fn edge_from_state<P: Spec>(from: &P::St, to_words: &[u64], level: u64) -> Result<Option<Edge>> {
    let meta = P::meta();
    if meta.runtime.is_some() {
        crate::rt::set_level(level);
        crate::rt::expand_begin();
    }
    let mut counter = EmissionCounter::default();
    let mut found: Option<Edge> = None;
    let mut bad: Option<&'static str> = None;
    let walked = P::ordered_builds(from, &mut |b| {
        if b.copies == 0 {
            bad = Some("malformed original build evidence");
            return true;
        }
        let Some(action) = meta
            .tlc_action_ids
            .get(b.slot as usize)
            .copied()
            .filter(|a| *a != warpspec_abi::NO_SLOT)
        else {
            bad = Some("missing TLC action evidence");
            return true;
        };
        match b.outcome {
            BuildOutcome::Kept => {
                for copy in 0..b.copies {
                    let Some(number) = counter.number(action) else {
                        bad = Some(ACTIONS_OUT_OF_ORDER);
                        return true;
                    };
                    if &b.state.as_ref()[..P::words()] == to_words {
                        found = Some(Edge::Real { occurrence: occurrence(action, number, &b, copy) });
                        return true;
                    }
                }
                false
            }
            BuildOutcome::Pruned { .. } => {
                for _ in 0..b.copies {
                    if counter.number(action).is_none() {
                        bad = Some(ACTIONS_OUT_OF_ORDER);
                        return true;
                    }
                }
                false
            }
            BuildOutcome::Failed { .. } | BuildOutcome::Fork => true,
        }
    });
    if let Some(why) = bad {
        bail!("checker error: {why}");
    }
    if matches!(walked, OrderedWalk::Missing | OrderedWalk::Malformed) {
        bail!("checker error: missing original build evidence rebuilding temporal edge");
    }
    if found.is_some() {
        return Ok(found);
    }
    Ok((&from.as_ref()[..P::words()] == to_words).then_some(Edge::Stutter {}))
}

/// The Init occurrence that found discovery `id`, an initial state
pub(crate) fn root_of(history: &History, id: usize) -> Option<u64> {
    let mut found = history.roots.iter().enumerate().filter(|(_, r)| r.admission == Admission::New);
    found.nth(id).map(|(at, _)| at as u64)
}

/// A stop the host itself makes on a model it cannot check, as the claim's refusal; any
/// other error becomes an internal stop so both the JIT and rustc runners report it alike
pub(crate) fn refused(e: Report) -> Result<SearchExit> {
    match e.downcast::<crate::HostStop>() {
        Ok(stop) => match stop.reason {
            StopReason::Unsupported | StopReason::NeedSkipLiveness => Ok(claim_refusal(
                stop.message,
                Progress::Unavailable,
            )),
            _ => Err(stop.into()),
        },
        Err(e) => internal(e),
    }
}

/// A host error that stops the search (such as a refused allocation) as a claim stop, so both
/// the JIT and rustc runners report the error directly without a transport wrapper
pub(super) fn internal(e: Report) -> Result<SearchExit> {
    match format!("{e:#}").try_into() {
        Ok(message) => Ok(SearchExit::Stopped(EngineStop {
            reason: Stop::Internal { message },
            progress: Progress::Unavailable,
        })),
        Err(_) => Err(e),
    }
}

/// The exit of a search whose evidence contradicts itself
pub(super) fn damaged(why: &'static str) -> SearchExit {
    SearchExit::Stopped(EngineStop {
        reason: Stop::Internal { message: why.to_owned().try_into().expect("nonempty fault") },
        progress: Progress::Unavailable,
    })
}

/// The exit of a search whose store took no more states
pub(super) fn full(stop: IndexStop) -> Result<SearchExit> {
    match stop {
        IndexStop::Error(e) => internal(e),
        IndexStop::Full(limit) => {
            Ok(SearchExit::Stopped(EngineStop { reason: Stop::Capacity { limit }, progress: Progress::Unavailable }))
        }
        IndexStop::MergedView => Ok(claim_refusal(
            "--dfid under the cfg's VIEW merged distinct states, whose representative depends on TLC's discovery order",
            Progress::Unavailable,
        )),
    }
}

/// The exit a property's evaluation makes that gives no answer of TLC's
pub(super) fn stopped<P: Spec>(seen: &mut Discoveries<P>, stop: RowStop, progress: Progress) -> Result<SearchExit> {
    match stop {
        RowStop::Encoding { site, origin } => {
            seen.encoding = Some(origin);
            Ok(SearchExit::Stopped(EngineStop { reason: Stop::Encoding { site }, progress }))
        }
        RowStop::Damaged(why) => Ok(damaged(why)),
        RowStop::Refusal(why) => Ok(claim_refusal(why, progress)),
        RowStop::Storage(_) | RowStop::Fault(_) | RowStop::Unchecked => Err(eyre!("invalid property stop")),
    }
}

/// Where TLC's liveness step on discovery `source`, a state `from`, raised, as a claim states it
pub(crate) fn raised_step<P: Spec>(
    history: &History,
    source: usize,
    from: &P::St,
    raised: &AtomRaised<P::St>,
) -> Result<RaisedStep, RowStop> {
    let row = history
        .row_of(source as u64)
        .ok_or(RowStop::Damaged("a temporal atom raised on no row"))?;
    raised_step_on::<P>(&row.emissions, from, raised)
}

/// Where TLC's liveness step on `from` raised, locating the step in `emissions`
pub(crate) fn raised_step_on<P: Spec>(
    emissions: &[Emission],
    from: &P::St,
    raised: &AtomRaised<P::St>,
) -> Result<RaisedStep, RowStop> {
    let (atom, fault) = raised_atom::<P>(raised)?;
    let words = |s: &P::St| s.as_ref()[..P::words()].to_vec();
    let on = match raised.on {
        AtomOn::State(t) | AtomOn::Step(_, t) => words(&t),
    };
    let edge = edge_in(emissions, &words(from), &on)
        .ok_or(RowStop::Damaged("a temporal atom raised on no successor"))?;
    Ok(RaisedStep { edge, atom, fault })
}

/// The path through discoveries `ids`, whose words are `states`, from an initial state, by the
/// first successors that reach them
pub(crate) fn finite_path(
    history: &History,
    ids: &[u32],
    states: &[Vec<u64>],
) -> Option<Path> {
    let first = *ids.first()? as usize;
    let mut steps = Vec::with_capacity(ids.len() - 1);
    for (source, step) in ids.iter().zip(states.windows(2)) {
        let Edge::Real { occurrence } = edge_to(history, *source as usize, &step[0], &step[1])? else {
            return None;
        };
        steps.push(Step { occurrence, state: step[1].clone() });
    }
    Some(Path { initial: Initial { ordinal: root_of(history, first)?, state: states.first()?.clone() }, steps })
}

/// Rebuilds a finite temporal counterexample from the lineage log without retaining earlier levels
pub(crate) fn finite_path_from_lineage<P: Spec>(
    lineage: &Lineage,
    visited: &Visited,
    ids: &[u32],
) -> Result<Path> {
    let first = *ids.first().ok_or_else(|| eyre!("a finite temporal counterexample has no states"))?;
    let mut nodes: HashMap<u32, (P::St, u64)> = HashMap::new();
    for &id in ids {
        if let std::collections::hash_map::Entry::Vacant(entry) = nodes.entry(id) {
            let lpath = lineage.path(u64::from(id))?;
            let stem = lineage::replay::<P>(&lpath, visited, None)?;
            entry.insert((stem.end, stem.steps.len() as u64 + 1));
        }
    }
    let words = |s: &P::St| s.as_ref()[..P::words()].to_vec();
    let ordinal = lineage
        .root_ordinal(u64::from(first))
        .ok_or_else(|| eyre!("a finite temporal counterexample starts at a non-root state"))?;
    let mut steps = Vec::with_capacity(ids.len().saturating_sub(1));
    for pair in ids.windows(2) {
        let (from_state, from_level) = nodes[&pair[0]];
        let to_words = words(&nodes[&pair[1]].0);
        let Some(Edge::Real { occurrence }) = edge_from_state::<P>(&from_state, &to_words, from_level)? else {
            bail!("a finite temporal counterexample leaves the search");
        };
        steps.push(Step { occurrence, state: to_words });
    }
    Ok(Path {
        initial: Initial { ordinal, state: words(&nodes[&first].0) },
        steps,
    })
}

/// The product walk of a fair accepting cycle, whose nodes' states are `states`. A step from
/// a state to itself is claimed as stuttering, which every behavior may do whether or not
/// Next makes it
pub(crate) fn lasso_claim(
    history: &History,
    property: &str,
    cycle: &Cycle,
    states: &[Vec<u64>],
) -> Option<Lasso> {
    let next = |i: usize| if i + 1 == cycle.nodes.len() { cycle.close } else { i + 1 };
    let mut nodes = Vec::with_capacity(cycle.nodes.len());
    for (i, &(id, tableau)) in cycle.nodes.iter().enumerate() {
        let (state, to) = (states.get(i)?, next(i));
        let edge = if cycle.nodes[to].0 == id { Edge::Stutter {} } else { edge_to(history, id as usize, state, states.get(to)?)? };
        nodes.push(Node { state: state.clone(), tableau, edge });
    }
    let witnesses: Vec<u64> = cycle.witnesses.iter().map(|&i| i as u64).collect();
    Some(Lasso {
        property: named_check(cycle.check, property)?,
        initial: root_of(history, cycle.nodes.first()?.0 as usize)?,
        nodes,
        close_to: cycle.close as u64,
        acceptance: if witnesses.is_empty() { Acceptance::Unconditional {} } else { Acceptance::Sets { witnesses } },
    })
}

/// Rebuilds a fair accepting lasso from the lineage log without retaining earlier levels
pub(crate) fn lasso_from_lineage<P: Spec>(
    lineage: &Lineage,
    visited: &Visited,
    property: &str,
    cycle: &Cycle,
) -> Result<Lasso> {
    ensure!(!cycle.nodes.is_empty(), "a temporal counterexample has no nodes");
    let mut recovered: HashMap<u32, (P::St, u64)> = HashMap::new();
    for &(id, _) in &cycle.nodes {
        if let std::collections::hash_map::Entry::Vacant(entry) = recovered.entry(id) {
            let lpath = lineage.path(u64::from(id))?;
            let stem = lineage::replay::<P>(&lpath, visited, None)?;
            entry.insert((stem.end, stem.steps.len() as u64 + 1));
        }
    }
    let words = |s: &P::St| s.as_ref()[..P::words()].to_vec();
    let next = |i: usize| if i + 1 == cycle.nodes.len() { cycle.close } else { i + 1 };
    let mut nodes = Vec::with_capacity(cycle.nodes.len());
    for (i, &(id, tableau)) in cycle.nodes.iter().enumerate() {
        let (from_state, from_level) = recovered[&id];
        let to = next(i);
        let to_id = cycle.nodes[to].0;
        let edge = if to_id == id {
            Edge::Stutter {}
        } else {
            let to_words = words(&recovered[&to_id].0);
            edge_from_state::<P>(&from_state, &to_words, from_level)?
                .ok_or_else(|| eyre!("a temporal counterexample leaves the search"))?
        };
        nodes.push(Node { state: words(&from_state), tableau, edge });
    }
    let witnesses: Vec<u64> = cycle.witnesses.iter().map(|&i| i as u64).collect();
    let initial = lineage
        .root_ordinal(u64::from(cycle.nodes[0].0))
        .ok_or_else(|| eyre!("a temporal counterexample starts at a non-root state"))?;
    Ok(Lasso {
        property: named_check(cycle.check, property).ok_or_else(|| eyre!("missing temporal property"))?,
        initial,
        nodes,
        close_to: cycle.close as u64,
        acceptance: if witnesses.is_empty() { Acceptance::Unconditional {} } else { Acceptance::Sets { witnesses } },
    })
}
