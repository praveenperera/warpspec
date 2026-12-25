//! What a stop needs to prove itself: the paths, steps and rows its claim names

use std::collections::HashMap;

use color_eyre::eyre::{Report, Result, eyre};
use warpspec_abi::StopReason;
use warpspec_abi::wire::claim::{
    Acceptance, Admission, Edge, EngineStop, History, Initial, Lasso, Later, Node, Path, Progress, RaisedStep, SearchExit,
    Standing, Step, Stop,
};

use super::Discoveries;
use super::frontier::Discovered;
use super::row::{RowStop, named_check, raised_atom};
use super::visited::{IndexStop, Visited};
use crate::check_order::trail;
use crate::check_order::{AtomOn, AtomRaised};
use crate::generated::{BuildOutcome, Spec, claim_refusal};
use crate::liveness::claim::Cycle;

/// The successors `parent` generates after its first `listed`, up to a build that raises, with
/// what the search made of each. None from a model whose effects a second expansion repeats
pub(crate) fn later_successors<P: Spec>(
    states: &Discovered<P>,
    table: &Visited,
    parent: &P::St,
    listed: u64,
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
    let words = |s: &P::St| s.as_ref()[..P::words()].to_vec();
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

/// The temporal step from discovery `source` to a state of `words`: the first successor
/// generated with them, else the stuttering step. `None` where neither reaches them
pub(crate) fn edge_to(
    history: &History,
    source: usize,
    from: &[u64],
    words: &[u64],
) -> Option<Edge> {
    let row = history.row_of(source as u64)?;
    let real = row.emissions.iter().find(|e| e.candidate.admission.kept() && e.candidate.state == words);
    match real {
        Some(e) => Some(Edge::Real { occurrence: e.occurrence.clone() }),
        None => (from == words).then_some(Edge::Stutter {}),
    }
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
    let (atom, fault) = raised_atom::<P>(raised)?;
    let words = |s: &P::St| s.as_ref()[..P::words()].to_vec();
    let on = match raised.on {
        AtomOn::State(t) | AtomOn::Step(_, t) => words(&t),
    };
    let edge = edge_to(history, source, &words(from), &on)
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

/// The history a stopped search claims: the rows it listed, or where it kept a `trail`, its
/// `last` row and the rows that expanded and discovered `sources`, made again
pub(crate) fn search_evidence<P: Spec>(
    seen: &Discoveries<P>,
    table: &Visited,
    trail: Option<&trail::Trail>,
    last: trail::Last,
    listed: History,
    sources: impl IntoIterator<Item = u64>,
) -> Result<History> {
    match trail {
        None => Ok(listed),
        Some(trail) => trail::Evidence::new(trail, &seen.states, table, last).history(listed.roots, sources),
    }
}
