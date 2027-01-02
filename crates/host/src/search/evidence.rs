//! What a stop needs to prove itself: the paths, steps and rows its claim names

use std::collections::HashMap;

use color_eyre::eyre::{Report, Result, bail, ensure, eyre};
use warpspec_abi::{CapacityKind, StopReason};
use warpspec_abi::walk::EmissionCounter;
use warpspec_abi::wire::RowInputs;
use warpspec_abi::wire::claim::{
    Acceptance, Admission, Candidate, Edge, Emission, EngineStop, Expansion, History, Initial, Lasso, Later, Node,
    Passed, Path, Progress, RaisedStep, SearchExit, Standing, Step, Stop, StopPath, ViewTurns, Visit,
};

use super::Discoveries;
use super::frontier::Discovered;
use super::lineage::{self, Lineage, Stem};
use super::row::{ACTIONS_OUT_OF_ORDER, RowStop, check_ordered_walk, named_check, occurrence, raised_atom};
use super::visited::{IndexStop, Visited};
use crate::check_order::{AtomOn, AtomRaised};
use crate::generated::{BuildOutcome, Spec, claim_refusal};
use crate::liveness::claim::{Cycle, Followed};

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
    let mut built = 0u64;
    let mut bad: Option<&'static str> = None;
    let mut later: Vec<(P::St, bool)> = Vec::new();
    let walked = P::ordered_builds(parent, &mut |b| {
        if b.copies == 0 {
            bad = Some("malformed original build evidence");
            return true;
        }
        built = built.saturating_add(u64::from(b.copies));
        let kept = match b.outcome {
            BuildOutcome::Intermediate => return false,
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
    if let Some(why) = bad {
        bail!("checker error: {why}");
    }
    if let Err(why) = check_ordered_walk(walked, built) {
        bail!("checker error: {why} collecting later successors");
    }
    let words = |s: &P::St| s.as_ref()[..P::words()].to_vec();
    if !keep_all {
        return later
            .iter()
            .map(|(state, kept)| {
                let standing = if !kept {
                    Standing::Pruned {}
                } else if table.contains(table.key::<P>(state))? {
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

/// Replays the path to discovery `row`, and keeps what its rows started from for the check
/// that walks it again. Returns what `row` started from
pub(crate) fn stem_to<P: Spec>(
    lineage: &Lineage,
    visited: &Visited,
    row: u64,
    expected: Option<&P::St>,
) -> Result<(Stem<P>, Option<RowInputs>)> {
    let path = lineage.path(row)?;
    let inputs = path.inputs::<P>(lineage)?;
    let stem = lineage::replay::<P>(&path, &inputs, visited, expected)?;
    let last = inputs.last().cloned();
    if last.is_some() {
        crate::rt::propose_path(inputs);
    }
    Ok((stem, last))
}

/// What the rows on the path to the last row of `history` started from, which a depth-first
/// search lists. Nothing for a model that reads nothing of the run
pub(crate) fn listed_inputs<P: Spec>(history: &History) -> Result<Vec<RowInputs>> {
    let Some(runtime) = P::meta().runtime else { return Ok(Vec::new()) };
    let roots = history.roots.iter().filter(|root| root.admission == Admission::New).count() as u64;
    // the discoveries before each row's own, which the rows number in order
    let found = |row: &Expansion| row.emissions.iter().filter(|e| e.candidate.admission == Admission::New).count() as u64;
    let firsts: Vec<u64> = history.rows.iter().scan(roots, |next, row| {
        let first = *next;
        *next += found(row);
        Some(first)
    }).collect();

    let mut row = history.rows.len().checked_sub(1).ok_or_else(|| eyre!("a depth-first stop of no row"))?;
    let mut path = vec![(row as u64, Vec::new())];
    while history.rows[row].parent >= roots {
        let id = history.rows[row].parent;
        let by = firsts.partition_point(|&first| first <= id) - 1;
        ensure!(by < row, "a depth-first row before the row that found its state");
        let kept = history.rows[by].emissions.iter().filter(|e| e.candidate.admission.kept());
        let new = (0u64..).zip(kept).filter(|(_, e)| e.candidate.admission == Admission::New);
        let earlier = match runtime.one_worker {
            true => new.map(|(kept, _)| kept).take((id - firsts[by]) as usize).collect(),
            false => Vec::new(),
        };
        path.push((by as u64, earlier));
        row = by;
    }
    path.reverse();
    let rows: Vec<u64> = path.iter().map(|&(row, _)| row).collect();
    let registers = crate::rt::registers_before(&rows);
    Ok(registers.into_iter().zip(path)
        .map(|(registers, (_, earlier))| RowInputs { registers: registers.into_iter().collect(), earlier })
        .collect())
}

/// Builds a [`StopPath`] to `parent` by replaying its lineage stem and attaching `emissions`
pub(crate) fn stop_path<P: Spec>(
    lineage: &Lineage,
    visited: &Visited,
    parent: u64,
    expected_parent: Option<&P::St>,
    (intermediates, emissions): (u64, Vec<Emission>),
    before: Passed,
) -> Result<StopPath> {
    let (stem, _) = stem_to::<P>(lineage, visited, parent, expected_parent)?;
    Ok(StopPath {
        root: stem.root,
        root_state: stem.root_state,
        steps: stem.steps,
        last: Expansion { intermediates, parent, visit: Visit::Dequeue, emissions },
        before,
    })
}

/// Replays `state`'s ordered builds for a completed row that discovered no new states (every
/// kept successor is already in the visited set)
pub(crate) fn emissions_all_visited<P: Spec>(
    state: &P::St,
    inputs: Option<&RowInputs>,
    level: u64,
) -> Result<(u64, Vec<Emission>)> {
    let meta = P::meta();
    let mut counter = EmissionCounter::default();
    let mut emissions = Vec::new();
    let mut built = 0u64;
    let mut bad: Option<&'static str> = None;
    let walked = lineage::rehearse_row(inputs, level, || {
        P::ordered_builds(state, &mut |b| {
            if b.copies == 0 {
                bad = Some("malformed original build evidence");
                return true;
            }
            built = built.saturating_add(u64::from(b.copies));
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
                BuildOutcome::Intermediate => return false,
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
        })
    });
    if let Some(why) = bad {
        bail!("checker error: {why}");
    }
    if let Err(why) = check_ordered_walk(walked, built) {
        bail!("checker error: {why} replaying final row");
    }
    Ok((built - emissions.len() as u64, emissions))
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
fn edge_from_state<P: Spec>(
    from: &P::St,
    inputs: Option<&RowInputs>,
    to_words: &[u64],
    level: u64,
) -> Result<Option<Edge>> {
    let meta = P::meta();
    let mut counter = EmissionCounter::default();
    let mut found: Option<Edge> = None;
    let mut built = 0u64;
    let mut bad: Option<&'static str> = None;
    let walked = lineage::rehearse_row(inputs, level, || {
        P::ordered_builds(from, &mut |b| {
            if b.copies == 0 {
                bad = Some("malformed original build evidence");
                return true;
            }
            built = built.saturating_add(u64::from(b.copies));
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
                BuildOutcome::Intermediate => false,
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
        })
    });
    if let Some(why) = bad {
        bail!("checker error: {why}");
    }
    if let Err(why) = check_ordered_walk(walked, built) {
        bail!("checker error: {why} rebuilding temporal edge");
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
            StopReason::CheckerStop | StopReason::CheckerBits | StopReason::InitViewError
            | StopReason::InitEvalError | StopReason::LivenessAtomError | StopReason::LivenessAtomOverflow
            | StopReason::RecountLimit | StopReason::Capacity(_) | StopReason::Usage
            | StopReason::Unsettled | StopReason::TraceRecovery | StopReason::RunnerError => Err(stop.into()),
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
    let limit = match stop {
        IndexStop::Error(e) => return internal(e),
        IndexStop::PastSlots => CapacityKind::TableFull,
        IndexStop::Full(limit) => limit,
        IndexStop::MergedView => return Ok(claim_refusal(
            "--dfid under the cfg's VIEW merged distinct states, whose representative depends on TLC's discovery order",
            Progress::Unavailable,
        )),
    };
    Ok(SearchExit::Stopped(EngineStop { reason: Stop::Capacity { limit }, progress: Progress::Unavailable }))
}

/// The exit a property's evaluation makes that gives no answer of TLC's
pub(super) fn stopped<P: Spec>(seen: &mut Discoveries<P>, stop: RowStop, progress: Progress) -> Result<SearchExit> {
    match stop {
        RowStop::Encoding { site, stage, reason } => {
            seen.encoding = Some(stage.into());
            Ok(SearchExit::Stopped(EngineStop { reason: Stop::Encoding { site, reason, stage: Some(stage) }, progress }))
        }
        RowStop::Damaged(why) => Ok(damaged(why)),
        RowStop::Refusal(why) => Ok(claim_refusal(why, progress)),
        RowStop::Trap(reason) => Ok(SearchExit::Stopped(EngineStop { reason, progress })),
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
    let mut nodes: HashMap<u64, (P::St, u64)> = HashMap::new();
    for &id in ids {
        lineage::resolve_node::<P>(lineage, visited, u64::from(id), &mut nodes)?;
    }
    let words = |s: &P::St| s.as_ref()[..P::words()].to_vec();
    let ordinal = lineage
        .root_ordinal(u64::from(first))
        .ok_or_else(|| eyre!("a finite temporal counterexample starts at a non-root state"))?;
    let mut steps = Vec::with_capacity(ids.len().saturating_sub(1));
    for pair in ids.windows(2) {
        let (from_state, from_level) = nodes[&u64::from(pair[0])];
        let to_words = words(&nodes[&u64::from(pair[1])].0);
        let inputs = lineage::inputs_of::<P>(lineage, u64::from(pair[0]), None)?;
        let Some(Edge::Real { occurrence }) = edge_from_state::<P>(&from_state, inputs.as_ref(), &to_words, from_level)? else {
            bail!("a finite temporal counterexample leaves the search");
        };
        steps.push(Step { occurrence, state: to_words });
    }
    Ok(Path {
        initial: Initial { ordinal, state: words(&nodes[&u64::from(first)].0) },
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
        views: None,
        acceptance: if witnesses.is_empty() { Acceptance::Unconditional {} } else { Acceptance::Sets { witnesses } },
    })
}

/// The claim of a cycle of views, from the concrete states its walk was followed through
pub(crate) fn followed_lasso<P: Spec>(
    property: &str,
    cycle: &Cycle,
    followed: &Followed,
    initial: u64,
) -> Result<Lasso> {
    let targets = followed.nodes[1..].iter().map(|(_, state)| state).chain([&followed.arrival]);
    let mut nodes = Vec::with_capacity(followed.nodes.len());
    for (i, ((tableau, state), to)) in followed.nodes.iter().zip(targets).enumerate() {
        let edge = if state == to {
            Edge::Stutter {}
        } else {
            let was = crate::rt::mute(crate::rt::Mute::All);
            let edge = edge_from_state::<P>(&P::load(state), to, i as u64 + 1);
            crate::rt::mute(was);
            edge?.ok_or_else(|| eyre!("a temporal counterexample leaves the model"))?
        };
        nodes.push(Node { state: state.clone(), tableau: *tableau, edge });
    }
    let witnesses: Vec<u64> = cycle.witnesses.iter().map(|&i| i as u64).collect();
    Ok(Lasso {
        property: named_check(cycle.check, property).ok_or_else(|| eyre!("missing temporal property"))?,
        initial,
        nodes,
        close_to: cycle.close as u64,
        views: Some(ViewTurns { nodes: followed.turn as u64, arrival: followed.arrival.clone() }),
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
    let initial = lineage
        .root_ordinal(u64::from(cycle.nodes[0].0))
        .ok_or_else(|| eyre!("a temporal counterexample starts at a non-root state"))?;
    if let Some(followed) = &cycle.followed {
        return followed_lasso::<P>(property, cycle, followed, initial);
    }
    let mut recovered: HashMap<u64, (P::St, u64)> = HashMap::new();
    for &(id, _) in &cycle.nodes {
        lineage::resolve_node::<P>(lineage, visited, u64::from(id), &mut recovered)?;
    }
    let words = |s: &P::St| s.as_ref()[..P::words()].to_vec();
    let next = |i: usize| if i + 1 == cycle.nodes.len() { cycle.close } else { i + 1 };
    let mut nodes = Vec::with_capacity(cycle.nodes.len());
    for (i, &(id, tableau)) in cycle.nodes.iter().enumerate() {
        let (from_state, from_level) = recovered[&u64::from(id)];
        let to = next(i);
        let to_id = cycle.nodes[to].0;
        let edge = if to_id == id {
            Edge::Stutter {}
        } else {
            let to_words = words(&recovered[&u64::from(to_id)].0);
            let inputs = lineage::inputs_of::<P>(lineage, u64::from(id), None)?;
            edge_from_state::<P>(&from_state, inputs.as_ref(), &to_words, from_level)?
                .ok_or_else(|| eyre!("a temporal counterexample leaves the search"))?
        };
        nodes.push(Node { state: words(&from_state), tableau, edge });
    }
    let witnesses: Vec<u64> = cycle.witnesses.iter().map(|&i| i as u64).collect();
    Ok(Lasso {
        property: named_check(cycle.check, property).ok_or_else(|| eyre!("missing temporal property"))?,
        initial,
        nodes,
        close_to: cycle.close as u64,
        views: None,
        acceptance: if witnesses.is_empty() { Acceptance::Unconditional {} } else { Acceptance::Sets { witnesses } },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Storage;
    use crate::generated::{
        GenSink, InitReplay, LiveMeta, ModelCode, OrderedBuild, OrderedWalk, OverflowAction,
        SpecMeta,
    };
    use crate::search::visited::Numbering;

    const fn empty_live() -> LiveMeta {
        LiveMeta {
            on: false,
            state_atoms: 0,
            step_atoms: 0,
            atom_names: &[],
            fair: &[],
            init: &[],
            action: &[],
            checks: &[],
            tableau: None,
            solutions: &[],
            safety_sinks: &[],
        }
    }

    /// Minimal spec whose `ordered_builds` ends according to `WALK_MODE`:
    /// - `0`: valid walk with 2 kept builds (1st listed, 2nd later)
    /// - `1`: `OrderedWalk::Malformed`
    /// - `2`: `OrderedWalk::Missing`
    /// - `3`: saturated `OrderedWalk::Walked(u32::MAX)`
    /// - `4`: valid early stop on `BuildOutcome::Failed` after a later successor
    /// - 5 through 15: bare overflow followed by the ten packed trap codes
    struct LaterModel<const WALK_MODE: u8>;

    impl<const WALK_MODE: u8> Spec for LaterModel<WALK_MODE> {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "later_model",
                code: ModelCode::Generated(b"later_model"),
                check_deadlock: true,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &[],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: empty_live(),
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }

        fn init() -> &'static [Self::St] {
            static INIT: [[u64; 1]; 1] = [[0]];
            &INIT
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: GenSink<Self::St>>(_: &Self::St, _: bool, _: &mut K) -> u32 {
            0
        }

        fn invariants_hold(_: &Self::St) -> u32 {
            0
        }

        fn fingerprint(s: &Self::St) -> u64 {
            (s[0] + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s).rotate_left(17)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }

        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }

        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }

        fn decode_var(s: &Self::St, _: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[0] as i64))
        }

        fn fmt_var(s: &Self::St, _: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[0].to_string());
            Ok(())
        }

        fn traced_successors(_: &Self::St, _: &mut dyn FnMut(u32, &Self::St)) {}

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            bail!("no pruned")
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            bail!("no pruned")
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            bail!("no pruned")
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            bail!("no pruned")
        }

        fn overflow_action(_: &Self::St, _: crate::trace::PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: crate::trace::PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            bail!("no overflow")
        }

        fn ordered_builds(
            _: &Self::St,
            visit: &mut dyn FnMut(crate::generated::OrderedBuild<'_, Self::St>) -> bool,
        ) -> OrderedWalk {
            match WALK_MODE {
                0 => {
                    let s1 = [1];
                    let s2 = [2];
                    let _ = visit(OrderedBuild { slot: 0, copies: 1, cursor: &[0], outcome: BuildOutcome::Kept, state: &s1 });
                    let _ = visit(OrderedBuild { slot: 0, copies: 1, cursor: &[1], outcome: BuildOutcome::Kept, state: &s2 });
                    OrderedWalk::Walked(2)
                }
                1 => OrderedWalk::Malformed,
                2 => OrderedWalk::Missing,
                3 => {
                    let s1 = [1];
                    let _ = visit(OrderedBuild { slot: 0, copies: 1, cursor: &[0], outcome: BuildOutcome::Kept, state: &s1 });
                    OrderedWalk::Walked(u32::MAX)
                }
                4 => {
                    let s1 = [1];
                    let s2 = [2];
                    let s3 = [3];
                    let _ = visit(OrderedBuild { slot: 0, copies: 1, cursor: &[0], outcome: BuildOutcome::Kept, state: &s1 });
                    let _ = visit(OrderedBuild { slot: 0, copies: 1, cursor: &[1], outcome: BuildOutcome::Kept, state: &s2 });
                    let stopped = visit(OrderedBuild {
                        slot: 0,
                        copies: 1,
                        cursor: &[2],
                        outcome: BuildOutcome::Failed { fault: 0, site: 1 },
                        state: &s3,
                    });
                    assert!(stopped);
                    OrderedWalk::Walked(3)
                }
                5..=15 => {
                    let fault = warpspec_abi::FAULT_OVERFLOW | (u32::from(WALK_MODE - 5) << warpspec_abi::FAULT_TRAP_SHIFT);
                    visit(OrderedBuild {
                        slot: 0, copies: 1, cursor: &[], outcome: BuildOutcome::Failed { fault, site: 7 }, state: &[1],
                    });
                    OrderedWalk::Walked(1)
                }
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn later_successors_rejects_malformed_and_missing_walks() {
        let storage = Storage::default().resolve().unwrap();

        let states0 = Discovered::<LaterModel<0>>::new(None).unwrap();
        let table0 = Visited::new::<LaterModel<0>>(&storage, Numbering::KeysAlone).unwrap();
        let ok = later_successors::<LaterModel<0>>(&states0, &table0, &[0], 1, false).unwrap();
        assert_eq!(ok.len(), 1);
        assert_eq!(ok[0].state, vec![2]);

        let states4 = Discovered::<LaterModel<4>>::new(None).unwrap();
        let table4 = Visited::new::<LaterModel<4>>(&storage, Numbering::KeysAlone).unwrap();
        let stopped = later_successors::<LaterModel<4>>(&states4, &table4, &[0], 1, false).unwrap();
        assert_eq!(stopped.len(), 1);
        assert_eq!(stopped[0].state, vec![2]);

        let states1 = Discovered::<LaterModel<1>>::new(None).unwrap();
        let table1 = Visited::new::<LaterModel<1>>(&storage, Numbering::KeysAlone).unwrap();
        let err_malformed = later_successors::<LaterModel<1>>(&states1, &table1, &[0], 1, false).unwrap_err();
        assert!(format!("{err_malformed:#}").contains("malformed"), "{err_malformed:#}");

        let states2 = Discovered::<LaterModel<2>>::new(None).unwrap();
        let table2 = Visited::new::<LaterModel<2>>(&storage, Numbering::KeysAlone).unwrap();
        let err_missing = later_successors::<LaterModel<2>>(&states2, &table2, &[0], 1, false).unwrap_err();
        assert!(format!("{err_missing:#}").contains("missing"), "{err_missing:#}");

        let states3 = Discovered::<LaterModel<3>>::new(None).unwrap();
        let table3 = Visited::new::<LaterModel<3>>(&storage, Numbering::KeysAlone).unwrap();
        let err_sat = later_successors::<LaterModel<3>>(&states3, &table3, &[0], 1, false).unwrap_err();
        assert!(format!("{err_sat:#}").contains("missing"), "{err_sat:#}");
    }

    fn check_trap<const MODE: u8>(expected: Option<warpspec_abi::TrapReason>) {
        use crate::generated::{ClaimSearch, Fault, WithModel};
        use crate::search::row::{EncodingOrigin, Rows, ordered_row};
        use warpspec_abi::check_order::CheckMode;
        use warpspec_abi::wire::claim::{Encoding, ExecutionId, ExitClaim, Request, Search, StartupId, TrapStage};
        use warpspec_abi::TrapClass;

        let model = LaterModel::<MODE>::meta().name;
<<<<<<< HEAD
        let storage = Storage { graph: Some(warpspec_abi::wire::graph::GraphDetail::Edges), workers: Some(std::num::NonZeroUsize::MIN), ..Storage::default() };
||||||| 3e86a7b80
        let storage = Storage { graph: true, workers: Some(std::num::NonZeroUsize::MIN), ..Storage::default() };
=======
        let storage = Storage { graph: true, workers: Some(std::num::NonZeroUsize::MIN), ..Storage::default() }.resolve().unwrap();
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        let request = Request {
            startup: StartupId::fresh(), execution: ExecutionId::fresh(), encoding: Encoding::Scalar,
            model: model.to_owned().try_into().unwrap(), words: std::num::NonZeroU64::MIN,
            deadlock: true, liveness: false, seen_states: false, search: Search::Bfs,
        };
        let mut rows = Rows {
            mode: CheckMode::Bfs, deadlock: true, properties: &LaterModel::<MODE>::meta().live,
            liveness: false, max_set_size: None, listed: true, events: vec![], bits: vec![0], log: Default::default(),
        };
        let mut seen = Discoveries::<LaterModel<MODE>>::new(&storage).unwrap();
        let mut table = Visited::new::<LaterModel<MODE>>(&storage, Numbering::Numbered).unwrap();
        let row = ordered_row(&mut rows, &mut seen, &mut table, None, 0, &[0], Visit::Dequeue, |visit| {
            LaterModel::<MODE>::ordered_builds(&[0], &mut |build| {
                let BuildOutcome::Failed { fault, .. } = build.outcome else { panic!() };
                let decoded = Fault::from_code(fault).unwrap();
                assert_eq!(decoded.code(), fault);
                assert_eq!(decoded.trap_reason(), expected);
                visit(build)
            })
        });
        assert_eq!((row.inserted, rows.log.emitted, rows.log.kept), (0, 0, 0));
        let site = std::num::NonZeroU64::new(7).unwrap();
        let expected_stop = Stop::from_trap_at(site, expected, Some(TrapStage::Next));
        let stop = row.stop.expect("lost trap");
        let limit = expected.is_none_or(warpspec_abi::TrapReason::is_encoding_limit);
        match &stop {
            RowStop::Encoding { site: at, stage, reason } => {
                assert!(limit);
                assert_eq!((*at, *stage, *reason), (site, TrapStage::Next, expected));
            }
            RowStop::Trap(reason) => {
                assert!(!limit);
                assert_eq!(*reason, expected_stop);
            }
            RowStop::Storage(_) | RowStop::Fault(_) | RowStop::Unchecked | RowStop::Damaged(_) | RowStop::Refusal(_) => panic!("lost trap"),
        }
        let evidence = stopped(&mut seen, stop, Progress::Unavailable).unwrap();
        assert_eq!(evidence, SearchExit::Stopped(EngineStop { reason: expected_stop.clone(), progress: Progress::Unavailable }));
        let exit = ClaimSearch { model, request: &request, storage: &storage }.run::<LaterModel<MODE>>().unwrap();
        let bytes = serde_json::to_vec(exit.claim()).unwrap();
        let claim = ExitClaim::decode(&bytes, &request).unwrap();
        let SearchExit::Stopped(actual) = claim.outcome() else { panic!("trap produced an answer") };
        assert_eq!(actual.reason, expected_stop);
        match expected.map(warpspec_abi::TrapReason::class) {
            None | Some(TrapClass::Encoding) => {
                assert_eq!(seen.encoding, Some(EncodingOrigin::Next));
                assert_eq!(actual.progress, Progress::WorkerStop(warpspec_abi::search_counts::WorkerStop {
                    initial: 1, generated: 1, distinct: 1, queue: 0, diameter: 1,
                }));
            }
            Some(TrapClass::Unsupported | TrapClass::Unsettled) => {
                assert_eq!(seen.encoding, None);
                assert_eq!(actual.progress, Progress::Unavailable);
            }
        }
    }

    #[test]
    fn ordered_and_generated_claims_preserve_the_first_trap() {
        use warpspec_abi::TrapReason::*;
        let _runtime = crate::rt::test_support::runtime_alone();
        check_trap::<5>(None);
        check_trap::<6>(Some(Unsupported));
        check_trap::<7>(Some(SetOrder));
        check_trap::<8>(Some(SetCharge));
        check_trap::<9>(Some(MixedKinds));
        check_trap::<10>(Some(OutsideUniverse));
        check_trap::<11>(Some(Capacity));
        check_trap::<12>(Some(IntervalRoom));
        check_trap::<13>(Some(RecursionDepth));
        check_trap::<14>(Some(UnsupportedBuiltin));
        check_trap::<15>(Some(CoupledSymmetry));
    }
}
