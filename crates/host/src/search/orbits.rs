//! TLC's liveness step on the states a search under SYMMETRY keeps, one of each orbit
//!
//! A path through orbits need not be a behavior, so the verdict on the temporal PROPERTIES
//! comes from [`super::unreduced`]. The step still evaluates their predicates on the states the
//! search keeps and on those they step to, and an error there ends TLC's search

use std::collections::{HashMap, HashSet};
use std::convert::Infallible;

use color_eyre::eyre::{Result, eyre};

use super::frontier::Discovered;
use super::row::check_ordered_walk;
use super::visited::Visited;
use crate::check_order::{NextStateOutcome, walk_next_state_solutions};
use crate::generated::{BuildOutcome, Spec};
use crate::liveness::claim::Next;

/// Whether the search by orbits makes TLC's liveness step
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum OrbitSteps {
    Made,
    /// The model writes registers, which the second search would see
    Undecided,
}

impl OrbitSteps {
    pub(super) fn of<P: Spec>() -> Self {
        let m = P::meta();
        if m.runtime.is_some_and(|rt| rt.one_worker) { Self::Undecided } else { Self::Made }
    }

    /// Whether TLC expands a state again for a tableau node it met too late, which
    /// [`before`] reads every kept state to tell
    pub(super) fn revisits<P: Spec>(self) -> bool {
        self == Self::Made && P::meta().live.solutions.iter().any(|&(_, _, _, nodes)| !nodes.is_empty())
    }
}

/// Words that hold the atoms of a state or of a step
pub(super) fn scratch<P: Spec>() -> Vec<u64> {
    let live = &P::meta().live;
    vec![0; live.state_atoms.max(live.step_atoms).div_ceil(64).max(1)]
}

/// Whether an atom of the step from `s` to `t`, or of `t`, raises. [`step`] tells whether TLC
/// evaluates it
pub(super) fn raises<P: Spec>(s: &P::St, t: &P::St, bits: &mut [u64]) -> bool {
    bits.fill(0);
    if P::live_step(s, t, false, bits) != 0 {
        return true;
    }
    bits.fill(0);
    P::live_state(t, false, bits) != 0
}

/// TLC's liveness step on `from`, `initial` where Init generated it, over `kept`, the
/// successors the constraints kept
pub(super) fn step<P: Spec>(from: &P::St, initial: bool, kept: &[(u32, P::St)]) -> Result<Next<P::St>> {
    step_on::<P>(from, initial, kept.iter().map(|(_, t)| *t))
}

fn step_on<P: Spec>(from: &P::St, initial: bool, kept: impl Iterator<Item = P::St> + Clone) -> Result<Next<P::St>> {
    let mut bits = scratch::<P>();
    if !kept.clone().chain([*from]).any(|t| raises::<P>(from, &t, &mut bits)) {
        return Ok(Next::Passed);
    }
    // TLC's set of successors tells the states of one orbit apart
    let mut seen = HashSet::new();
    let next: Vec<P::St> = kept.chain([*from]).filter(|t| seen.insert(t.as_ref().to_vec())).collect();
    Ok(match walk_next_state_solutions::<P, Infallible>(from, initial, &next, |_| Ok(None))? {
        NextStateOutcome::Ok => Next::Passed,
        NextStateOutcome::Atom(raised) => Next::Atom(raised),
        NextStateOutcome::Early(never) => match never {},
    })
}

/// What TLC's liveness step may have met before the error a search by orbits met
pub(super) enum Before {
    Raised,
    Violated,
}

impl Before {
    pub(super) fn why(&self) -> &'static str {
        match self {
            Self::Raised => "an error on a state the SYMMETRY merges, which TLC's liveness step may meet before the one found",
            Self::Violated => "a finite counterexample through orbits, which TLC's liveness step may meet beside the error found",
        }
    }
}

/// What TLC may have met before this search's error, as it expanded one of the first `rows`
/// discoveries again from another state of its orbit. TLC does so while it steps from a
/// discovery, for an orbit it has stepped from by then, and for those the state leads to. Reads
/// each such state once, of which TLC expands those a new tableau node needs
pub(super) fn before<P: Spec>(states: &Discovered<P>, table: &Visited, roots: usize, rows: usize) -> Result<Option<Before>> {
    if P::meta().runtime.is_some() {
        return Ok(Some(Before::Raised));
    }
    let mut met: HashSet<Vec<u64>> = HashSet::new();
    let mut others: Vec<P::St> = Vec::new();
    let mut again: Vec<P::St> = Vec::new();
    // a later step reaches through every orbit an earlier one does, so a state met needs no
    // second look on the way back
    for row in (0..rows).rev() {
        let mut next = successors::<P>(&states.get(row)?)?.0;
        loop {
            for t in next {
                let stepped = table.find(table.key::<P>(&t))?.is_some_and(|id| id as usize <= row);
                if stepped && met.insert(t.as_ref().to_vec()) {
                    again.push(t);
                }
            }
            let Some(s) = again.pop() else { break };
            let failed;
            (next, failed) = successors::<P>(&s)?;
            if is_kept(states, table, &s)? {
                continue;
            }
            if failed {
                return Ok(Some(Before::Raised));
            }
            match step_on::<P>(&s, false, next.iter().copied())? {
                Next::Passed => {}
                Next::Atom(_) | Next::Safety { .. } => return Ok(Some(Before::Raised)),
            }
            others.push(s);
        }
    }
    if !P::meta().live.has_safety_temporal() {
        return Ok(None);
    }
    Ok(reaches_sink(states, table, roots.min(rows), rows, others)?.then_some(Before::Violated))
}

/// Whether a path through orbits leads a tableau to the end of a finite counterexample on one
/// of the first `rows` discoveries, `roots` of them initial. Each orbit steps as the state the
/// search kept and as those of `others` in it, more paths than TLC's graph has
fn reaches_sink<P: Spec>(states: &Discovered<P>, table: &Visited, roots: usize, rows: usize, others: Vec<P::St>) -> Result<bool> {
    let live = &P::meta().live;
    let orbit = |s: &P::St| -> Result<Option<usize>> { Ok(table.find(table.key::<P>(s))?.map(|id| id as usize)) };
    let mut members: HashMap<usize, Vec<P::St>> = HashMap::new();
    for s in others {
        let id = orbit(&s)?.ok_or_else(|| eyre!("checker error: a state of no orbit the search kept"))?;
        members.entry(id).or_default().push(s);
    }
    let mut bits = scratch::<P>();
    for (&(_, nodes, _), &sink) in live.checks.iter().zip(live.safety_sinks) {
        let Ok(sink) = usize::try_from(sink) else { continue };
        if sink >= nodes.len() {
            continue;
        }
        let mut holds = |s: &P::St| -> Option<Vec<usize>> {
            bits.fill(0);
            if P::live_state(s, false, &mut bits) != 0 {
                return None;
            }
            let bit = |a: u32| (bits[a as usize / 64] >> (a % 64)) & 1 != 0;
            Some((0..nodes.len()).filter(|&n| nodes[n].1.iter().all(|&l| bit(l >> 2) == (l & 1 != 0))).collect())
        };
        let mut reached: HashSet<(usize, usize)> = HashSet::new();
        let mut open: Vec<(usize, usize)> = Vec::new();
        for id in 0..roots {
            let Some(nodes_held) = holds(&states.get(id)?) else { return Ok(true) };
            open.extend(nodes_held.into_iter().filter(|&n| nodes[n].0).map(|n| (id, n)));
        }
        while let Some((id, node)) = open.pop() {
            if id >= rows || !reached.insert((id, node)) {
                continue;
            }
            if node == sink {
                return Ok(true);
            }
            let kept = states.get(id)?;
            for s in std::iter::once(&kept).chain(members.get(&id).into_iter().flatten()) {
                let (next, _) = successors::<P>(s)?;
                for t in next.iter().chain([s]) {
                    let Some(held) = holds(t) else { return Ok(true) };
                    let Some(to) = orbit(t)? else { continue };
                    let step = held.into_iter().filter(|&n| nodes[node].2.contains(&(n as u32)));
                    open.extend(step.map(|n| (to, n)).filter(|pair| !reached.contains(pair)));
                }
            }
        }
    }
    Ok(false)
}

/// Whether the search kept `s` itself for its orbit
fn is_kept<P: Spec>(states: &Discovered<P>, table: &Visited, s: &P::St) -> Result<bool> {
    let Some(id) = table.find(table.key::<P>(s))? else { return Ok(false) };
    Ok(states.get(id as usize)?.as_ref() == s.as_ref())
}

/// The successors of `s` the constraints keep, and whether computing them failed past those
fn successors<P: Spec>(s: &P::St) -> Result<(Vec<P::St>, bool)> {
    let (mut kept, mut failed, mut built) = (Vec::new(), false, 0u64);
    let walked = P::ordered_builds(s, &mut |b| {
        built = built.saturating_add(u64::from(b.copies));
        match b.outcome {
            BuildOutcome::Kept => kept.push(*b.state),
            BuildOutcome::Intermediate | BuildOutcome::Pruned { .. } => {}
            BuildOutcome::Failed { .. } | BuildOutcome::Fork => failed = true,
        }
        failed
    });
    if !failed {
        check_ordered_walk(walked, built).map_err(|why| eyre!("checker error: {why} in the liveness step of an orbit"))?;
    }
    Ok((kept, failed))
}
