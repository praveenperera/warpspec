//! TLC's liveness step on the states a search under SYMMETRY keeps, one of each orbit
//!
//! A path through orbits need not be a behavior, so the verdict on the temporal PROPERTIES
//! comes from [`super::unreduced`]. The step still evaluates their predicates on the states the
//! search keeps and on those they step to, and an error there ends TLC's search

use std::collections::HashSet;
use std::convert::Infallible;

use color_eyre::eyre::{Report, Result, eyre};

use super::frontier::Discovered;
use super::lineage::Lineage;
use super::row::check_ordered_walk;
use super::visited::Visited;
use crate::check_order::{AtomRaised, NextStateOutcome, walk_next_state_solutions};
use crate::generated::{BuildOutcome, Spec};
use crate::liveness::claim::Next;

pub(super) mod finite;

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

    /// Whether TLC expands a state again for a tableau node it met too late, or ends its search
    /// at a finite counterexample, which [`before`] and [`finite`] read every kept state to tell
    pub(super) fn revisits<P: Spec>(self) -> bool {
        let live = &P::meta().live;
        self == Self::Made && (live.has_safety_temporal() || live.solutions.iter().any(|&(_, _, _, nodes)| !nodes.is_empty()))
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
    let next = distinct::<P>(kept, from);
    Ok(match walk_next_state_solutions::<P, Infallible>(from, initial, &next, |_| Ok(None))? {
        NextStateOutcome::Ok => Next::Passed,
        NextStateOutcome::Atom(raised) => Next::Atom(raised),
        NextStateOutcome::Early(never) => match never {},
    })
}

/// The states TLC's liveness step on `from` steps to: `kept`, then `from` itself. TLC's set of
/// them tells the states of one orbit apart
fn distinct<P: Spec>(kept: impl Iterator<Item = P::St>, from: &P::St) -> Vec<P::St> {
    let mut seen = HashSet::new();
    kept.chain([*from]).filter(|t| seen.insert(t.as_ref().to_vec())).collect()
}

/// What TLC's liveness step may have met before the error a search by orbits met
pub(super) enum Before<St> {
    /// A temporal atom raised on a state the SYMMETRY merges
    Atom(AtomRaised<St>),
    /// Something else failed there
    Failed,
    Violated,
}

/// Whether TLC ends a search no error stopped before it steps from the last state, at a path
/// through the kept states, `roots` of them initial, that violates a temporal PROPERTY
pub(super) fn ends_early<P: Spec>(states: &Discovered<P>, table: &Visited, lineage: &Lineage, roots: usize) -> Result<bool> {
    let Some(ended) = finite::first::<P>(states, table, roots)? else { return Ok(false) };
    Ok(ended.row + 1 < states.len() && finite::ends_badly::<P>(states, lineage, ended.check, &ended.path)?)
}

/// The refusal of a search by orbits whose answer `before` leaves open
pub(super) fn unsettled<St>(before: &Before<St>) -> Report {
    let why = match before {
        Before::Atom(_) | Before::Failed => "an error on a state the SYMMETRY merges, which TLC's liveness step may meet before the one found",
        Before::Violated => "a finite counterexample through orbits, which TLC's liveness step meets before the error found",
    };
    crate::HostStop::unsupported(why).into()
}

/// What TLC may have met before this search's error, as it expanded one of the first `rows`
/// discoveries again from another state of its orbit. TLC does so while it steps from a
/// discovery, for an orbit it has stepped from by then, and for those the state leads to. Reads
/// each such state once, of which TLC expands those a new tableau node needs
pub(super) fn before<P: Spec>(states: &Discovered<P>, table: &Visited, rows: usize) -> Result<Option<Before<P::St>>> {
    if P::meta().runtime.is_some() {
        return Ok(Some(Before::Failed));
    }
    let mut met: HashSet<Vec<u64>> = HashSet::new();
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
                return Ok(Some(Before::Failed));
            }
            match step_on::<P>(&s, false, next.iter().copied())? {
                Next::Passed => {}
                Next::Atom(raised) => return Ok(Some(Before::Atom(raised))),
                Next::Safety { .. } => return Ok(Some(Before::Failed)),
            }
        }
    }
    Ok(None)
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
