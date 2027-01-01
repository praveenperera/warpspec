//! The host's goals for the shared trace search, and the host path each one reached

use super::*;
use std::collections::BTreeMap;
use color_eyre::eyre::{Result, bail, eyre};
use crate::generated::{Failed, Spec};
use warpspec_trace::{End as SharedEnd, Goal, Keep, PrunedEnd as SharedPruned, Reached as SearchReached, reconstruct_goals};
use super::expand::{HostExpand, StopPolicy};
use super::walk::path_through_with;

/// The goal a target asks the shared search for, `test` its code's predicate; a target only
/// rendered, never searched for, admits no state
fn goal_of<'a>(target: Target, checks: PrunedChecks, test: &'a dyn Fn(u32) -> bool) -> Goal<'a> {
    match (target, target.inv_filter()) {
        (Target::Deadlock, _) => Goal::Deadlock,
        (Target::Overflow, _) => Goal::Overflow,
        (_, Some((_, kept, pruned))) => Goal::Invariant {
            kept: kept.then_some(test),
            pruned: (pruned && checks == PrunedChecks::Checked).then_some(test),
        },
        (_, None) => Goal::Invariant { kept: None, pruned: None },
    }
}

/// Why the trace search stopped before it found a target
pub(crate) use warpspec_trace::Missed as SearchFailure;

/// The host path the shared search reached for `target`, each step's slot named under the
/// registers the search expanded its state with; an error where the search kept no path
fn host_path<P: Spec>(x: &HostExpand<P>, target: Target, r: SearchReached, limit: u64) -> Result<Path<P::St>> {
    let place = r.last.as_ref().map(|l| l.place);
    let Some(found) = r.path else {
        return Err(eyre!(SearchFailure::Limit(limit)));
    };
    if let SharedEnd::Pruned(SharedPruned::Init(j)) = found.end {
        return Ok(pruned_init(target, j));
    }
    let states: Vec<P::St> = found.states.iter().map(|w| P::load(w)).collect();
    let regs: Vec<Option<BTreeMap<i64, i64>>> = states.iter().map(|s| x.regs_of(s).cloned()).collect();
    let writes = crate::generated::writes_registers::<P>();
    let path = path_through_with::<P>(target, states, place, writes, |j| {
        if let Some(Some(r)) = regs.get(j) {
            crate::rt::restore(r);
        }
    })?;
    match (found.end, r.code) {
        (SharedEnd::Pruned(SharedPruned::Successor { .. }), Some(code)) => ends_pruned::<P>(path, code),
        (SharedEnd::Pruned(SharedPruned::Successor { .. }), None) => Err(eyre!("a pruned successor the search met with no code")),
        (SharedEnd::Last | SharedEnd::Overflow(..), _) => Ok(path),
        (SharedEnd::Pruned(SharedPruned::Init(_)), _) => unreachable!("handled above"),
    }
}

/// Finds a shortest path to a state that fails as `target` says, keeping at most `limit`
/// states, and buffering at most `limit` successors of a level, on `threads` workers.
/// A state failing the reported invariant ends the path even when another invariant fails
/// at the same depth: the run may have stopped on it before it saw the rest of its level
pub fn reconstruct<P: Spec>(target: Target, checks: PrunedChecks, threads: usize, limit: u64) -> Result<Path<P::St>> {
    reconstruct_all::<P>(&[target], checks, threads, limit).pop().expect("one path per target")
}

/// `reconstruct` for each of `targets` in one search of `warpspec_trace`'s, which runs to the
/// depth of the deepest; a path per target, in order, or why that target has none
pub fn reconstruct_all<P: Spec>(targets: &[Target], checks: PrunedChecks, threads: usize, limit: u64) -> Vec<Result<Path<P::St>>> {
    // no progress report shows the stopped search as running while its trace is built
    crate::progress::pause();
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    let codes: Vec<u32> = targets.iter().map(|t| t.inv_filter().map_or(0, |(c, _, _)| c)).collect();
    let tests: Vec<Box<dyn Fn(u32) -> bool>> = codes.iter().map(|&c| Box::new(move |code| code == c) as Box<dyn Fn(u32) -> bool>).collect();
    let goals: Vec<Goal<'_>> = targets.iter().zip(&tests).map(|(&t, test)| goal_of(t, checks, &**test)).collect();
    let mut x = HostExpand::<P>::new(threads, true, false, StopPolicy::for_targets(targets, checks, limit));
    let found = match reconstruct_goals(&mut x, &goals, Keep::Paths(limit)) {
        Ok(found) => found,
        Err(e) => {
            let why = e.to_string();
            return targets.iter().map(|_| Err(eyre!("{why}"))).collect();
        }
    };
    targets
        .iter()
        .zip(found)
        .map(|(&target, r)| match r {
            Ok(r) => host_path::<P>(&x, target, r, limit),
            Err(why) => Err(eyre!(why)),
        })
        .collect()
}

/// How the first state the search reaches with a successor that overflows or fails to
/// evaluate fails, found as `reconstruct` finds it but keeping only the level it expands, so a
/// run that prints no trace, or whose trace passes `--trace-limit`, still tells a false Assert
/// and another evaluation error from an overflow; None when the model does not say which
/// slot failed, or the search never reaches such a state
pub fn overflow_fault<P: Spec>(threads: usize, checks: PrunedChecks) -> Option<Failed> {
    overflow_stop::<P>(threads, checks, false).0
}

/// Like [`overflow_fault`], and when `deadlock` is true also reports whether expanding that
/// failing state failed before Next generated any successor (kept or pruned), which causes TLC
/// to check that state for a deadlock and run its POSTCONDITIONs
pub fn overflow_stop<P: Spec>(threads: usize, checks: PrunedChecks, deadlock: bool) -> (Option<Failed>, bool) {
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    let mut x = HostExpand::<P>::new(threads, false, true, StopPolicy::General { check_kept: false });
    let reached = match reconstruct_goals(&mut x, &[Goal::Overflow], Keep::Frontier) {
        Ok(mut found) => found.pop().and_then(Result::ok),
        // the host expands on the CPU and never fails, so only a contradiction of its own lands here
        Err(e) => panic!("the host's expansion contradicts the shared trace search: {e}"),
    };
    let Some(SearchReached { last: Some(last), .. }) = reached else {
        return (None, false);
    };
    let s = P::load(&last.state);
    // the slot that fails reads the registers the search expanded the state with
    if let Some(r) = x.regs_of(&s) {
        crate::rt::restore(r);
    }
    let then_deadlocked = deadlock && raised_before_any_successor::<P>(&s, last.depth + 1);
    crate::rt::expand_begin();
    let fault = P::overflow_action(&s, checks).and_then(|a| a.failed());
    (fault, then_deadlocked)
}

/// The first state, in TLC's order, that fails any invariant, found frontier-only
#[derive(Debug)]
pub(crate) enum FirstInv<St> {
    /// An initial state, kept or pruned, fails with this code
    Initial(u32),
    /// A successor the search keeps fails with this code
    Kept(u32),
    /// A successor of `parent` that CONSTRAINT or ACTION_CONSTRAINT prunes fails with `code`
    /// at 1-based TLC `level`
    Pruned { code: u32, parent: St, level: u64 },
}

impl<St> FirstInv<St> {
    pub(crate) fn code(&self) -> u32 {
        match *self {
            Self::Initial(c) | Self::Kept(c) | Self::Pruned { code: c, .. } => c,
        }
    }
}

/// The first failure [`first_inv_event`] found, with the path to it where the caller asked
/// for one
#[derive(Debug)]
pub(crate) struct Settled<St> {
    pub(crate) first: FirstInv<St>,
    /// The path to `first`: None where none was asked for or `first` is an initial state,
    /// which `reconstruct` reaches without exploring, and an error once the levels passed the
    /// trace limit
    pub(crate) path: Option<Result<Path<St>>>,
}


/// The first state, kept or pruned, that fails any invariant in TLC's breadth-first emission
/// order, whatever its code, found by `warpspec_trace`'s search. A search's level reports the
/// lowest code it saw, while TLC stops at the first failing state it meets: a pruned
/// successor that raises an error in a later invariant before a kept one violates an earlier
/// invariant stops TLC on the error. Without `trace_limit` only the frontier is kept, so a run
/// without a trace settles it too. With it, the levels are kept for the path to the failure,
/// under `reconstruct`'s limits, so no third search finds that path; once they pass the limit
/// only the frontier is, and the failure is still settled. None when no state fails
pub(crate) fn first_inv_event<P: Spec>(checks: PrunedChecks, threads: usize, trace_limit: Option<u64>) -> Result<Option<Settled<P::St>>> {
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    let any_pruned = |c: u32| c != 0 && crate::generated::PrunedFail::parse(c).invariant_code() != 0;
    let wants = |c: u32| checks == PrunedChecks::Checked && any_pruned(c);
    if let Some(code) = crate::generated::first_init_failure::<P>(wants) {
        return Ok(Some(Settled { first: FirstInv::Initial(code), path: None }));
    }
    let kept = |c: u32| c != 0;
    let goal = Goal::Invariant { kept: Some(&kept), pruned: (checks == PrunedChecks::Checked).then_some(&any_pruned as &dyn Fn(u32) -> bool) };
    let keep = match trace_limit {
        Some(limit) => Keep::Settle(limit),
        None => Keep::Frontier,
    };
    // Init's failures are settled above, so its states are not checked a second time
    let stop = StopPolicy::SingleInv {
        code: None,
        kept: true,
        kept_stops: true,
        pruned: checks == PrunedChecks::Checked,
        limit: trace_limit.map(|l| usize::try_from(l).unwrap_or(usize::MAX)),
    };
    let mut x = HostExpand::<P>::new(threads, false, trace_limit.is_none(), stop);
    let reached = match reconstruct_goals(&mut x, &[goal], keep) {
        Ok(mut found) => found.pop().expect("one result per goal"),
        Err(e) => bail!("{e}"),
    };
    let r = match reached {
        Ok(r) => r,
        Err(SearchFailure::Unreached(_)) => return Ok(None),
        Err(SearchFailure::Limit(limit)) => bail!("the first failure's search passed a limit of {limit} states it never sets"),
    };
    let (Some(code), Some(last)) = (r.code, r.last.clone()) else {
        bail!("the first failure's search ended at no failing state");
    };
    let limit = trace_limit.unwrap_or(u64::MAX);
    match r.end {
        SharedEnd::Pruned(SharedPruned::Successor { .. }) => {
            let path = trace_limit.map(|_| host_path::<P>(&x, Target::PrunedInvariant(code), r, limit));
            Ok(Some(Settled { first: FirstInv::Pruned { code, parent: P::load(&last.state), level: last.depth as u64 + 2 }, path }))
        }
        SharedEnd::Last => {
            let path = trace_limit.map(|_| host_path::<P>(&x, Target::KeptInvariant(code), r, limit));
            Ok(Some(Settled { first: FirstInv::Kept(code), path }))
        }
        SharedEnd::Pruned(SharedPruned::Init(_)) | SharedEnd::Overflow(..) => bail!("the first failure's search ended past Init's settled failures"),
    }
}
