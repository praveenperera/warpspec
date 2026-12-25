//! Walk original builds, without admitting a single state to a visited set

use std::num::NonZeroUsize;

use super::CheckMode;
use crate::generated::{BuildOutcome, OrderedWalk, Spec, claim_refusal};
use crate::search::pool::Pool;
use crate::search::row::{EncodingOrigin, RowStop, failed_build, invariant_check, pruned_failure, violations};
use color_eyre::eyre::{Result, bail, eyre};
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::WalkStats;
use warpspec_abi::FaultKind;
use warpspec_abi::walk::{EmissionCounter, Rng, StepRule, visiting_order};
use warpspec_abi::wire::claim::{
    ConstraintKind, ExpansionFault, Initial, Path, Predicate, Progress, SearchExit, SimulationExit, Step,
    SuccessorCheck, WalkEnd, WalkRequest,
};

struct Candidate<St> {
    state: St,
    step: Step,
    outcome: BuildOutcome,
}

fn builds<P: Spec>(cur: &P::St) -> Result<Vec<Candidate<P::St>>> {
    let mut replay = EmissionCounter::default();
    let mut candidates = Vec::new();
    let mut damaged = false;
    let result = P::ordered_builds(cur, &mut |b| {
        let Some(&action) = P::meta().tlc_action_ids.get(b.slot as usize) else {
            damaged = true;
            return true;
        };
        if b.copies == 0 || action == warpspec_abi::NO_SLOT {
            damaged = true;
            return true;
        }
        for copy in 0..b.copies {
            let Some(occurrence) = replay.next(action, b.slot, b.cursor, copy) else {
                damaged = true;
                return true;
            };
            let step = Step {
                occurrence,
                state: b.state.as_ref()[..P::words()].to_vec(),
            };
            candidates.push(Candidate {
                state: *b.state,
                step,
                outcome: b.outcome,
            });
        }
        false
    });
    if damaged
        || !matches!(result, OrderedWalk::Walked(n) if n != u32::MAX && n as usize == candidates.len())
    {
        bail!("invalid simulation build evidence");
    }
    Ok(candidates)
}

/// Whether a draw over `candidates` could differ from the replay's: some of the state's successors
/// may be missing, or it is unknown whether the constraints keep one
fn undrawable<St>(candidates: &[Candidate<St>]) -> bool {
    candidates.iter().enumerate().any(|(i, c)| {
        let fault = match c.outcome {
            BuildOutcome::Kept | BuildOutcome::Pruned { .. } => return false,
            BuildOutcome::Fork => return true,
            BuildOutcome::Failed { fault, .. } => FaultKind::from_code(fault),
        };
        match fault.filter(|kind| kind.raised().is_some()) {
            None => true,
            // the slot's walk ends here, but TLC still draws from the successors past it
            Some(kind) if ConstraintKind::of(kind.stage()).is_some() => true,
            // the replay ends the action here, but the action's later slots were still walked
            Some(_) => candidates[i + 1..]
                .iter()
                .any(|later| later.step.occurrence.action == c.step.occurrence.action),
        }
    })
}

enum End {
    Done { depth: u64 },
    Failed(WalkEnd),
    Declined(&'static str),
}

fn behavior<P: Spec>(
    id: u64,
    w: &WalkRequest,
    mode: CheckMode,
    deadlock: bool,
) -> Result<(u64, End)> {
    let mut rng = Rng::for_trace(w.seed, id);
    let mut retries = Rng::retries(w.seed, id);
    let ordinal = rng.below(P::init().len() as u64);
    let mut cur = P::init()[ordinal as usize];
    let mut path = Path {
        initial: Initial {
            ordinal,
            state: cur.as_ref()[..P::words()].to_vec(),
        },
        steps: Vec::new(),
    };
    let mut generated = 0u64;
    for _ in 0..w.depth.get() {
        let candidates = builds::<P>(&cur)?;
        let mut kept = Vec::new();
        let mut successors = Vec::new();
        let rule = if mode == CheckMode::Generate {
            // a drawn copy alone cannot prove the preceding emissions of its build
            if candidates.iter().any(|c| c.step.occurrence.copy != 0) {
                return Ok((
                    generated,
                    End::Declined("generation with repeated build copies"),
                ));
            }
            if undrawable(&candidates) {
                return Ok((
                    generated,
                    End::Declined("generation where a failed build leaves the choices incomplete"),
                ));
            }
            StepRule::Successor
        } else {
            // ordered_builds stops on the first failing slot, so a multi-action fault
            // cannot establish whether an earlier randomly chosen action would have kept a state
            if w.actions > 1
                && candidates
                    .iter()
                    .any(|c| matches!(c.outcome, BuildOutcome::Failed { .. } | BuildOutcome::Fork))
            {
                return Ok((
                    generated,
                    End::Declined("multi-action simulation fault requires per-action evaluation"),
                ));
            }
            StepRule::Action { actions: w.actions }
        };
        let Some(batches) = visiting_order(
            rule,
            candidates,
            |c| c.step.occurrence.action,
            |c| matches!(c.outcome, BuildOutcome::Kept),
            &mut rng,
            &mut retries,
        ) else {
            bail!("invalid simulation action id");
        };
        for batch in batches {
            for c in batch {
                let stop = match c.outcome {
                    BuildOutcome::Kept => {
                        let Ok(checks) = violations::<P>(mode, false, &c.state) else {
                            return Ok((generated, End::Declined("missing walk invariant evidence")));
                        };
                        successors.push(c.step.clone());
                        kept.push(c);
                        checks.into_iter().next().map(|(which, predicate)| {
                            RowStop::Fault(ExpansionFault::Check(invariant_check(which, Fate::Kept, predicate)))
                        })
                    }
                    BuildOutcome::Pruned { code } => {
                        successors.push(c.step);
                        (code != 0).then(|| pruned_failure::<P>(mode, code))
                    }
                    BuildOutcome::Failed { fault, site } => {
                        Some(failed_build(fault, site, c.step.occurrence))
                    }
                    BuildOutcome::Fork => Some(RowStop::encoding(warpspec_abi::FORK_SITE, EncodingOrigin::Next)),
                };
                if let Some(stop) = stop {
                    let end = match stop {
                        RowStop::Fault(ExpansionFault::Check(SuccessorCheck::Invariant {
                            predicate: Predicate::EncodingOverflow {},
                            ..
                        }))
                        | RowStop::Encoding { .. } => {
                            End::Declined("walk exceeds the compiled encoding")
                        }
                        // the replay of a walk supplies no class
                        RowStop::Fault(ExpansionFault::Check(SuccessorCheck::Unclassified { .. })) => {
                            End::Declined("missing walk fault evidence")
                        }
                        RowStop::Fault(failure) => {
                            // TLC counts the successor a constraint raised on
                            let raised = u64::from(matches!(failure, ExpansionFault::Constraint { .. }));
                            generated = generated
                                .checked_add(successors.len() as u64 + raised)
                                .ok_or_else(|| eyre!("simulation count overflow"))?;
                            End::Failed(WalkEnd::Failure {
                                path,
                                successors,
                                failure,
                            })
                        }
                        RowStop::Refusal(why) => End::Declined(why),
                        RowStop::Damaged(why) => bail!(why),
                        RowStop::Storage(_) | RowStop::Unchecked => {
                            bail!("unexpected simulation stop")
                        }
                    };
                    return Ok((generated, end));
                }
            }
            // TLC stops trying remaining actions once one supplies a kept successor
            if !kept.is_empty() {
                break;
            }
        }
        generated = generated
            .checked_add(successors.len() as u64)
            .ok_or_else(|| eyre!("simulation count overflow"))?;
        if kept.is_empty() {
            if deadlock {
                return Ok((
                    generated,
                    End::Failed(WalkEnd::Failure {
                        path,
                        successors,
                        failure: ExpansionFault::Deadlock,
                    }),
                ));
            }
            break;
        }
        let next = kept.swap_remove(rng.pick(kept.len()));
        cur = next.state;
        path.steps.push(next.step);
    }
    Ok((generated, End::Done { depth: path.steps.len() as u64 }))
}

/// Walks each worker takes at a time, so that one long walk leaves the others something to do
const WALKS: u64 = 4;

/// Consume workers' results in behavior order, including only the first failing prefix
pub(crate) fn search<P: Spec>(
    w: &WalkRequest,
    mode: CheckMode,
    deadlock: bool,
) -> Result<SearchExit> {
    let initial = P::meta().init_generated;
    let mut stats = WalkStats {
        initial,
        generated: initial,
        completed_walks: 0,
        max_depth_reached: 0,
        total_depth: 0,
    };
    let mut start = w.selected_walk.unwrap_or(0);
    let end = w.selected_walk.map_or(w.requested.get(), |id| id + 1);
    // an unbounded later walk must never hold an earlier failure open
    let workers = if w.depth.get() >= i32::MAX as u64 {
        1
    } else {
        (w.workers.get() as usize).min(std::thread::available_parallelism().map_or(1, usize::from))
    };
    let each = if workers == 1 { 1 } else { workers as u64 * WALKS };
    crate::progress::simulated(initial, 0);
    std::thread::scope(|scope| {
    let mut pool = Pool::start(scope, NonZeroUsize::new(workers).unwrap_or(NonZeroUsize::MIN));
    while start < end {
        let limit = end.min(start.saturating_add(each));
        let before = (stats.generated, stats.completed_walks);
        let results = pool.map(workers, (limit - start) as usize, &|_, i| behavior::<P>(start + i as u64, w, mode, deadlock));
        for result in results {
            let (count, end) = result?;
            stats.generated = stats
                .generated
                .checked_add(count)
                .ok_or_else(|| eyre!("simulation count overflow"))?;
            match end {
                End::Done { depth } => {
                    stats.completed_walks += 1;
                    stats.max_depth_reached = stats.max_depth_reached.max(depth);
                    stats.total_depth = stats.total_depth.checked_add(depth)
                        .ok_or_else(|| eyre!("simulation depth overflow"))?;
                }
                End::Failed(end) => return Ok(SearchExit::Simulate(SimulationExit { stats, end })),
                End::Declined(why) => return Ok(claim_refusal(why, Progress::Unavailable)),
            }
        }
        // only accepted behaviors count, as the final totals do
        crate::progress::simulated(stats.generated - before.0, stats.completed_walks - before.1);
        start = limit;
    }
    Ok(SearchExit::Simulate(SimulationExit {
        stats,
        end: WalkEnd::Completed,
    }))
    })
}
