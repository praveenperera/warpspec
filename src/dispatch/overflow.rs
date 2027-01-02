//! How a compiled search reached an invariant whose evaluation left the compiled encoding
//!
//! Such a claim is no answer: the interpreter may take the check over, and a check that requires
//! the engine stops with the path. Every claim is classified here before the interpreter binds
//! it, since replaying an overflow finds no failure and would call the claim damaged

use crate::report::{OverflowEnd, OverflowPath};
use warpspec_abi::TrapReason;
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::ClosingTotals;
use warpspec_abi::wire::CheckpointReport;
use warpspec_abi::wire::claim::{
    Admission, BfsExit, Check, Checkpoint, DfidExit, Discovery, Dispatch, Emission, ExitClaim,
    ExpansionExit, ExpansionFault, ExpansionStop, InitExit, InitFault, InitialCheck, Predicate,
    SearchExit, SuccessorCheck,
};
use warpspec_interp::{InitCount, PackedModel, Stats, Stop};

pub(super) struct InvariantOverflow<'c> {
    pub(super) which: &'c Check,
    pub(super) reason: Option<TrapReason>,
    pub(super) path: OverflowPath<'c>,
}

/// The check that left the encoding, on a state this `fate` settled
struct Overflowed<'c> {
    which: &'c Check,
    fate: Fate,
    reason: Option<TrapReason>,
}

impl<'c> Overflowed<'c> {
    fn by(which: &'c Check, fate: Fate, predicate: &Predicate) -> Option<Self> {
        match *predicate {
            Predicate::EncodingOverflow { reason } => Some(Self {
                which,
                fate,
                reason,
            }),
            Predicate::Violated {} | Predicate::Raised { .. } | Predicate::Unclassified {} => None,
        }
    }

    fn of_init(failure: &'c InitFault) -> Option<Self> {
        match failure {
            InitFault::Check(InitialCheck::Invariant {
                which,
                fate,
                predicate,
            }) => Self::by(which, *fate, predicate),
            InitFault::Check(
                InitialCheck::Constraint { .. }
                | InitialCheck::View { .. }
                | InitialCheck::Atom { .. }
                | InitialCheck::Property { .. },
            )
            | InitFault::Generation(_)
            | InitFault::Incomplete(_) => None,
        }
    }

    fn of_step(failure: &'c ExpansionFault) -> Option<Self> {
        match failure {
            ExpansionFault::Check(SuccessorCheck::Invariant {
                which,
                fate,
                predicate,
            }) => Self::by(which, *fate, predicate),
            ExpansionFault::Check(
                SuccessorCheck::Constraint { .. }
                | SuccessorCheck::ActionConstraint { .. }
                | SuccessorCheck::View { .. }
                | SuccessorCheck::Unclassified { .. }
                | SuccessorCheck::ActionProperty { .. },
            )
            | ExpansionFault::Next { .. }
            | ExpansionFault::SuccessorUnassigned { .. }
            | ExpansionFault::Constraint { .. }
            | ExpansionFault::Fingerprint { .. }
            | ExpansionFault::Deadlock => None,
        }
    }

    fn at(self, path: OverflowPath<'c>) -> InvariantOverflow<'c> {
        InvariantOverflow {
            which: self.which,
            reason: self.reason,
            path,
        }
    }
}

/// The invariant whose evaluation left the compiled encoding, its optional typed trap reason,
/// and the claim's path to the state it failed on, when that is how the claim's search ended
pub(super) fn invariant_overflow<'c>(
    claim: &'c ExitClaim,
    package: &dyn PackedModel,
) -> Result<Option<InvariantOverflow<'c>>, Stop> {
    match claim.outcome() {
        SearchExit::Bfs(BfsExit::InitFailure(e)) | SearchExit::Dfid(DfidExit::InitFailure(e)) => {
            Overflowed::of_init(&e.failure)
                .map(|found| {
                    let path = initial_path(e, found.fate)?;
                    Ok(found.at(path))
                })
                .transpose()
        }
        SearchExit::Bfs(BfsExit::ExpansionFailure(e))
        | SearchExit::Dfid(DfidExit::ExpansionFailure(e)) => Overflowed::of_step(&e.failure)
            .map(|found| {
                let path = history_path(claim, package, e, found.fate)?;
                Ok(found.at(path))
            })
            .transpose(),
        SearchExit::Bfs(BfsExit::ExpansionStop(e)) => Overflowed::of_step(&e.failure)
            .map(|found| {
                let path = stop_path(claim, package, e, found.fate)?;
                Ok(found.at(path))
            })
            .transpose(),
        SearchExit::Bfs(
            BfsExit::Finished { .. }
            | BfsExit::TemporalNext(_)
            | BfsExit::TemporalNextStop(_)
            | BfsExit::SafetyTemporal(_)
            | BfsExit::SafetyTemporalStop(_)
            | BfsExit::Lasso(_)
            | BfsExit::LassoStop(_)
            | BfsExit::OrbitsRaised(_)
            | BfsExit::Paused(_),
        )
        | SearchExit::Dfid(DfidExit::Finished { .. })
        | SearchExit::Startup(_)
        | SearchExit::Continue(_)
        | SearchExit::Simulate(_)
        | SearchExit::Stopped(_) => Ok(None),
    }
}

fn broken() -> Stop {
    Stop::Fault("a malformed encoding overflow claim".into())
}

fn initial_path(exit: &InitExit, fate: Fate) -> Result<OverflowPath<'_>, Stop> {
    let (last, before) = exit.checked.split_last().ok_or_else(broken)?;
    let state = last.state.clone();
    let (states, end) = match fate {
        Fate::Kept => (vec![state], OverflowEnd::Last),
        Fate::Pruned => {
            let earlier = before
                .iter()
                .filter(|c| matches!(c.admission, Admission::Pruned));
            let index = earlier.count();
            (vec![], OverflowEnd::PrunedInitial { index, state })
        }
        // a seen state was checked when it was first found
        Fate::Seen => return Err(broken()),
    };
    Ok(OverflowPath {
        states,
        steps: vec![],
        end,
    })
}

fn history_path<'c>(
    claim: &'c ExitClaim,
    package: &dyn PackedModel,
    exit: &'c ExpansionExit,
    fate: Fate,
) -> Result<OverflowPath<'c>, Stop> {
    if !package.matches_slots(claim) {
        return Err(broken());
    }
    let history = &exit.history;
    let last = history.rows.len().checked_sub(1).ok_or_else(broken)?;
    let failing = history.rows[last].emissions.last().ok_or_else(broken)?;
    // the discovery chain from the failing row's parent back to its root
    let mut states = vec![];
    let mut steps = vec![];
    let mut row = last;
    loop {
        let id = usize::try_from(history.rows.get(row).ok_or_else(broken)?.parent)
            .map_err(|_| broken())?;
        match claim.discovery(id).ok_or_else(broken)? {
            Discovery::Root(i) => {
                states.push(history.roots.get(i).ok_or_else(broken)?.state.clone());
                break;
            }
            Discovery::Successor {
                row: parent,
                emission,
            } => {
                let step = history
                    .rows
                    .get(parent)
                    .and_then(|r| r.emissions.get(emission))
                    .ok_or_else(broken)?;
                states.push(step.candidate.state.clone());
                steps.push(&step.occurrence);
                row = parent;
            }
        }
    }
    states.reverse();
    steps.reverse();
    ended(states, steps, failing, fate)
}

fn stop_path<'c>(
    claim: &'c ExitClaim,
    package: &dyn PackedModel,
    stop: &'c ExpansionStop,
    fate: Fate,
) -> Result<OverflowPath<'c>, Stop> {
    if !package.matches_slots(claim) {
        return Err(broken());
    }
    let path = &stop.path;
    let failing = path.last.emissions.last().ok_or_else(broken)?;
    let states = std::iter::once(&path.root_state)
        .chain(path.steps.iter().map(|step| &step.state))
        .cloned()
        .collect();
    let steps = path.steps.iter().map(|step| &step.occurrence).collect();
    ended(states, steps, failing, fate)
}

/// The path through `states` to the `failing` successor of its last one
fn ended<'c>(
    mut states: Vec<Vec<u64>>,
    mut steps: Vec<&'c warpspec_abi::wire::claim::Occurrence>,
    failing: &'c Emission,
    fate: Fate,
) -> Result<OverflowPath<'c>, Stop> {
    let state = failing.candidate.state.clone();
    let end = match fate {
        Fate::Kept => {
            states.push(state);
            steps.push(&failing.occurrence);
            OverflowEnd::Last
        }
        Fate::Pruned => OverflowEnd::PrunedSuccessor {
            step: &failing.occurrence,
            state,
        },
        // a seen state was checked when it was first found
        Fate::Seen => return Err(broken()),
    };
    Ok(OverflowPath { states, steps, end })
}

/// The counts of the search saved `at` a checkpoint, timed over every run it took
pub(super) fn stats_so_far(
    at: &Checkpoint,
    saved: &CheckpointReport,
    dispatch: Option<Dispatch>,
) -> Stats {
    let level = at.frontier;
    Stats {
        init: Some(InitCount {
            generated: level.initial,
            distinct: at.roots,
        }),
        generated: level.generated,
        distinct: level.distinct,
        depth: level.level.get(),
        queue: level.width.get(),
        widest_level: 0,
        workers: None,
        dispatch,
        seconds: saved.seconds_total.unwrap_or_default(),
    }
}

/// The compiled search's counts where its claim stopped
pub(super) fn stats_at(claim: &ExitClaim) -> Result<Stats, Stop> {
    let ClosingTotals::Bfs(t) = claim.unverified_totals() else {
        return Err(Stop::Fault(
            "an encoding overflow claim without totals".into(),
        ));
    };
    let (initial, widest) = claim.history_widths();
    Ok(Stats {
        init: Some(InitCount {
            generated: t.initial,
            distinct: initial,
        }),
        generated: t.generated,
        distinct: t.distinct,
        depth: t.diameter,
        queue: t.queue,
        widest_level: widest,
        workers: None,
        dispatch: claim.dispatch(),
        seconds: claim.seconds(),
    })
}
