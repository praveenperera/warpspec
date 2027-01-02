//! One step of a random walk: which successors TLC's simulator builds, in what order it checks
//! them, and which of them it may go on from
//!
//! A model that calls TLC's runtime takes its step as TLC does, each action walked alone and each
//! successor checked as it is built, since what one prints or writes the next may read. A walk runs
//! the constraints of a successor as it builds it, before its invariants, and TLC's simulator after
//! them, so what the constraints did waits for the invariants

use color_eyre::eyre::{Result, bail, eyre};
use warpspec_abi::FaultKind;
use warpspec_abi::check_order::Fate;
use warpspec_abi::walk::{EmissionCounter, Rng, StepRule, visiting_order};
use warpspec_abi::wire::claim::{ConstraintKind, ExpansionFault, Step, WalkRequest};
use warpspec_abi::wire::envelope::WalkFound;

use super::super::CheckMode;
use super::{Checks, DRAWS};

use crate::generated::{BuildOutcome, OrderedBuild, OrderedWalk, Spec};
use crate::rt::{self, ActionCut, CheckUses, Readings, RuntimeMeta, Taking};
use crate::search::row::{
    EncodingOrigin, RowStop, check_ordered_walk, failed_build, invariant_check, pruned_failure, violations,
};

const MULTI_ACTION: &str = "multi-action simulation fault requires per-action evaluation";
const GENERATED: &str = "generation whose choices print or write TLC registers, where TLC evaluates only those it tries";
const RAISED: &str = "a random walk to a successor whose CONSTRAINT raises and whose invariants use TLC's registers or prints";
const SHARED: &str = "a random walk of a CONSTRAINT and an invariant that share a TLC register";
const UNKNOWN: &str = "a random walk of a model that does not say what its actions print";

pub(super) struct Candidate<St> {
    pub(super) state: St,
    pub(super) step: Step,
    outcome: BuildOutcome,
}

/// The successors a step visited, in order, up to the one that stops the walk
pub(super) struct Tried<St> {
    pub(super) successors: Vec<Step>,
    /// Those the constraints kept
    pub(super) kept: Vec<Candidate<St>>,
    pub(super) stop: Option<Halt>,
}

/// Why a step visits no further successor
pub(super) enum Halt {
    Row(RowStop),
    /// The interpreter walks the behavior
    HandOver(WalkFound),
}

impl From<RowStop> for Halt {
    fn from(stop: RowStop) -> Self {
        Self::Row(stop)
    }
}

/// The choices of one behavior
pub(super) struct Draws {
    pub(super) rng: Rng,
    pub(super) retries: Rng,
}

/// The step from `cur`, a state of `level`
pub(super) fn step<P: Spec>(
    cur: &P::St,
    level: u64,
    w: &WalkRequest,
    checks: Checks<'_>,
    bits: &mut [u64],
    draws: &mut Draws,
) -> Result<Tried<P::St>> {
    let Some(runtime) = P::meta().runtime else {
        return Tried::of::<P>(builds::<P>(cur)?, cur, w, checks, bits, draws);
    };
    rt::set_level(level);
    rt::expand_begin();
    if checks.mode == CheckMode::Generate {
        chosen::<P>(cur, level, w, checks, runtime, bits, draws)
    } else {
        by_action::<P>(cur, w, checks, runtime, bits, draws)
    }
}

impl<St: Copy + AsRef<[u64]>> Tried<St> {
    fn new() -> Self {
        Self { successors: Vec::new(), kept: Vec::new(), stop: None }
    }

    fn declined(why: &'static str) -> Self {
        Self { stop: Some(RowStop::Refusal(why).into()), ..Self::new() }
    }

    fn undecided() -> Self {
        Self { stop: Some(Halt::HandOver(WalkFound::Undecided)), ..Self::new() }
    }

    /// Visits `candidates`, every successor of `cur`, as the simulator does
    fn of<P: Spec<St = St>>(
        candidates: Vec<Candidate<St>>,
        cur: &St,
        w: &WalkRequest,
        checks: Checks<'_>,
        bits: &mut [u64],
        draws: &mut Draws,
    ) -> Result<Self> {
        let mode = checks.mode;
        // TLC draws the action it tries first, and under -generate the successor it checks first
        if w.refuse_draws && candidates.len() > 1 && (w.actions > 1 || mode == CheckMode::Generate) {
            return Ok(Self::declined(DRAWS));
        }
        let rule = if mode == CheckMode::Generate {
            // a drawn copy alone cannot prove the preceding emissions of its build
            if candidates.iter().any(|c| c.step.occurrence.copy != 0) {
                return Ok(Self::undecided());
            }
            if undrawable(&candidates) {
                return Ok(Self::undecided());
            }
            StepRule::Successor
        } else {
            // ordered_builds stops on the first failing slot, so a multi-action fault
            // cannot establish whether an earlier randomly chosen action would have kept a state
            if w.actions > 1 && candidates.iter().any(|c| matches!(c.outcome, BuildOutcome::Failed { .. } | BuildOutcome::Fork)) {
                return Ok(Self::undecided());
            }
            StepRule::Action { actions: w.actions }
        };
        let batches = visiting_order(
            rule,
            candidates,
            |c| c.step.occurrence.action,
            |c| matches!(c.outcome, BuildOutcome::Kept),
            &mut draws.rng,
            &mut draws.retries,
        )
        .ok_or_else(|| eyre!("invalid simulation action id"))?;
        let mut tried = Self::new();
        for batch in batches {
            for c in batch {
                if let Err(stop) = tried.visit::<P>(cur, checks, bits, c) {
                    tried.stop = Some(stop);
                    return Ok(tried);
                }
            }
            // TLC stops trying remaining actions once one supplies a kept successor
            if !tried.kept.is_empty() {
                break;
            }
        }
        Ok(tried)
    }

    /// Checks the next successor the step visits
    fn visit<P: Spec<St = St>>(
        &mut self,
        cur: &St,
        checks: Checks<'_>,
        bits: &mut [u64],
        c: Candidate<St>,
    ) -> Result<(), Halt> {
        let mode = checks.mode;
        match c.outcome {
            BuildOutcome::Intermediate => unreachable!("no candidate"),
            BuildOutcome::Kept => {
                let violated = violations::<P>(mode, false, &c.state).map_err(|stop| match stop {
                    RowStop::Trap(_) | RowStop::Refusal(_) | RowStop::Damaged(_) => stop,
                    RowStop::Storage(_) | RowStop::Fault(_) | RowStop::Encoding { .. } | RowStop::Unchecked => {
                        RowStop::Refusal("missing walk invariant evidence")
                    }
                })?;
                let stop = match violated.into_iter().next() {
                    Some((which, predicate)) => {
                        Err(RowStop::Fault(ExpansionFault::Check(invariant_check(which, Fate::Kept, predicate))).into())
                    }
                    None => match checks.failed_action::<P>(cur, &c.state, bits) {
                        Some(found) => Err(Halt::HandOver(found)),
                        None => Ok(()),
                    },
                };
                self.successors.push(c.step.clone());
                self.kept.push(c);
                stop
            }
            BuildOutcome::Pruned { code } => {
                self.successors.push(c.step);
                if code == 0 { Ok(()) } else { Err(pruned_failure::<P>(mode, code).into()) }
            }
            BuildOutcome::Failed { fault, site } => Err(failed_build(fault, site, c.step.occurrence).into()),
            BuildOutcome::Fork => Err(RowStop::encoding(warpspec_abi::FORK_SITE, EncodingOrigin::Next, None).into()),
        }
    }

    /// [`Self::visit`] on the successor a walk just built, where the checks it ran as it did so
    /// use TLC's runtime as `uses` says
    fn visit_built<P: Spec<St = St>>(
        &mut self,
        cur: &St,
        checks: Checks<'_>,
        bits: &mut [u64],
        uses: CheckUses,
        c: Candidate<St>,
    ) -> Result<(), Halt> {
        let raised = matches!(c.outcome, BuildOutcome::Failed { fault, .. } if raised_by_constraint(fault));
        if raised && uses.invariants {
            return Err(RowStop::Refusal(RAISED).into());
        }
        let checked = rt::checking(|| self.visit::<P>(cur, checks, bits, c));
        if checked.is_ok() || raised { rt::check_next() } else { rt::fail_next() }
        checked
    }
}

fn raised_by_constraint(fault: u32) -> bool {
    FaultKind::from_code(fault).is_some_and(|kind| ConstraintKind::of(kind.stage()).is_some())
}

/// Every successor of `cur`, in the order a walk builds them
fn builds<P: Spec>(cur: &P::St) -> Result<Vec<Candidate<P::St>>> {
    let mut replay = EmissionCounter::default();
    let mut candidates = Vec::new();
    let mut built = 0u32;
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
        built = built.saturating_add(b.copies);
        if b.outcome == BuildOutcome::Intermediate { return false; }
        rt::generated(true);
        for copy in 0..b.copies {
            let Some(c) = candidate::<P>(&mut replay, action, &b, copy) else {
                damaged = true;
                return true;
            };
            candidates.push(c);
        }
        false
    });
    if damaged
        || !matches!(result, OrderedWalk::Walked(n) if n != u32::MAX && n == built)
    {
        bail!("invalid simulation build evidence");
    }
    Ok(candidates)
}

fn candidate<P: Spec>(replay: &mut EmissionCounter, action: u32, b: &OrderedBuild<'_, P::St>, copy: u32) -> Option<Candidate<P::St>> {
    let occurrence = replay.next(action, b.slot, b.cursor, copy)?;
    let step = Step { occurrence, state: b.state.as_ref()[..P::words()].to_vec() };
    Some(Candidate { state: *b.state, step, outcome: b.outcome })
}

/// Whether a draw over `candidates` could differ from the replay's: some of the state's successors
/// may be missing, or it is unknown whether the constraints keep one
fn undrawable<St>(candidates: &[Candidate<St>]) -> bool {
    candidates.iter().enumerate().any(|(i, c)| {
        let fault = match c.outcome {
            BuildOutcome::Intermediate | BuildOutcome::Kept | BuildOutcome::Pruned { .. } => return false,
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

/// The effects of TLC's action `action`, where `through` holds the last of each slot
fn cut(ids: &[u32], through: &[u32], action: u32) -> ActionCut {
    let first = ids.iter().position(|id| *id == action);
    let last = ids.iter().rposition(|id| *id == action);
    let at = |slot: Option<usize>| slot.and_then(|slot| through.get(slot)).copied().unwrap_or(0);
    ActionCut { after: at(first.and_then(|first| first.checked_sub(1))), last: at(last) }
}

/// Tries the actions in the order drawn, up to the first that keeps a successor
fn by_action<P: Spec>(
    cur: &P::St,
    w: &WalkRequest,
    checks: Checks<'_>,
    runtime: RuntimeMeta,
    bits: &mut [u64],
    draws: &mut Draws,
) -> Result<Tried<P::St>> {
    if w.refuse_draws && w.actions > 1 {
        return Ok(Tried::declined(DRAWS));
    }
    let Some(effects) = runtime.recovery else { return Ok(Tried::declined(UNKNOWN)) };
    let ids = P::meta().tlc_action_ids;
    rt::expanding(Taking::InvariantsFirst, || {
        let mut tried = Tried::<P::St>::new();
        for action in draws.rng.action_order(w.actions as usize) {
            let action = u32::try_from(action)?;
            let mut replay = EmissionCounter::default();
            let mut visited = 0u64;
            let walked = rt::through_action(cut(ids, effects.through, action), || P::ordered_builds(cur, &mut |b| {
                visited = visited.saturating_add(u64::from(b.copies));
                let Some(&of) = ids.get(b.slot as usize) else {
                    tried.stop = Some(RowStop::Damaged("missing TLC action evidence").into());
                    return true;
                };
                if of != action {
                    rt::generated(false);
                    // an action TLC has not drawn fails, and ends the walk before the one it drew
                    let ends = of < action && matches!(b.outcome, BuildOutcome::Failed { .. } | BuildOutcome::Fork);
                    if ends {
                        tried.stop = Some(RowStop::Refusal(MULTI_ACTION).into());
                    }
                    return ends || of > action;
                }
                if b.outcome == BuildOutcome::Intermediate { return false; }
                for copy in 0..b.copies {
                    rt::generated(true);
                    tried.stop = match candidate::<P>(&mut replay, action, &b, copy) {
                        Some(c) => tried.visit_built::<P>(cur, checks, bits, effects.checks, c).err(),
                        None => Some(RowStop::Damaged("TLC actions out of order").into()),
                    };
                    if tried.stop.is_some() { return true; }
                }
                false
            }));
            if let Err(why) = check_ordered_walk(walked, visited) {
                bail!(why);
            }
            if tried.stop.is_some() || !tried.kept.is_empty() { break; }
        }
        if rt::collided() {
            tried.stop = Some(RowStop::Refusal(SHARED).into());
        }
        Ok(tried)
    })
}

/// The one successor `-generate` draws. TLC evaluates the choices it tries and no other, so only
/// a step with at most one has effects the draws do not decide
fn chosen<P: Spec>(
    cur: &P::St,
    level: u64,
    w: &WalkRequest,
    checks: Checks<'_>,
    runtime: RuntimeMeta,
    bits: &mut [u64],
    draws: &mut Draws,
) -> Result<Tried<P::St>> {
    let Some(effects) = runtime.recovery else { return Ok(Tried::declined(UNKNOWN)) };
    let (built, refused, read) = Readings::at(level).lend(|| (builds::<P>(cur), rt::refused(), rt::read_lent()));
    if !refused && !(read && effects.checks.constraints) {
        return Tried::of::<P>(built?, cur, w, checks, bits, draws);
    }
    if w.actions > 1 {
        return Ok(Tried::declined(GENERATED));
    }
    rt::expanding(Taking::InvariantsFirst, || {
        let built = rt::through_action(ActionCut::ALL, || builds::<P>(cur))?;
        let mut tried = Tried::new();
        let mut built = built.into_iter();
        let (only, more) = (built.next(), built.next());
        if more.is_some() {
            return Ok(Tried::declined(GENERATED));
        }
        if let Some(only) = only {
            tried.stop = tried.visit_built::<P>(cur, checks, bits, effects.checks, only).err();
        }
        if rt::collided() {
            tried.stop = Some(RowStop::Refusal(SHARED).into());
        }
        Ok(tried)
    })
}
