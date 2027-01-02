//! Walk original builds, without admitting a single state to a visited set
//!
//! Passing walks run through a lean allocation-free first pass over reused per-worker buffers.
//! Only the first walk that hits a violation, deadlock, fault, or refusal is replayed from its
//! exact seed and trace ID through the ordered path to construct the verified claim evidence

use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};

use super::{ActionFail, CheckMode, eval_action_props, simulator_init_property};
use crate::generated::{BuildOutcome, GenSink, LiveMeta, OrderedWalk, Spec, claim_refusal, claim_unsettled};
use crate::liveness;
use crate::liveness::LiveSpill;
use crate::search::pool::Pool;
use crate::search::row::{
    EncodingOrigin, RowStop, failed_build, invariant_check, named_check, pruned_failure, violations,
};
use color_eyre::eyre::{Result, bail, eyre};
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::WalkStats;
use warpspec_abi::FaultKind;
use warpspec_abi::walk::{EmissionCounter, Rng, StepRule, visiting_order};
use warpspec_abi::wire::claim::{
    Check, ConstraintKind, ExpansionFault, Initial, Path, Predicate, Progress, SearchExit, SimulationExit, Step,
    Stop, SuccessorCheck, TrapStage, WalkEnd, WalkRequest,
};
use warpspec_abi::wire::envelope::{WalkFound, WalkHandoff};

/// Why a run given TLC's `-seed` stops where TLC draws
const DRAWS: &str = "warpspec does not reproduce the draws of TLC's simulator for -seed: run without -seed for warpspec's own random walk";

struct Candidate<St> {
    state: St,
    step: Step,
    outcome: BuildOutcome,
}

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
        || !matches!(result, OrderedWalk::Walked(n) if n != u32::MAX && n == built)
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

enum End {
    Done(Path),
    Failed(WalkEnd),
    /// This invariant raised an error only the interpreter can word
    InvariantRaised(Check),
    /// The interpreter walks the behavior
    HandedOver(WalkFound),
    Declined(&'static str),
    Trap(Stop),
}

/// What the walks check
#[derive(Clone, Copy)]
pub(crate) struct Checks<'a> {
    pub mode: CheckMode,
    pub deadlock: bool,
    /// The PROPERTIES' conjuncts on initial states and steps
    pub properties: &'static LiveMeta,
    /// The budget of the temporal checks on each finished behavior, where there are any
    pub temporal: Option<&'a LiveSpill>,
}

impl Checks<'_> {
    /// The first `[][A]_v` conjunct the step `from -> to` fails
    fn failed_action<P: Spec>(&self, from: &P::St, to: &P::St, bits: &mut [u64]) -> Option<WalkFound> {
        match eval_action_props::<P>(from, to, bits)? {
            ActionFail::Violated(k) => Some(
                named_check(k, self.properties.action[k].0)
                    .map_or(WalkFound::Undecided, WalkFound::ActionProperty),
            ),
            ActionFail::Error(_) => Some(WalkFound::Undecided),
        }
    }

    /// The initial property a kept initial state fails first
    fn failed_init<P: Spec>(&self) -> Option<WalkFound> {
        match simulator_init_property::<P>(self.mode) {
            Ok(None) => None,
            Ok(Some((_, k))) => Some(
                named_check(k, self.properties.init[k].0)
                    .map_or(WalkFound::Undecided, WalkFound::InitialProperty),
            ),
            // the property raised, which the interpreter words
            Err(_) => Some(WalkFound::Undecided),
        }
    }

    /// What the temporal checks find on the finished behavior `path`, none where it passes.
    /// An atom that raises settles nothing: TLC may not read it on this behavior
    fn temporal<P: Spec>(&self, path: &[P::St]) -> Result<Option<WalkFound>> {
        let Some(spill) = self.temporal else {
            return Ok(None);
        };
        match liveness::check_behavior::<P>(path, spill) {
            Ok(None) => Ok(None),
            Ok(Some(violation)) => {
                let property = self.properties.checks[violation.check].0;
                let which = named_check(violation.check, property).ok_or_else(|| eyre!("missing temporal property"))?;
                Ok(Some(WalkFound::TemporalProperty(which)))
            }
            Err(e) if e.downcast_ref::<crate::HostStop>().is_some_and(crate::HostStop::raised_by_an_atom) => {
                Ok(Some(WalkFound::Undecided))
            }
            Err(e) => Err(e),
        }
    }
}

/// What the walks leave the interpreter beside their exit
#[derive(Default)]
pub(crate) struct Left {
    /// The behavior it must walk
    pub handoff: Option<WalkHandoff>,
    /// The completed behaviors, where the request keeps them
    pub behaviors: Vec<Path>,
}

impl Left {
    /// What goes with a stop, whose completed behaviors stand only where the interpreter
    /// walks on from them
    pub(crate) fn of_stop(self) -> Self {
        match self.handoff {
            Some(_) => self,
            None => Self::default(),
        }
    }
}

/// The exit of a run whose initial states the interpreter must judge
pub(crate) fn hand_over_init<P: Spec>(
    w: &WalkRequest,
    found: WalkFound,
    left: &mut Left,
) -> SearchExit {
    hand_over(w.selected_walk.unwrap_or(0), started::<P>(), found, left)
}

fn hand_over(
    behavior: u64,
    before: WalkStats,
    found: WalkFound,
    left: &mut Left,
) -> SearchExit {
    left.handoff = Some(WalkHandoff { behavior, before, found });
    claim_unsettled("the interpreter walks the behavior compiled code left", Progress::Unavailable)
}

/// The totals of a run before its first behavior
fn started<P: Spec>() -> WalkStats {
    let initial = P::meta().init_generated;
    WalkStats { initial, generated: initial, completed_walks: 0, max_depth_reached: 0, total_depth: 0 }
}

/// Replays one walk from `(w.seed, id)` through the ordered path, collecting full claim evidence
fn behavior<P: Spec>(
    id: u64,
    w: &WalkRequest,
    checks: Checks<'_>,
) -> Result<(u64, End)> {
    let Checks { mode, deadlock, .. } = checks;
    let mut bits = vec![0; checks.properties.step_atoms.div_ceil(64).max(1)];
    let mut rng = Rng::for_trace(w.seed, id);
    let mut retries = Rng::retries(w.seed, id);
    let ordinal = rng.below(P::init().len() as u64);
    let mut cur = P::init()[ordinal as usize];
    let mut states = vec![cur];
    let mut path = Path {
        initial: Initial {
            ordinal: u64::from(P::meta().init_replay.place(ordinal as usize)),
            state: cur.as_ref()[..P::words()].to_vec(),
        },
        steps: Vec::new(),
    };
    let mut generated = 0u64;
    for _ in 0..w.depth.get() {
        let candidates = builds::<P>(&cur)?;
        // TLC draws the action it tries first, and under -generate the successor it checks first
        if w.refuse_draws && candidates.len() > 1 && (w.actions > 1 || mode == CheckMode::Generate) {
            return Ok((generated, End::Declined(DRAWS)));
        }
        let mut kept = Vec::new();
        let mut successors = Vec::new();
        let rule = if mode == CheckMode::Generate {
            // a drawn copy alone cannot prove the preceding emissions of its build
            if candidates.iter().any(|c| c.step.occurrence.copy != 0) {
                return Ok((
                    generated,
                    End::HandedOver(WalkFound::Undecided),
                ));
            }
            if undrawable(&candidates) {
                return Ok((
                    generated,
                    End::HandedOver(WalkFound::Undecided),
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
                    End::HandedOver(WalkFound::Undecided),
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
                    BuildOutcome::Intermediate => unreachable!("no candidate"),
                    BuildOutcome::Kept => {
                        let violated = match violations::<P>(mode, false, &c.state) {
                            Ok(violated) => violated,
                            Err(RowStop::Trap(reason)) => {
                                return Ok((generated, End::Trap(reason)));
                            }
                            Err(RowStop::Refusal(why)) => {
                                return Ok((generated, End::Declined(why)));
                            }
                            Err(RowStop::Damaged(why)) => bail!(why),
                            Err(RowStop::Storage(_) | RowStop::Fault(_) | RowStop::Encoding { .. } | RowStop::Unchecked) => {
                                return Ok((
                                    generated,
                                    End::Declined("missing walk invariant evidence"),
                                ));
                            }
                        };
                        let stop = match violated.into_iter().next() {
                            Some((which, predicate)) => {
                                Some(RowStop::Fault(ExpansionFault::Check(invariant_check(which, Fate::Kept, predicate))))
                            }
                            None => match checks.failed_action::<P>(&cur, &c.state, &mut bits) {
                                Some(found) => return Ok((generated, End::HandedOver(found))),
                                None => None,
                            },
                        };
                        successors.push(c.step.clone());
                        kept.push(c);
                        stop
                    }
                    BuildOutcome::Pruned { code } => {
                        successors.push(c.step);
                        (code != 0).then(|| pruned_failure::<P>(mode, code))
                    }
                    BuildOutcome::Failed { fault, site } => {
                        Some(failed_build(fault, site, c.step.occurrence))
                    }
                    BuildOutcome::Fork => {
                        Some(RowStop::encoding(warpspec_abi::FORK_SITE, EncodingOrigin::Next, None))
                    }
                };
                if let Some(stop) = stop {
                    let end = match stop {
                        RowStop::Fault(ExpansionFault::Check(SuccessorCheck::Invariant {
                            predicate: Predicate::EncodingOverflow { reason: Some(trap) },
                            ..
                        })) => End::Trap(Stop::from_trap_at(
                            std::num::NonZeroU64::new(warpspec_abi::NO_SITE).unwrap(),
                            Some(trap), Some(TrapStage::Invariant),
                        )),
                        RowStop::Encoding { site, reason: Some(trap), stage } => {
                            End::Trap(Stop::from_trap_at(site, Some(trap), Some(stage)))
                        }
                        RowStop::Fault(ExpansionFault::Check(SuccessorCheck::Invariant {
                            predicate: Predicate::EncodingOverflow { reason: None }, ..
                        })) | RowStop::Encoding { reason: None, .. } => End::Declined("walk exceeds the compiled encoding"),
                        RowStop::Fault(ExpansionFault::Check(SuccessorCheck::ActionProperty {
                            which,
                            predicate,
                            ..
                        })) => End::HandedOver(if predicate == (Predicate::Violated {}) {
                            WalkFound::ActionProperty(which)
                        } else {
                            WalkFound::Undecided
                        }),
                        RowStop::Fault(failure) => {
                            // TLC counts the successor a constraint raised on
                            let raised = u64::from(matches!(failure, ExpansionFault::Constraint { .. }));
                            generated = generated
                                .checked_add(successors.len() as u64 + raised)
                                .ok_or_else(|| eyre!("simulation count overflow"))?;
                            match failure {
                                ExpansionFault::Check(SuccessorCheck::Unclassified { which, .. }) => {
                                    End::InvariantRaised(which)
                                }
                                failure => End::Failed(WalkEnd::Failure { path, successors, failure }),
                            }
                        }
                        RowStop::Refusal(why) => End::Declined(why),
                        RowStop::Trap(reason) => End::Trap(reason),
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
        if w.refuse_draws && kept.len() > 1 {
            return Ok((generated, End::Declined(DRAWS)));
        }
        let next = kept.swap_remove(rng.pick(kept.len()));
        cur = next.state;
        path.steps.push(next.step);
        if checks.temporal.is_some() {
            states.push(cur);
        }
    }
    let end = match checks.temporal::<P>(&states)? {
        Some(found) => End::HandedOver(found),
        None => End::Done(path),
    };
    Ok((generated, end))
}

/// Compact build outcome for the lean first pass (failures/forks trigger ordered replay)
#[derive(Clone, Copy)]
enum LeanOutcome {
    Kept,
    Pruned(u32),
}

#[derive(Clone, Copy)]
struct LeanCandidate<St> {
    state: St,
    outcome: LeanOutcome,
}

#[derive(Clone, Copy)]
enum LeanEnd {
    Done { generated: u64, depth: u64 },
    /// Reached a violation, deadlock, fault, refusal, or anomaly: replay through [`behavior`]
    Replay,
}

/// Reused per-worker buffers for the allocation-free first pass, padded to avoid false sharing
#[repr(align(128))]
struct WorkerScratch<St> {
    candidates: Vec<LeanCandidate<St>>,
    /// Contiguous `[start, end)` range in `candidates` for each TLC action (actions arrive in
    /// non-decreasing order from `ordered_builds`)
    ranges: Vec<(usize, usize)>,
    order: Vec<usize>,
    kept: Vec<St>,
    other: Vec<u32>,
    /// The behavior's states, kept only for the temporal checks
    path: Vec<St>,
    /// The step atoms of the step under check
    bits: Vec<u64>,
}

impl<St> WorkerScratch<St> {
    fn new(actions: usize, properties: &LiveMeta) -> Self {
        Self {
            candidates: Vec::new(),
            ranges: vec![(0, 0); actions],
            order: Vec::with_capacity(actions),
            kept: Vec::new(),
            other: Vec::new(),
            path: Vec::new(),
            bits: vec![0; properties.step_atoms.div_ceil(64).max(1)],
        }
    }
}

/// Per-chunk totals written only when a worker completes all walks in that chunk cleanly.
/// Reset by the coordinator before each `pool.run` so idle workers can never double-count stale
/// totals, and completed chunks before a failing walk need not be replayed
#[repr(align(64))]
struct ChunkSlot {
    done: AtomicBool,
    generated: AtomicU64,
    completed: AtomicU64,
    max_depth: AtomicU64,
    total_depth: AtomicU64,
}

impl ChunkSlot {
    fn new() -> Self {
        Self {
            done: AtomicBool::new(false),
            generated: AtomicU64::new(0),
            completed: AtomicU64::new(0),
            max_depth: AtomicU64::new(0),
            total_depth: AtomicU64::new(0),
        }
    }

    fn reset(&mut self) {
        *self.done.get_mut() = false;
        *self.generated.get_mut() = 0;
        *self.completed.get_mut() = 0;
        *self.max_depth.get_mut() = 0;
        *self.total_depth.get_mut() = 0;
    }

    fn store(&self, generated: u64, completed: u64, max_depth: u64, total_depth: u64) {
        self.generated.store(generated, Ordering::Relaxed);
        self.completed.store(completed, Ordering::Relaxed);
        self.max_depth.store(max_depth, Ordering::Relaxed);
        self.total_depth.store(total_depth, Ordering::Relaxed);
        self.done.store(true, Ordering::Relaxed);
    }
}

/// Sink for single-action simulation using the fast `Spec::successors` path
struct SingleActionSink<'a, St> {
    kept: &'a mut Vec<St>,
    generated: u64,
    suspect: bool,
}

impl<St: Copy> GenSink<St> for SingleActionSink<'_, St> {
    #[inline(always)]
    fn generated(&mut self) {
        self.generated += 1;
    }

    #[inline(always)]
    fn emit(&mut self, s: &St) {
        self.kept.push(*s);
    }

    fn overflow(&mut self) {
        self.suspect = true;
    }

    fn pruned(&mut self, code: u32) {
        if code != 0 {
            self.suspect = true;
        }
    }
}

/// Allocation-free first pass for walk `id`. Preserves the exact RNG draw sequence, deadlock,
/// invariant, constraint, fault, and `Generate` refusal checks of [`behavior`]; returns
/// [`LeanEnd::Replay`] on any stop so [`behavior`] builds the full claim evidence
fn behavior_lean<P: Spec>(
    id: u64,
    w: &WalkRequest,
    checks: Checks<'_>,
    scratch: &mut WorkerScratch<P::St>,
) -> LeanEnd {
    if w.keep_behaviors {
        return LeanEnd::Replay;
    }
    let end = lean_steps::<P>(id, w, checks, scratch);
    match end {
        LeanEnd::Done { .. } if !matches!(checks.temporal::<P>(&scratch.path), Ok(None)) => LeanEnd::Replay,
        LeanEnd::Done { .. } | LeanEnd::Replay => end,
    }
}

fn lean_steps<P: Spec>(
    id: u64,
    w: &WalkRequest,
    checks: Checks<'_>,
    scratch: &mut WorkerScratch<P::St>,
) -> LeanEnd {
    let Checks { mode, deadlock, .. } = checks;
    let init = P::init();
    let meta = P::meta();
    let tlc_actions = meta.tlc_action_ids;
    let has_invariants = !meta.invariant_names.is_empty();
    let has_actions = !checks.properties.action.is_empty();
    // whether a kept successor passes its invariants and its step the action properties
    let passes = |from: &P::St, to: &P::St, bits: &mut [u64]| {
        (!has_invariants || P::invariants_hold(to) == 0)
            && (!has_actions || checks.failed_action::<P>(from, to, bits).is_none())
    };
    let recorded = checks.temporal.is_some();
    let generate = mode == CheckMode::Generate;
    let actions = w.actions as usize;
    let single_action_fast = !generate
        && !w.refuse_draws
        && actions == 1
        && !tlc_actions.is_empty()
        && tlc_actions.iter().all(|&a| a == 0)
        && P::ordered_support().is_ok();
    let mono_actions = !generate
        && !w.refuse_draws
        && actions > 1
        && tlc_actions.iter().all(|&a| a < w.actions)
        && tlc_actions.windows(2).all(|pair| pair[0] <= pair[1]);
    let mut rng = Rng::for_trace(w.seed, id);
    let mut retries = Rng::retries(w.seed, id);
    let ordinal = rng.below(init.len() as u64);
    let mut cur = init[ordinal as usize];
    scratch.path.clear();
    if recorded {
        scratch.path.push(cur);
    }
    let mut generated = 0u64;
    let max_depth = w.depth.get();

    if single_action_fast {
        for depth in 0..max_depth {
            scratch.kept.clear();
            let mut sink = SingleActionSink { kept: &mut scratch.kept, generated: 0, suspect: false };
            P::successors(&cur, true, &mut sink);
            let (step_gen, suspect) = (sink.generated, sink.suspect);
            if suspect {
                return LeanEnd::Replay;
            }
            if (has_invariants || has_actions)
                && !scratch.kept.iter().all(|state| passes(&cur, state, &mut scratch.bits))
            {
                return LeanEnd::Replay;
            }
            let Some(next_gen) = generated.checked_add(step_gen) else {
                return LeanEnd::Replay;
            };
            generated = next_gen;
            if scratch.kept.is_empty() {
                if deadlock {
                    return LeanEnd::Replay;
                }
                return LeanEnd::Done { generated, depth };
            }
            let pick = rng.pick(scratch.kept.len());
            cur = scratch.kept[pick];
            if recorded {
                scratch.path.push(cur);
            }
        }
        return LeanEnd::Done { generated, depth: max_depth };
    }

    if mono_actions {
        let mut stack_order = [0usize; 8];
        for depth in 0..max_depth {
            let order: &mut [usize] = if actions <= stack_order.len() {
                let s = &mut stack_order[..actions];
                for (i, slot) in s.iter_mut().enumerate() {
                    *slot = i;
                }
                s
            } else {
                scratch.order.clear();
                scratch.order.extend(0..actions);
                &mut scratch.order
            };
            rng.shuffle(order);
            let first_action = order[0] as u32;

            scratch.candidates.clear();
            scratch.ranges.fill((0, 0));
            let mut prev_action = 0u32;
            let mut total_copies = 0u32;
            let mut need_replay = false;
            let mut first_kept = 0usize;
            let mut first_pruned = 0usize;
            let mut first_state = cur;
            let mut stopped_early = false;

            let result = P::lean_builds(&cur, &mut |slot, copies, outcome, state| {
                let Some(&action) = tlc_actions.get(slot as usize) else {
                    need_replay = true;
                    return true;
                };
                if copies == 0 || action < prev_action {
                    need_replay = true;
                    return true;
                }
                // once the first randomly drawn action succeeded with a kept state, later
                // actions are never visited by TLC's action-first simulator
                if first_kept > 0 && action > first_action {
                    stopped_early = true;
                    return true;
                }
                prev_action = action;
                let Some(next_total) = total_copies.checked_add(copies) else {
                    need_replay = true;
                    return true;
                };
                total_copies = next_total;
                let outcome = match outcome {
                    BuildOutcome::Intermediate => return false,
                    BuildOutcome::Kept => {
                        if action == first_action {
                            first_kept += copies as usize;
                            first_state = *state;
                        }
                        LeanOutcome::Kept
                    }
                    BuildOutcome::Pruned { code } => {
                        if action == first_action {
                            if code != 0 {
                                need_replay = true;
                                return true;
                            }
                            first_pruned += copies as usize;
                        }
                        LeanOutcome::Pruned(code)
                    }
                    BuildOutcome::Failed { .. } | BuildOutcome::Fork => {
                        need_replay = true;
                        return true;
                    }
                };
                let start = scratch.candidates.len();
                let entry = LeanCandidate { state: *state, outcome };
                if copies == 1 {
                    scratch.candidates.push(entry);
                } else {
                    scratch.candidates.resize(start + copies as usize, entry);
                }
                let r = &mut scratch.ranges[action as usize];
                if r.0 == r.1 {
                    r.0 = start;
                }
                r.1 = scratch.candidates.len();
                false
            });
            let walk_ok = match result {
                OrderedWalk::Walked(n) if n != u32::MAX => {
                    if stopped_early { n >= total_copies } else { n == total_copies }
                }
                _ => false,
            };
            if need_replay || !walk_ok {
                return LeanEnd::Replay;
            }

            // fast path: first randomly drawn action produced a single kept successor
            if first_kept == 1 && first_pruned == 0 {
                if !passes(&cur, &first_state, &mut scratch.bits) {
                    return LeanEnd::Replay;
                }
                let Some(next_gen) = generated.checked_add(1) else {
                    return LeanEnd::Replay;
                };
                generated = next_gen;
                cur = first_state;
                if recorded {
                    scratch.path.push(cur);
                }
                continue;
            }

            scratch.kept.clear();
            let mut step_generated = 0u64;
            for &act in order.iter() {
                let (start, end) = scratch.ranges[act];
                if start == end {
                    continue;
                }
                for c in &scratch.candidates[start..end] {
                    match c.outcome {
                        LeanOutcome::Kept => {
                            if !passes(&cur, &c.state, &mut scratch.bits) {
                                return LeanEnd::Replay;
                            }
                            step_generated += 1;
                            scratch.kept.push(c.state);
                        }
                        LeanOutcome::Pruned(code) => {
                            if code != 0 {
                                return LeanEnd::Replay;
                            }
                            step_generated += 1;
                        }
                    }
                }
                if !scratch.kept.is_empty() {
                    break;
                }
            }
            let Some(next_gen) = generated.checked_add(step_generated) else {
                return LeanEnd::Replay;
            };
            generated = next_gen;
            if scratch.kept.is_empty() {
                if deadlock {
                    return LeanEnd::Replay;
                }
                return LeanEnd::Done { generated, depth };
            }
            let pick = rng.pick(scratch.kept.len());
            cur = scratch.kept[pick];
            if recorded {
                scratch.path.push(cur);
            }
        }
        return LeanEnd::Done { generated, depth: max_depth };
    }

    for depth in 0..max_depth {
        scratch.candidates.clear();
        let mut first_action = u32::MAX;
        if !generate {
            scratch.ranges.fill((0, 0));
            scratch.order.clear();
            scratch.order.extend(0..actions);
            rng.shuffle(&mut scratch.order);
            if mono_actions {
                first_action = scratch.order[0] as u32;
            }
        }
        let mut prev_action: Option<u32> = None;
        let mut total_copies = 0u32;
        let mut need_replay = false;
        let mut first_has_kept = false;
        let mut stopped_early = false;
        let result = P::lean_builds(&cur, &mut |slot, copies, outcome, state| {
            let Some(&action) = tlc_actions.get(slot as usize) else {
                need_replay = true;
                return true;
            };
            if copies == 0 || action == warpspec_abi::NO_SLOT {
                need_replay = true;
                return true;
            }
            if prev_action.is_some_and(|prev| prev > action) {
                need_replay = true;
                return true;
            }
            // once the first randomly drawn action succeeded with a kept state, later actions
            // are never visited by TLC's action-first simulator
            if first_has_kept && action > first_action {
                stopped_early = true;
                return true;
            }
            prev_action = Some(action);
            let Some(next_total) = total_copies.checked_add(copies) else {
                need_replay = true;
                return true;
            };
            total_copies = next_total;
            if generate && copies > 1 {
                need_replay = true;
                return true;
            }
            if !generate && (action as usize) >= actions {
                need_replay = true;
                return true;
            }
            let outcome = match outcome {
                BuildOutcome::Intermediate => return false,
                BuildOutcome::Kept => {
                    if action == first_action {
                        first_has_kept = true;
                    }
                    LeanOutcome::Kept
                }
                BuildOutcome::Pruned { code } => LeanOutcome::Pruned(code),
                BuildOutcome::Failed { .. } | BuildOutcome::Fork => {
                    need_replay = true;
                    return true;
                }
            };
            let start = scratch.candidates.len();
            let entry = LeanCandidate { state: *state, outcome };
            if copies == 1 {
                scratch.candidates.push(entry);
            } else {
                scratch.candidates.resize(start + copies as usize, entry);
            }
            if !generate {
                let r = &mut scratch.ranges[action as usize];
                if r.0 == r.1 {
                    r.0 = start;
                }
                r.1 = scratch.candidates.len();
            }
            false
        });
        let walk_ok = match result {
            OrderedWalk::Walked(n) if n != u32::MAX => {
                if stopped_early { n >= total_copies } else { n == total_copies }
            }
            _ => false,
        };
        let drawn = w.refuse_draws && (generate || actions > 1) && scratch.candidates.len() > 1;
        if need_replay || !walk_ok || drawn {
            return LeanEnd::Replay;
        }

        if generate {
            scratch.kept.clear();
            scratch.other.clear();
            for c in &scratch.candidates {
                match c.outcome {
                    LeanOutcome::Kept => scratch.kept.push(c.state),
                    LeanOutcome::Pruned(code) => scratch.other.push(code),
                }
            }
            let pick = rng.pick(scratch.kept.len());
            let mut step_generated = 0u64;
            while let Some(i) = retries.retry(scratch.kept.len(), scratch.other.len()) {
                let code = scratch.other.swap_remove(i);
                if code != 0 {
                    return LeanEnd::Replay;
                }
                step_generated += 1;
            }
            if scratch.kept.is_empty() {
                let Some(next_gen) = generated.checked_add(step_generated) else {
                    return LeanEnd::Replay;
                };
                generated = next_gen;
                if deadlock {
                    return LeanEnd::Replay;
                }
                return LeanEnd::Done { generated, depth };
            }
            let next = scratch.kept[pick];
            if !passes(&cur, &next, &mut scratch.bits) {
                return LeanEnd::Replay;
            }
            let Some(next_gen) = generated.checked_add(step_generated + 1) else {
                return LeanEnd::Replay;
            };
            generated = next_gen;
            cur = next;
        } else {
            scratch.kept.clear();
            let mut step_generated = 0u64;
            for &act in &scratch.order {
                let (start, end) = scratch.ranges[act];
                if start == end {
                    continue;
                }
                for c in &scratch.candidates[start..end] {
                    match c.outcome {
                        LeanOutcome::Kept => {
                            if !passes(&cur, &c.state, &mut scratch.bits) {
                                return LeanEnd::Replay;
                            }
                            step_generated += 1;
                            scratch.kept.push(c.state);
                        }
                        LeanOutcome::Pruned(code) => {
                            if code != 0 {
                                return LeanEnd::Replay;
                            }
                            step_generated += 1;
                        }
                    }
                }
                if !scratch.kept.is_empty() {
                    break;
                }
            }
            let Some(next_gen) = generated.checked_add(step_generated) else {
                return LeanEnd::Replay;
            };
            generated = next_gen;
            if scratch.kept.is_empty() {
                if deadlock {
                    return LeanEnd::Replay;
                }
                return LeanEnd::Done { generated, depth };
            }
            if w.refuse_draws && scratch.kept.len() > 1 {
                return LeanEnd::Replay;
            }
            let pick = rng.pick(scratch.kept.len());
            cur = scratch.kept[pick];
        }
        if recorded {
            scratch.path.push(cur);
        }
    }
    LeanEnd::Done { generated, depth: max_depth }
}

/// Initial walks per worker per batch, growing up to [`MAX_WALKS`] on passing batches so early
/// failures stop promptly while long passing runs amortize pool barriers
const MIN_WALKS: u64 = 64;
const MAX_WALKS: u64 = 4096;
/// Walks between progress reports on a single worker so deep runs stay responsive
const PROGRESS_WALKS: u64 = 256;
/// Maximum walks one worker claims at a time from the shared batch cursor
const GRAIN: usize = 32;

/// Per-batch chunk size: scales down from [`GRAIN`] on short batches so every worker gets at
/// least one chunk whenever `batch_len >= workers`
fn batch_grain(batch_len: usize, workers: usize) -> usize {
    (batch_len / workers.max(1)).clamp(1, GRAIN)
}

fn replay<P: Spec>(
    id: u64,
    w: &WalkRequest,
    checks: Checks<'_>,
    stats: &mut WalkStats,
    left: &mut Left,
) -> Result<Option<SearchExit>> {
    let before = *stats;
    let (count, end) = behavior::<P>(id, w, checks)?;
    stats.generated = stats.generated.checked_add(count).ok_or_else(|| eyre!("simulation count overflow"))?;
    Ok(Some(match end {
        End::Done(path) => {
            let depth = path.steps.len() as u64;
            if w.keep_behaviors {
                left.behaviors.push(path);
            }
            stats.completed_walks += 1;
            stats.max_depth_reached = stats.max_depth_reached.max(depth);
            stats.total_depth = stats.total_depth.checked_add(depth).ok_or_else(|| eyre!("simulation depth overflow"))?;
            return Ok(None);
        }
        End::Failed(end) => SearchExit::Simulate(SimulationExit { stats: *stats, end }),
        End::InvariantRaised(which) => {
            hand_over(id, before, WalkFound::InvariantRaised { which, generated: stats.generated }, left)
        }
        End::HandedOver(found) => hand_over(id, before, found, left),
        End::Declined(why) => claim_refusal(why, Progress::Unavailable),
        End::Trap(reason) => SearchExit::Stopped(warpspec_abi::wire::claim::EngineStop { reason, progress: Progress::Unavailable }),
    }))
}

/// Consume workers' results in behavior order, including only the first failing prefix
pub(crate) fn search<P: Spec>(
    w: &WalkRequest,
    checks: Checks<'_>,
    left: &mut Left,
) -> Result<SearchExit> {
    let properties = checks.properties;
    if let Some(found) = checks.failed_init::<P>() {
        return Ok(hand_over_init::<P>(w, found, left));
    }
    if w.refuse_draws && P::init().len() > 1 {
        return Ok(claim_refusal(DRAWS, Progress::Unavailable));
    }
    let mut stats = started::<P>();
    let initial = stats.initial;
    let mut start = w.selected_walk.unwrap_or(0);
    let end = w.selected_walk.map_or(w.requested.get(), |id| id + 1);
    // an unbounded later walk must never hold an earlier failure open, and kept behaviors are
    // listed in order
    let workers = if w.depth.get() >= i32::MAX as u64 || w.keep_behaviors {
        1
    } else {
        (w.workers.get() as usize).min(std::thread::available_parallelism().map_or(1, usize::from))
    };
    let actions = if checks.mode == CheckMode::Generate { 0 } else { w.actions as usize };
    crate::progress::walks_start(initial);
    if workers == 1 {
        let mut scratch = WorkerScratch::<P::St>::new(actions, properties);
        let mut since_progress = 0u64;
        let mut before = (stats.generated, stats.completed_walks);
        for id in start..end {
            match behavior_lean::<P>(id, w, checks, &mut scratch) {
                LeanEnd::Done { generated, depth } => {
                    stats.generated = stats
                        .generated
                        .checked_add(generated)
                        .ok_or_else(|| eyre!("simulation count overflow"))?;
                    stats.completed_walks += 1;
                    stats.max_depth_reached = stats.max_depth_reached.max(depth);
                    stats.total_depth = stats
                        .total_depth
                        .checked_add(depth)
                        .ok_or_else(|| eyre!("simulation depth overflow"))?;
                }
                LeanEnd::Replay => {
                    if let Some(exit) = replay::<P>(id, w, checks, &mut stats, left)? {
                        return Ok(exit);
                    }
                }
            }
            since_progress += 1;
            if since_progress >= PROGRESS_WALKS {
                crate::progress::simulated(stats.generated - before.0, stats.completed_walks - before.1);
                before = (stats.generated, stats.completed_walks);
                since_progress = 0;
            }
        }
        if since_progress > 0 {
            crate::progress::simulated(stats.generated - before.0, stats.completed_walks - before.1);
        }
        return Ok(SearchExit::Simulate(SimulationExit {
            stats,
            end: WalkEnd::Completed,
        }));
    }

    let mut walks_per_worker = MIN_WALKS;
    let mut scratches: Vec<Mutex<WorkerScratch<P::St>>> =
        (0..workers).map(|_| Mutex::new(WorkerScratch::new(actions, properties))).collect();
    let mut chunks: Vec<ChunkSlot> = Vec::new();
    std::thread::scope(|scope| {
        let mut pool = Pool::start(scope, NonZeroUsize::new(workers).unwrap_or(NonZeroUsize::MIN));
        while start < end {
            let each = workers as u64 * walks_per_worker;
            let limit = end.min(start.saturating_add(each));
            let batch_len = (limit - start) as usize;
            let grain = batch_grain(batch_len, workers);
            let n_chunks = batch_len.div_ceil(grain);
            if chunks.len() < n_chunks {
                chunks.resize_with(n_chunks, ChunkSlot::new);
            }
            // reset every chunk slot on the coordinator before workers enter the batch so a
            // worker that sits out a batch can never contribute stale totals
            for slot in &mut chunks[..n_chunks] {
                slot.reset();
            }
            let before = (stats.generated, stats.completed_walks);
            let next_chunk = AtomicUsize::new(0);
            let cut = AtomicUsize::new(usize::MAX);
            let chunks_ref = &chunks[..n_chunks];
            pool.run(workers.min(n_chunks), &|id| {
                let mut scratch = id.own(&scratches);
                loop {
                    let c = next_chunk.fetch_add(1, Ordering::Relaxed);
                    if c >= n_chunks {
                        return;
                    }
                    let from = c * grain;
                    if from >= cut.load(Ordering::Relaxed) {
                        return;
                    }
                    let to = batch_len.min(from + grain);
                    let mut chunk_gen = 0u64;
                    let mut chunk_comp = 0u64;
                    let mut chunk_max = 0u64;
                    let mut chunk_tot = 0u64;
                    let mut clean = true;
                    for i in from..to {
                        if i >= cut.load(Ordering::Relaxed) {
                            clean = false;
                            break;
                        }
                        match behavior_lean::<P>(start + i as u64, w, checks, &mut scratch) {
                            LeanEnd::Done { generated, depth } => {
                                if let (Some(g), Some(td)) =
                                    (chunk_gen.checked_add(generated), chunk_tot.checked_add(depth))
                                {
                                    chunk_gen = g;
                                    chunk_comp += 1;
                                    chunk_max = chunk_max.max(depth);
                                    chunk_tot = td;
                                } else {
                                    cut.fetch_min(i, Ordering::Relaxed);
                                    clean = false;
                                    break;
                                }
                            }
                            LeanEnd::Replay => {
                                cut.fetch_min(i, Ordering::Relaxed);
                                clean = false;
                                break;
                            }
                        }
                    }
                    if clean {
                        chunks_ref[c].store(chunk_gen, chunk_comp, chunk_max, chunk_tot);
                    } else {
                        return;
                    }
                }
            });
            if cut.load(Ordering::Relaxed) == usize::MAX {
                for slot in &mut chunks[..n_chunks] {
                    debug_assert!(*slot.done.get_mut(), "clean batch left an unfinished chunk");
                    stats.generated = stats
                        .generated
                        .checked_add(*slot.generated.get_mut())
                        .ok_or_else(|| eyre!("simulation count overflow"))?;
                    stats.completed_walks += *slot.completed.get_mut();
                    stats.max_depth_reached = stats.max_depth_reached.max(*slot.max_depth.get_mut());
                    stats.total_depth = stats
                        .total_depth
                        .checked_add(*slot.total_depth.get_mut())
                        .ok_or_else(|| eyre!("simulation depth overflow"))?;
                }
            } else {
                // sum completed chunks directly and replay only incomplete chunks in walk order
                // so the earliest failing walk always wins without re-running completed prefixes
                let scratch = scratches[0].get_mut().unwrap_or_else(PoisonError::into_inner);
                for (c, slot) in chunks[..n_chunks].iter_mut().enumerate() {
                    if *slot.done.get_mut() {
                        stats.generated = stats
                            .generated
                            .checked_add(*slot.generated.get_mut())
                            .ok_or_else(|| eyre!("simulation count overflow"))?;
                        stats.completed_walks += *slot.completed.get_mut();
                        stats.max_depth_reached = stats.max_depth_reached.max(*slot.max_depth.get_mut());
                        stats.total_depth = stats
                            .total_depth
                            .checked_add(*slot.total_depth.get_mut())
                            .ok_or_else(|| eyre!("simulation depth overflow"))?;
                        continue;
                    }
                    let from = c * grain;
                    let to = batch_len.min(from + grain);
                    for i in from..to {
                        let id = start + i as u64;
                        match behavior_lean::<P>(id, w, checks, scratch) {
                            LeanEnd::Done { generated, depth } => {
                                stats.generated = stats
                                    .generated
                                    .checked_add(generated)
                                    .ok_or_else(|| eyre!("simulation count overflow"))?;
                                stats.completed_walks += 1;
                                stats.max_depth_reached = stats.max_depth_reached.max(depth);
                                stats.total_depth = stats
                                    .total_depth
                                    .checked_add(depth)
                                    .ok_or_else(|| eyre!("simulation depth overflow"))?;
                            }
                            LeanEnd::Replay => {
                                if let Some(exit) = replay::<P>(id, w, checks, &mut stats, left)? {
                                    return Ok(exit);
                                }
                            }
                        }
                    }
                }
            }
            // only accepted behaviors count, as the final totals do
            crate::progress::simulated(stats.generated - before.0, stats.completed_walks - before.1);
            start = limit;
            walks_per_worker = (walks_per_worker * 2).min(MAX_WALKS);
        }
        Ok(SearchExit::Simulate(SimulationExit {
            stats,
            end: WalkEnd::Completed,
        }))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::num::NonZeroU64;

    use crate::generated::{InitReplay, LiveMeta, ModelCode, OrderedBuild, OverflowAction, SpecMeta};

    /// Two-action 7-state model; when `FAIL_AT != 0`, triggers an invariant violation once a
    /// walk reaches `x == FAIL_AT` (rare on a deep random walk so failures occur late in a
    /// multi-worker batch)
    struct SimModel<const FAIL_AT: u64>;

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

    impl<const FAIL_AT: u64> Spec for SimModel<FAIL_AT> {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static PASS: SpecMeta = SpecMeta {
                name: "sim_pass",
                code: ModelCode::Generated(b"sim_pass"),
                check_deadlock: true,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &[],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["A", "B"],
                tlc_action_ids: &[0, 1],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: empty_live(),
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            static FAIL: SpecMeta = SpecMeta {
                name: "sim_fail",
                code: ModelCode::Generated(b"sim_fail"),
                invariant_names: &["NotTarget"],
                live: empty_live(),
                ..PASS
            };
            if FAIL_AT == 0 { &PASS } else { &FAIL }
        }

        fn init() -> &'static [Self::St] {
            static INIT: [[u64; 1]; 1] = [[0]];
            &INIT
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            let x = s[0];
            if FAIL_AT == 0 {
                let a = (x + 1) % 7;
                let b = (x + 2) % 7;
                sink.generated();
                sink.emit(&[a]);
                sink.generated();
                sink.emit(&[b]);
                2
            } else {
                // action 0 increments toward FAIL_AT, action 1 resets to 0
                let a = x + 1;
                sink.generated();
                sink.emit(&[a]);
                sink.generated();
                sink.emit(&[0]);
                2
            }
        }

        fn invariants_hold(s: &Self::St) -> u32 {
            u32::from(FAIL_AT != 0 && s[0] == FAIL_AT)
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
            bail!("no pruned successors")
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            bail!("no pruned initial states")
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            bail!("no pruned successors")
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            bail!("no pruned initial states")
        }

        fn overflow_action(_: &Self::St, _: crate::trace::PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: crate::trace::PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            bail!("no overflow successors")
        }

        fn ordered_builds(
            s: &Self::St,
            visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool,
        ) -> OrderedWalk {
            let x = s[0];
            let nexts = if FAIL_AT == 0 {
                [(0u32, (x + 1) % 7), (1u32, (x + 2) % 7)]
            } else {
                [(0u32, x + 1), (1u32, 0)]
            };
            for (i, (slot, nxt)) in nexts.into_iter().enumerate() {
                let cursor = [i as u64];
                let st = [nxt];
                if visit(OrderedBuild {
                    slot,
                    cursor: &cursor,
                    copies: 1,
                    outcome: BuildOutcome::Kept,
                    state: &st,
                }) {
                    return OrderedWalk::Walked(i as u32 + 1);
                }
            }
            OrderedWalk::Walked(2)
        }
    }

    const CHECKS: Checks<'static> = Checks {
        mode: CheckMode::Simulate,
        deadlock: true,
        properties: &NO_PROPERTIES,
        temporal: None,
    };
    static NO_PROPERTIES: LiveMeta = empty_live();

    fn walk_req(requested: u64, depth: u64, workers: u32) -> WalkRequest {
        WalkRequest {
            requested: NonZeroU64::new(requested).unwrap(),
            depth: NonZeroU64::new(depth).unwrap(),
            seed: 1,
            workers: std::num::NonZeroU32::new(workers).unwrap(),
            selected_walk: None,
            actions: 2,
            refuse_draws: false,
            keep_behaviors: false,
        }
    }

    #[test]
    fn parallel_simulation_matches_single_worker_across_batch_boundaries() {
        // 257 = 4 * MIN_WALKS + 1: forces a 1-walk second batch where 3 of 4 workers sit idle
        for requested in [256u64, 257, 300, 1000] {
            let one = search::<SimModel<0>>(&walk_req(requested, 20, 1), CHECKS, &mut Left::default()).unwrap();
            for workers in [4u32, 8] {
                let par = search::<SimModel<0>>(&walk_req(requested, 20, workers), CHECKS, &mut Left::default()).unwrap();
                assert_eq!(par, one, "requested={requested} workers={workers}");
            }
        }
    }

    #[test]
    fn parallel_simulation_late_failure_matches_single_worker_order() {
        // With seed 1, reaching x == 14 first happens on walk 2512, deep inside a multi-worker
        // batch on both 4 and 8 workers
        let one = search::<SimModel<14>>(&walk_req(5000, 40, 1), CHECKS, &mut Left::default()).unwrap();
        let SearchExit::Simulate(SimulationExit { stats, end: WalkEnd::Failure { .. } }) = &one else {
            panic!("expected a late violation, got {one:?}");
        };
        assert_eq!(stats.completed_walks, 2512);
        for workers in [4u32, 8] {
            let par = search::<SimModel<14>>(&walk_req(5000, 40, workers), CHECKS, &mut Left::default()).unwrap();
            assert_eq!(par, one, "late failure workers={workers}");
        }
    }

    #[test]
    fn kept_behaviors_are_those_before_the_failure() {
        let plain = walk_req(5000, 40, 8);
        let keeping = WalkRequest { keep_behaviors: true, ..plain.clone() };
        let mut left = Left::default();
        let exit = search::<SimModel<14>>(&keeping, CHECKS, &mut left).unwrap();
        assert_eq!(exit, search::<SimModel<14>>(&plain, CHECKS, &mut Left::default()).unwrap());
        assert_eq!(left.behaviors.len(), 2512);
        for path in &left.behaviors {
            let mut x = path.initial.state[0];
            assert_eq!((x, path.steps.len()), (0, 40));
            for step in &path.steps {
                x = if step.occurrence.action == 0 { x + 1 } else { 0 };
                assert_eq!(step.state, [x]);
            }
        }
    }

    #[test]
    fn short_simulation_batches_split_across_workers_and_match_single_worker() {
        // 32 walks across 16 workers splits into 16 chunks of 2 walks instead of 1 chunk of 32
        assert_eq!(batch_grain(32, 16), 2);
        assert_eq!(32usize.div_ceil(batch_grain(32, 16)), 16);
        assert_eq!(batch_grain(4, 4), 1);
        assert_eq!(batch_grain(16, 4), 4);
        assert_eq!(16usize.div_ceil(batch_grain(16, 4)), 4);
        assert_eq!(batch_grain(5, 4), 1);
        assert_eq!(5usize.div_ceil(batch_grain(5, 4)), 5);
        assert_eq!(batch_grain(3, 8), 1);
        assert_eq!(batch_grain(1024, 16), GRAIN);

        for requested in [4u64, 5, 16, 32] {
            let one = search::<SimModel<0>>(&walk_req(requested, 30, 1), CHECKS, &mut Left::default()).unwrap();
            for workers in [4u32, 8] {
                let par = search::<SimModel<0>>(&walk_req(requested, 30, workers), CHECKS, &mut Left::default()).unwrap();
                assert_eq!(par, one, "pass requested={requested} workers={workers}");
            }
        }

        // Failure inside a short batch (16 walks, 4 workers) must replay identically to 1 worker
        let one_fail = search::<SimModel<4>>(&walk_req(16, 30, 1), CHECKS, &mut Left::default()).unwrap();
        assert!(
            matches!(one_fail, SearchExit::Simulate(SimulationExit { end: WalkEnd::Failure { .. }, .. })),
            "expected a failure within 16 walks, got {one_fail:?}"
        );
        for workers in [4u32, 8] {
            let par_fail = search::<SimModel<4>>(&walk_req(16, 30, workers), CHECKS, &mut Left::default()).unwrap();
            assert_eq!(par_fail, one_fail, "fail workers={workers}");
        }
    }
}
