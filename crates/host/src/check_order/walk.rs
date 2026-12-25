//! Walk original builds, without admitting a single state to a visited set
//!
//! Passing walks run through a lean allocation-free first pass over reused per-worker buffers.
//! Only the first walk that hits a violation, deadlock, fault, or refusal is replayed from its
//! exact seed and trace ID through the ordered path to construct the verified claim evidence

use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};

use super::CheckMode;
use crate::generated::{BuildOutcome, GenSink, OrderedWalk, Spec, claim_refusal};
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

/// Replays one walk from `(w.seed, id)` through the ordered path, collecting full claim evidence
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
    /// Fast-path batch totals when no walk in the batch triggered replay
    batch_generated: u64,
    batch_completed: u64,
    batch_max_depth: u64,
    batch_total_depth: u64,
}

impl<St> WorkerScratch<St> {
    fn new(actions: usize) -> Self {
        Self {
            candidates: Vec::new(),
            ranges: vec![(0, 0); actions],
            order: Vec::with_capacity(actions),
            kept: Vec::new(),
            other: Vec::new(),
            batch_generated: 0,
            batch_completed: 0,
            batch_max_depth: 0,
            batch_total_depth: 0,
        }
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
    mode: CheckMode,
    deadlock: bool,
    scratch: &mut WorkerScratch<P::St>,
) -> LeanEnd {
    let init = P::init();
    let meta = P::meta();
    let tlc_actions = meta.tlc_action_ids;
    let has_invariants = !meta.invariant_names.is_empty();
    let generate = mode == CheckMode::Generate;
    let actions = w.actions as usize;
    let single_action_fast = !generate
        && actions == 1
        && !tlc_actions.is_empty()
        && tlc_actions.iter().all(|&a| a == 0)
        && P::ordered_support().is_ok();
    let mono_actions = !generate
        && actions > 1
        && tlc_actions.iter().all(|&a| a < w.actions)
        && tlc_actions.windows(2).all(|pair| pair[0] <= pair[1]);
    let mut rng = Rng::for_trace(w.seed, id);
    let mut retries = Rng::retries(w.seed, id);
    let ordinal = rng.below(init.len() as u64);
    let mut cur = init[ordinal as usize];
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
            if has_invariants {
                for state in &scratch.kept {
                    if P::invariants_hold(state) != 0 {
                        return LeanEnd::Replay;
                    }
                }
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
                let outcome = match outcome {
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
                let Some(next_total) = total_copies.checked_add(copies) else {
                    need_replay = true;
                    return true;
                };
                total_copies = next_total;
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
                if has_invariants && P::invariants_hold(&first_state) != 0 {
                    return LeanEnd::Replay;
                }
                let Some(next_gen) = generated.checked_add(1) else {
                    return LeanEnd::Replay;
                };
                generated = next_gen;
                cur = first_state;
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
                            if has_invariants && P::invariants_hold(&c.state) != 0 {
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
            if generate && copies > 1 {
                need_replay = true;
                return true;
            }
            if !generate && (action as usize) >= actions {
                need_replay = true;
                return true;
            }
            let outcome = match outcome {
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
            let Some(next_total) = total_copies.checked_add(copies) else {
                need_replay = true;
                return true;
            };
            total_copies = next_total;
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
        if need_replay || !walk_ok {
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
            if has_invariants && P::invariants_hold(&next) != 0 {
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
                            if has_invariants && P::invariants_hold(&c.state) != 0 {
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
        }
    }
    LeanEnd::Done { generated, depth: max_depth }
}

/// Initial walks per worker per batch, growing up to [`MAX_WALKS`] on passing batches so early
/// failures stop promptly while long passing runs amortize pool barriers
const MIN_WALKS: u64 = 64;
const MAX_WALKS: u64 = 4096;
/// Walks one worker claims at a time from the shared batch cursor
const GRAIN: usize = 32;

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
    let actions = if mode == CheckMode::Generate { 0 } else { w.actions as usize };
    crate::progress::simulated(initial, 0);
    if workers == 1 {
        let mut scratch = WorkerScratch::<P::St>::new(actions);
        let mut since_progress = 0u64;
        let mut before = (stats.generated, stats.completed_walks);
        for id in start..end {
            match behavior_lean::<P>(id, w, mode, deadlock, &mut scratch) {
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
                    since_progress += 1;
                    if since_progress >= MAX_WALKS {
                        crate::progress::simulated(stats.generated - before.0, stats.completed_walks - before.1);
                        before = (stats.generated, stats.completed_walks);
                        since_progress = 0;
                    }
                }
                LeanEnd::Replay => {
                    let (count, end) = behavior::<P>(id, w, mode, deadlock)?;
                    stats.generated = stats
                        .generated
                        .checked_add(count)
                        .ok_or_else(|| eyre!("simulation count overflow"))?;
                    match end {
                        End::Done { depth } => {
                            stats.completed_walks += 1;
                            stats.max_depth_reached = stats.max_depth_reached.max(depth);
                            stats.total_depth = stats
                                .total_depth
                                .checked_add(depth)
                                .ok_or_else(|| eyre!("simulation depth overflow"))?;
                        }
                        End::Failed(end) => return Ok(SearchExit::Simulate(SimulationExit { stats, end })),
                        End::Declined(why) => return Ok(claim_refusal(why, Progress::Unavailable)),
                    }
                }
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
        (0..workers).map(|_| Mutex::new(WorkerScratch::new(actions))).collect();
    std::thread::scope(|scope| {
        let mut pool = Pool::start(scope, NonZeroUsize::new(workers).unwrap_or(NonZeroUsize::MIN));
        while start < end {
            let each = workers as u64 * walks_per_worker;
            let limit = end.min(start.saturating_add(each));
            let batch_len = (limit - start) as usize;
            let before = (stats.generated, stats.completed_walks);
            let next = AtomicUsize::new(0);
            let cut = AtomicUsize::new(usize::MAX);
            pool.run(workers.min(batch_len), &|id| {
                let mut scratch = id.own(&scratches);
                scratch.batch_generated = 0;
                scratch.batch_completed = 0;
                scratch.batch_max_depth = 0;
                scratch.batch_total_depth = 0;
                loop {
                    let from = next.fetch_add(GRAIN, Ordering::Relaxed);
                    if from >= batch_len || from >= cut.load(Ordering::Relaxed) {
                        return;
                    }
                    let to = batch_len.min(from + GRAIN);
                    for i in from..to {
                        if i >= cut.load(Ordering::Relaxed) {
                            return;
                        }
                        match behavior_lean::<P>(start + i as u64, w, mode, deadlock, &mut scratch) {
                            LeanEnd::Done { generated, depth } => {
                                if let (Some(g), Some(td)) = (
                                    scratch.batch_generated.checked_add(generated),
                                    scratch.batch_total_depth.checked_add(depth),
                                ) {
                                    scratch.batch_generated = g;
                                    scratch.batch_completed += 1;
                                    scratch.batch_max_depth = scratch.batch_max_depth.max(depth);
                                    scratch.batch_total_depth = td;
                                } else {
                                    cut.fetch_min(i, Ordering::Relaxed);
                                    return;
                                }
                            }
                            LeanEnd::Replay => {
                                cut.fetch_min(i, Ordering::Relaxed);
                                return;
                            }
                        }
                    }
                }
            });
            if cut.load(Ordering::Relaxed) == usize::MAX {
                for slot in &mut scratches {
                    let scratch = slot.get_mut().unwrap_or_else(PoisonError::into_inner);
                    stats.generated = stats
                        .generated
                        .checked_add(scratch.batch_generated)
                        .ok_or_else(|| eyre!("simulation count overflow"))?;
                    stats.completed_walks += scratch.batch_completed;
                    stats.max_depth_reached = stats.max_depth_reached.max(scratch.batch_max_depth);
                    stats.total_depth = stats
                        .total_depth
                        .checked_add(scratch.batch_total_depth)
                        .ok_or_else(|| eyre!("simulation depth overflow"))?;
                }
            } else {
                // replay this batch in walk order up to the first failing walk
                let scratch = scratches[0].get_mut().unwrap_or_else(PoisonError::into_inner);
                for id in start..limit {
                    match behavior_lean::<P>(id, w, mode, deadlock, scratch) {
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
                            let (count, end) = behavior::<P>(id, w, mode, deadlock)?;
                            stats.generated = stats
                                .generated
                                .checked_add(count)
                                .ok_or_else(|| eyre!("simulation count overflow"))?;
                            match end {
                                End::Done { depth } => {
                                    stats.completed_walks += 1;
                                    stats.max_depth_reached = stats.max_depth_reached.max(depth);
                                    stats.total_depth = stats
                                        .total_depth
                                        .checked_add(depth)
                                        .ok_or_else(|| eyre!("simulation depth overflow"))?;
                                }
                                End::Failed(end) => return Ok(SearchExit::Simulate(SimulationExit { stats, end })),
                                End::Declined(why) => return Ok(claim_refusal(why, Progress::Unavailable)),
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
