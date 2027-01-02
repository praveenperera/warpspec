//! How TLC recovers a trace's states by fingerprint, and what a run must do where that fails

use super::*;
use warpspec_abi::trace_recovery::{self as tr, ExpandedState, TraceFailure, EvalErrorSite, RecoveryPhase, StepEvidence, RecoveryFailureKind};
use warpspec_abi::check_order::CheckMode;
use warpspec_abi::wire::claim::ConstraintKind;
use crate::generated::{TraceArgs, TraceRebuild, GenSink, InitReplay, InvFailure, NextOverflow, OverflowAction, Raised, Spec, SpecMeta};
use super::effects::{diagnostic, replay};
use super::overflow::overflow_from;

impl Recover {
    /// What the compiled walk proves about the action TLC rebuilt
    fn evidence(self, cap: u64) -> StepEvidence {
        if self.failed {
            StepEvidence::Undetermined(tr::Uncertainty::RaisedClass)
        } else if self.generated > cap {
            StepEvidence::Undetermined(tr::Uncertainty::MaxSetSize)
        } else if !self.found {
            StepEvidence::Undetermined(tr::Uncertainty::PrunedTwin)
        } else {
            StepEvidence::Clean
        }
    }
}

/// Where a slot sits against the action TLC rebuilds a trace's last step up to, the one
/// that builds the successor the trace ends at
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reach {
    /// TLC builds it: it is in that action or in one before it
    Built,
    /// TLC stops before it: it is in a later action
    Skipped,
    /// A later slot of the same name, which may be in that action or in a later one TLC
    /// gives the same name, as the model does not say how TLC splits Next
    Unknown,
}

impl Reach {
    /// A packed fork proves the cap was crossed only in an action TLC builds
    pub(crate) fn exceeds_cap(self, site: Option<u64>, cap: u64) -> bool {
        self == Self::Built && site == Some(warpspec_abi::FORK_SITE) && cap <= u64::from(warpspec_abi::MULT_MAX)
    }

    pub(crate) fn in_model(meta: &crate::generated::SpecMeta, slot: u32, k: u32) -> Self {
        match (meta.tlc_action_ids.get(slot as usize), meta.tlc_action_ids.get(k as usize)) {
            (Some(a), Some(b)) if slot <= k || a == b => Self::Built,
            (Some(_), Some(_)) => Self::Skipped,
            _ => Self::of(meta.slot_names, slot, k),
        }
    }

    /// Where slot `slot` sits against slot `k`, which builds the trace's last state. Slots
    /// split TLC's actions further but carry their names, so a slot up to `k` is built and
    /// only a later slot of another name is surely skipped; a slot the model names no action
    /// for, such as `NO_SLOT`, may be in any
    pub(crate) fn of(names: &[&str], slot: u32, k: u32) -> Self {
        match (names.get(slot as usize), names.get(k as usize)) {
            _ if slot <= k => Self::Built,
            (Some(a), Some(b)) if a != b => Self::Skipped,
            _ => Self::Unknown,
        }
    }
}

/// What the first build that fails does to TLC's rebuild of the action of slot `k`, `None` where
/// TLC stops before it
fn failure_reached(meta: &SpecMeta, first: NextOverflow, k: u32, cap: u64) -> Option<StepEvidence> {
    let unknown = Some(StepEvidence::Undetermined(tr::Uncertainty::RaisedClass));
    match first {
        NextOverflow::None => None,
        NextOverflow::Unknown { slot } => match Reach::in_model(meta, slot, k) {
            Reach::Skipped => None,
            Reach::Built | Reach::Unknown => unknown,
        },
        NextOverflow::Action(OverflowAction::Unnamed) => unknown,
        NextOverflow::Action(OverflowAction::Slot { slot, fault, site, .. }) => match Reach::in_model(meta, slot, k) {
            Reach::Skipped => None,
            reach if reach.exceeds_cap(site, cap) => Some(StepEvidence::FailsLikeTlc(RecoveryFailureKind::TooManyNextStates)),
            // the action TLC builds raises before it has its successors
            Reach::Built if let Some(raised) = Raised::of(Some(fault)) => {
                Some(StepEvidence::FailsLikeTlc(RecoveryFailureKind::EvalFault(raised.kind())))
            }
            Reach::Built | Reach::Unknown => unknown,
        },
    }
}

pub(super) fn action_fits<P: Spec>(from: &P::St, regs: &ExpandFrom, k: u32, cap: u64) -> StepEvidence {
    let names = P::meta().slot_names;
    let first = regs.again(|| P::next_overflow_action(from, PrunedChecks::Checked));
    if let Some(evidence) = failure_reached(P::meta(), first, k, cap) {
        return evidence;
    }
    #[derive(Default)]
    struct Count {
        generated: u64,
        kept: u64,
        failed: u64,
    }
    impl<St> GenSink<St> for Count {
        fn generated(&mut self) {
            self.generated += 1;
        }
        fn emit(&mut self, _: &St) {
            self.kept += 1;
        }
        fn overflow(&mut self) {
            self.failed += 1;
        }
        fn pruned(&mut self, _: u32) {}
    }
    let mut count = Count::default();
    regs.again(|| P::successors(from, false, &mut count));
    if count.generated <= cap {
        return StepEvidence::Clean;
    }
    // the kept successors of each name TLC may build, more than any one of its actions of
    // that name generates
    let mut by_name: Vec<(_, u64)> = Vec::new();
    regs.again(|| P::traced_successors(from, &mut |slot, _| {
        if Reach::in_model(P::meta(), slot, k) == Reach::Skipped {
            return;
        }
        let name = names.get(slot as usize).map(|_| P::meta().action_key(slot));
        match by_name.iter_mut().find(|(n, _)| *n == name) {
            Some((_, c)) => *c = c.saturating_add(1),
            None => by_name.push((name, 1)),
        }
    }));
    let most = by_name.iter().map(|&(_, c)| c).max().unwrap_or(0);
    // `Tool.getNextStates` runs no constraint, so the pruned copies, whose action the count
    // does not say, enter the `StateVec` too
    let pruned = count.generated.saturating_sub(count.failed).saturating_sub(count.kept);
    if most.saturating_add(pruned) <= cap { StepEvidence::Clean }
    else { StepEvidence::Undetermined(tr::Uncertainty::MaxSetSize) }
}

/// Whether TLC surely recovers the initial state `first` as the search found it. TLC finds it
/// (`Tool.getState(fp)`) by generating Init's states in order, with no CONSTRAINT, and taking
/// the first that fingerprints alike: under VIEW or SYMMETRY, an earlier state the CONSTRAINT
/// pruned, whose fingerprint the search never took, may fingerprint alike or fail its VIEW.
/// The model lists only the states the CONSTRAINT keeps, so any other initial state Init
/// generates before `first` makes it unsure
fn init_found<P: Spec>(first: &P::St) -> bool {
    let meta = P::meta();
    if !(meta.view || meta.symmetry) {
        return true;
    }
    let init = P::init();
    let fp = P::fp(first);
    let Some(k) = init.iter().position(|s| P::fp(s) == fp) else {
        return false;
    };
    match meta.init_replay {
        InitReplay::Indexed(_) => {
            // the states Init generated before `first`, each kept, so in `init()`
            let at = meta.init_replay.place(k);
            (0..init.len()).filter(|&j| meta.init_replay.place(j) < at).count() == at as usize
        }
        // a model that gives no places in Init's order
        InitReplay::AllBeforeFirstCheck => meta.init_generated == init.len() as u64,
    }
}

/// Check the action that built the held successor, independent of prefix recovery
fn final_action<P: Spec>(p: &Path<P::St>, cap: u64, overflow: Option<OverflowAction>) -> StepEvidence {
    let regs = ExpandFrom::now::<P>();
    let check = |from: &P::St, level, slot| crate::rt::at_level(level, || action_fits::<P>(from, &regs, slot, cap));
    let missing = StepEvidence::NotGathered;
    match (&p.pruned, p.target) {
        (Some(PrunedEnd::Successor { slot, .. }), _) => {
            p.states.last().map_or(missing, |from| check(from, p.states.len() as u64, *slot))
        }
        (None, Target::Overflow) => match (p.states.last(), overflow) {
            (Some(from), Some(OverflowAction::Slot { slot, stage, .. })) if ConstraintKind::of(stage).is_some() =>
                check(from, p.states.len() as u64, slot),
            _ => missing,
        },
        (Some(PrunedEnd::Init(_)), _) | (None, Target::Deadlock | Target::Atom(_)) => missing,
        (None, Target::Invariant(_) | Target::KeptInvariant(_) | Target::PrunedInvariant(_) | Target::Property(..)) => {
            match (p.states.len(), p.slots.last()) {
                (n, Some(&k)) if n >= 2 => check(&p.states[n - 2], (n - 1) as u64, k),
                _ => missing,
            }
        }
    }
}

/// Budget for hidden evidence, allowing for the frontier, parent links and fingerprint table
pub(crate) fn recovery_limit<P: Spec>(display: u64) -> u64 {
    let budget = crate::memory::available().map_or(256 << 20, |n| (n / 8).min(256 << 20));
    let per_state = 2 * std::mem::size_of::<P::St>() as u64 + 128;
    display.max(budget / per_state)
}

/// A model unable to reconstruct or decode the trace can still run on the interpreter
pub(crate) fn unsupported(e: color_eyre::Report) -> crate::HostStop {
    crate::HostStop::trace_recovery(format!("cannot recover TLC's trace: {e:#}"))
}

/// The search owns plain BFS's observation of the final action. Continued search must
/// check the action again before it can group failures
pub(crate) enum SearchRecovery {
    Bfs(tr::StorageMode, tr::DeadlockAfterError),
    Continue(tr::StorageMode, tr::DeadlockAfterError),
}

fn path_overflow<P: Spec>(p: &Path<P::St>, checks: PrunedChecks) -> Option<OverflowAction> {
    if !matches!(p.target, Target::Overflow) {
        return None;
    }
    let last = p.states.last()?;
    p.expansion.again(|| overflow_from::<P>(last, p.states.len(), checks))
}

/// An encoding limit has a diagnostic path, not a counterexample TLC rebuilds
pub(crate) fn bfs_emission<P: Spec>(p: &Path<P::St>, inv: Option<InvFailure>, t: TraceArgs, checks: PrunedChecks, stop: &mut crate::generated::Stopped, storage: tr::StorageMode, limited: bool) -> tr::TraceEmission {
    let overflow = path_overflow::<P>(p, checks);
    if matches!(overflow, Some(OverflowAction::Slot { fault, .. }) if fault.is_non_tlc_stop())
        || matches!(inv, Some(InvFailure::Overflow(_)))
    {
        // a packed trace ends at the source of an incomplete successor. It
        // cannot reproduce the prints TLC repeats rebuilding the missing state
        if matches!(overflow, Some(OverflowAction::Slot { site: Some(warpspec_abi::INCOMPLETE_SITE), .. }))
            && P::meta().runtime.is_some_and(|r| r.prints) {
            return tr::TraceEmission::StopUnresolved(tr::UnresolvedRecoveryReason::EffectsNotReplayed);
        }
        return if t.no_trace {
            tr::TraceEmission::Suppressed
        } else if limited {
            tr::TraceEmission::LimitNotice
        } else {
            tr::TraceEmission::Print { extent: tr::TraceExtent::Full, passes: tr::RecoveryPasses::Once }
        };
    }
    let after = if stop.then_deadlocked { tr::DeadlockAfterError::Reported } else { tr::DeadlockAfterError::NotReported };
    let decision = decide_path::<P>(p, inv, t, SearchRecovery::Bfs(storage, after), overflow);
    let Some(lines) = diagnostic::<P>(p, t, checks, &decision, stop.keep_call_stack, || overflow) else {
        return tr::TraceEmission::StopUnresolved(tr::UnresolvedRecoveryReason::EffectsNotReplayed);
    };
    stop.stack_prints = lines;
    let rebuild = &mut stop.rebuild;
    if decision.outcome().exits_run() {
        return tr::TraceEmission::StopUnresolved(tr::UnresolvedRecoveryReason::NotTlcStates);
    }
    if let tr::TraceRecoveryOutcome::FailedLikeTlc(failure) = decision.outcome()
        && failure.phase() == RecoveryPhase::FinalActionRebuild
    {
        match failure.kind() {
            RecoveryFailureKind::RecoveredNull => *rebuild = Some(TraceRebuild::RecoveredNull),
            RecoveryFailureKind::NullSuccessor => *rebuild = Some(TraceRebuild::NullSuccessor),
            RecoveryFailureKind::TooManyNextStates => *rebuild = Some(TraceRebuild::TooManyNextStates),
            RecoveryFailureKind::EvalFault(kind) => *rebuild = Some(TraceRebuild::Raised(kind.into())),
            RecoveryFailureKind::NoMatchingInitialState
            | RecoveryFailureKind::NoMatchingTransition | RecoveryFailureKind::PrunedByConstraint
            | RecoveryFailureKind::PrunedSymmetryTwin | RecoveryFailureKind::ActionSplitAmbiguous => {}
        }
    }
    decision.emission_for(decision.plan().context().display, limited)
}

/// Settle a reconstructed path before formatting it or selecting one example of a kind
pub(crate) fn decide<P: Spec>(p: &Path<P::St>, inv: Option<InvFailure>, t: TraceArgs, search: SearchRecovery) -> tr::DecidedRecovery {
    decide_path::<P>(p, inv, t, search, path_overflow::<P>(p, PrunedChecks::Checked))
}

fn decide_path<P: Spec>(p: &Path<P::St>, inv: Option<InvFailure>, t: TraceArgs, search: SearchRecovery, overflow: Option<OverflowAction>) -> tr::DecidedRecovery {
    let (mode, storage, after) = match search {
        SearchRecovery::Bfs(storage, after) => (CheckMode::Bfs, storage, after),
        SearchRecovery::Continue(storage, after) => (CheckMode::Continue, storage, after),
    };
    let expanded = if p.fingerprint_steps().is_empty() { ExpandedState::Initial } else { ExpandedState::Reached };
    let failure = match p.target {
        Target::Deadlock => TraceFailure::Deadlock(expanded),
        Target::Overflow if matches!(overflow, Some(OverflowAction::Slot { stage, .. }) if ConstraintKind::of(stage).is_some()) => {
            TraceFailure::EvalError(EvalErrorSite::SuccessorConstraint(expanded))
        }
        Target::Overflow if matches!(overflow, Some(OverflowAction::Slot { site: Some(warpspec_abi::INCOMPLETE_SITE), .. })) => {
            TraceFailure::EvalError(EvalErrorSite::SuccessorUnassigned(expanded))
        }
        Target::Overflow | Target::Atom(_) => {
            TraceFailure::EvalError(EvalErrorSite::Expansion(expanded, after))
        }
        Target::Property(..) if p.len() == 1 => TraceFailure::InitialProperty,
        Target::Property(..) => TraceFailure::ActionProperty(expanded),
        _ if matches!(inv, Some(InvFailure::EvalError(_))) => {
            TraceFailure::EvalError(if p.len() == 1 { EvalErrorSite::InitialState } else { EvalErrorSite::SuccessorCheck(expanded) })
        }
        _ => TraceFailure::Invariant(if p.len() == 1 {
            tr::InvariantSite::InitialState
        } else {
            tr::InvariantSite::Successor(expanded)
        }),
    };
    let meta = P::meta();
    let plan = tr::plan_trace_recovery(&tr::RecoveryContext {
        mode,
        storage,
        failure,
        engine_states: tr::StateSource::RecoveredFromFingerprint,
        // generated models do not distinguish the two kinds of pruning
        features: tr::SpecFeatures {
            view: meta.view,
            symmetry: meta.symmetry,
            constraint: meta.pruned_checks || meta.init_generated > P::init().len() as u64,
            action_constraint: meta.pruned_checks,
        },
        display: if t.no_trace { tr::TraceDisplayPolicy::Omitted } else { tr::TraceDisplayPolicy::Truncated },
    });
    let mut pass = tr::PassEvidence::NOT_REQUIRED;

    if plan.performs(RecoveryPhase::PrefixRecovery)
        && let Some((last, prefix)) = p.fingerprint_steps().split_last()
    {
        pass.prefix = if p.states.first().is_some_and(init_found::<P>) {
            prefix.iter().map(|r| r.evidence(t.max_set_size)).find(|&e| e != StepEvidence::Clean).unwrap_or(StepEvidence::Clean)
        } else {
            StepEvidence::Undetermined(tr::Uncertainty::PrunedTwin)
        };
        pass.last_state = last.evidence(t.max_set_size);
    }
    if plan.performs(RecoveryPhase::FinalActionRebuild) {
        pass.final_step = final_action::<P>(p, t.max_set_size, overflow);
    }
    let mut second = match plan.passes() {
        tr::RecoveryPasses::Once => tr::PassEvidence::NOT_REQUIRED,
        tr::RecoveryPasses::Twice(_) => pass,
    };
    let decide = |first, second, effects| tr::decide_recovery(&plan, tr::RecoveryObservation {
        path: tr::PathEvidence::SearchStates, effects, first, second,
    });
    let effects = match meta.runtime {
        Some(runtime) if plan.evaluates_effects() => match runtime.recovery {
            Some(fx) if !fx.active() => tr::EffectEvidence::NoEffects,
            // continued violations need their effects before the search advances
            Some(fx) if mode == CheckMode::Bfs || !runtime.one_worker => {
                if let Some(verified) = crate::rt::recover(|| {
                    replay::<P>(&plan, p, overflow, fx, t, &mut pass, &mut second)
                        .filter(|d| d.outcome().settled() && !d.outcome().exits_run())
                }) { return verified; }
                tr::EffectEvidence::NotReplayed
            }
            None if !runtime.one_worker && !runtime.prints && !crate::rt::init_prints() => tr::EffectEvidence::NoEffects,
            _ => tr::EffectEvidence::NotReplayed,
        },
        _ => tr::EffectEvidence::NoEffects,
    };
    decide(pass, second, effects)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generated::{self, Fault, Stage};

    #[test]
    fn a_failure_past_the_rebuilt_action_is_not_reached() {
        let meta = generated::trace_diehard::Params::meta();
        let last = meta.slot_names.len() as u32 - 1;
        assert_eq!(Reach::in_model(meta, last, 0), Reach::Skipped);
        let next = |slot| {
            NextOverflow::Action(OverflowAction::Slot { slot, fault: Fault::Eval, site: None, stage: Stage::Next })
        };
        let unknown = Some(StepEvidence::Undetermined(tr::Uncertainty::RaisedClass));
        let raised = Some(StepEvidence::FailsLikeTlc(RecoveryFailureKind::EvalFault(warpspec_abi::RaisedKind::Core)));
        for (first, rebuilt, want) in [
            (NextOverflow::Unknown { slot: last }, 0, None),
            (NextOverflow::Unknown { slot: last }, last, unknown),
            (NextOverflow::Unknown { slot: 0 }, last, unknown),
            (next(last), 0, None),
            (next(last), last, raised),
            (NextOverflow::Action(OverflowAction::Unnamed), last, unknown),
            (NextOverflow::None, last, None),
        ] {
            assert_eq!(failure_reached(meta, first, rebuilt, 1000), want, "{first:?} rebuilding {rebuilt}");
        }
    }
}
