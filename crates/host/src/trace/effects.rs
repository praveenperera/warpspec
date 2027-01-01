//! Which trace states TLC evaluates again, and so which of their prints and writes repeat

use super::*;
use warpspec_abi::trace_recovery::{self as tr, RecoveryPhase, StepEvidence, RecoveryFailureKind};
use warpspec_abi::check_order::CheckMode;
use crate::generated::{TraceArgs, GenSink, OverflowAction, Spec};
use super::recovery::action_fits;
use super::overflow::overflow_from;

/// A diagnostic pass must preserve the worker's totals in either breadth-first mode
pub(super) fn diagnostic<P: Spec>(p: &Path<P::St>, t: TraceArgs, checks: PrunedChecks, decision: &tr::DecidedRecovery, stack: crate::check_order::KeepCallStack, action: impl FnOnce() -> Option<OverflowAction>) -> Option<Vec<String>> {
    if !P::meta().runtime.is_some_and(|r| r.prints) && !crate::generated::writes_registers::<P>() { return Some(Vec::new()); }
    let tr::StackReplay::Actions(origin) = decision.stack_replay(stack) else { return Some(Vec::new()); };
    let meta = P::meta();
    let mutable = crate::generated::writes_registers::<P>();
    let (parents, fault) = match origin {
        tr::ReplayOrigin::BeforeAdmission { .. } => {
            let expected @ OverflowAction::Slot { .. } = action()? else { return None; };
            (p.states.as_slice(), Some(expected))
        }
        tr::ReplayOrigin::Check => {
            let (_, parents) = p.states.split_last()?;
            (parents, None)
        }
    };
    let from = parents.last()?;
    // a changed expansion may admit an unseen state. Without the worker's
    // table only the held path proves membership. A fixed prefix ending in
    // the same fault has already gone through the worker's checks
    if let Some(expected) = fault {
        if mutable && overflow_from::<P>(from, parents.len(), checks) != Some(expected) { return None; }
    } else if p.pruned.is_some() || meta.live.on || meta.view || mutable {
        return None;
    }
    // inline checks can stop a printing action too soon unless each
    // action builds just one slot. A pure Next has no such ordering risk
    let singleton_actions = !meta.tlc_action_ids.is_empty()
        && meta.tlc_action_ids.windows(2).all(|w| w[0] != w[1]);
    if fault.is_none() && !singleton_actions && !meta.runtime?.recovery?.through.is_empty() {
        return None;
    }
    let (_, mut lines) = crate::rt::capture_recovery(|| {
        let membership = if fault.is_none() && singleton_actions && decision.plan().context().mode == CheckMode::Bfs {
            Membership::Through(p.states.last()?)
        } else if fault.is_some() && !mutable {
            Membership::WorkerPrefix
        } else {
            Membership::Path(&p.states)
        };
        let mut sink = DiagnosticPass::new(membership);
        crate::rt::expand_begin();
        crate::rt::at_level(parents.len() as u64, || P::successors(from, false, &mut sink));
        // generated slots check constraints inline. TLC builds a whole action
        // first, discarding all its checks if expansion fails. The failing slot
        // itself sends generated before overflow; disabled slots send neither
        if let Some(OverflowAction::Slot { slot, stage, .. }) = fault
            && (stage.is_pruning() || sink.generated != 1)
        {
            let i = slot as usize;
            let ids = meta.tlc_action_ids;
            let id = ids.get(i)?;
            if ids[..=i].windows(2).any(|w| w[0] == w[1]) || ids.get(i + 1) == Some(id) {
                return None;
            }
        }
        let complete = match sink.end {
            DiagnosticEnd::Raised => fault.is_some(),
            DiagnosticEnd::Running | DiagnosticEnd::Violated => fault.is_none()
                && !matches!(sink.membership, Membership::Through(_)) && sink.kept > 0
                && sink.generated.checked_sub(sink.kept) == Some(u64::from(sink.end == DiagnosticEnd::Violated))
                && sink.generated <= t.max_set_size,
        };
        (complete && !sink.unknown).then_some(())
    })?;
    if matches!(origin, tr::ReplayOrigin::BeforeAdmission { recover_again: true }) {
        let search = SearchRecovery::Continue(decision.plan().context().storage, tr::DeadlockAfterError::NotReported);
        let (again, trace) = crate::rt::capture(|| decide::<P>(p, None, t, search));
        if again.outcome() != decision.outcome() { return None; }
        lines.extend(trace);
    }
    Some(lines.iter().map(|line| line.join("  ")).collect())
}

/// Which worker admissions are still provable after recovery
enum Membership<'a, St> {
    WorkerPrefix,
    // the worker admitted every kept state through the failing successor
    Through(&'a St),
    PastCheck,
    Path(&'a [St]),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DiagnosticEnd {
    Running,
    Raised,
    Violated,
}

/// Evidence from a generated expansion, whose slots can continue past a fault
struct DiagnosticPass<'a, St> {
    membership: Membership<'a, St>,
    generated: u64,
    kept: u64,
    unknown: bool,
    end: DiagnosticEnd,
}

impl<'a, St> DiagnosticPass<'a, St> {
    fn new(membership: Membership<'a, St>) -> Self {
        Self { membership, generated: 0, kept: 0, unknown: false, end: DiagnosticEnd::Running }
    }
    fn finish(&mut self, end: DiagnosticEnd) {
        if self.end == DiagnosticEnd::Running {
            self.end = end;
            crate::rt::halt();
        }
    }
}

impl<St: AsRef<[u64]>> GenSink<St> for DiagnosticPass<'_, St> {
    fn generated(&mut self) {
        if self.end == DiagnosticEnd::Running { self.generated = self.generated.saturating_add(1); }
    }
    fn emit(&mut self, state: &St) {
        if self.end != DiagnosticEnd::Running { return; }
        self.kept = self.kept.saturating_add(1);
        let seen = match self.membership {
            Membership::WorkerPrefix => true,
            Membership::Through(last) => {
                if last.as_ref() == state.as_ref() { self.membership = Membership::PastCheck; }
                true
            }
            Membership::PastCheck => false,
            Membership::Path(states) => states.iter().any(|s| s.as_ref() == state.as_ref()),
        };
        // without membership evidence we cannot rule out an invariant or a queue insertion
        self.unknown |= tr::ReplayVisit::admitted(seen).invariant().is_some();
    }
    fn pruned(&mut self, code: u32) {
        if self.end != DiagnosticEnd::Running { return; }
        // TLC checks pruned states even though kept states in the prefix
        // are seen. A false invariant ends the ordinary diagnostic pass
        if matches!(self.membership, Membership::PastCheck)
            && matches!(crate::generated::PrunedFail::parse(code), crate::generated::PrunedFail::Invariant { fatal: false, .. }) {
            self.finish(DiagnosticEnd::Violated);
        } else {
            self.unknown = true;
        }
    }
    fn overflow(&mut self) {
        self.finish(DiagnosticEnd::Raised);
    }
}

/// Replay only TLC's walks, from the registers the previous walk left behind
pub(super) fn replay<P: Spec>(plan: &tr::RecoveryPlan, p: &Path<P::St>, overflow: Option<OverflowAction>, fx: crate::rt::RecoveryEffects, t: TraceArgs, first: &mut tr::PassEvidence, second: &mut tr::PassEvidence) -> Option<tr::DecidedRecovery> {
    use tr::RecoveryVisibility::TlcVisibleEffects;
    let cap = t.max_set_size;
    let visible = |phase| plan.effects(phase) == Some(TlcVisibleEffects);
    let prefix = p.fingerprint_steps().len();
    let walk = |pass: &mut tr::PassEvidence, counterexample: Option<tr::CounterexampleRecovery>| {
        if (counterexample.is_some() || visible(RecoveryPhase::PrefixRecovery)) && !fx.recover_init() {
            return false;
        }
        if fx.through.is_empty() { return true; }
        for (i, (&slot, pair)) in p.slots.iter().zip(p.states.windows(2)).enumerate() {
            let phase = match (i + 1).cmp(&prefix) {
                std::cmp::Ordering::Less => RecoveryPhase::PrefixRecovery,
                std::cmp::Ordering::Equal => RecoveryPhase::LastStateRecovery,
                std::cmp::Ordering::Greater => RecoveryPhase::FinalActionRebuild,
            };
            if counterexample.is_none() && !visible(phase) { continue; }
            if phase == RecoveryPhase::FinalActionRebuild
                && let StepEvidence::FailsLikeTlc(kind) = pass.final_step
            {
                // the sink cannot attribute pruned copies to an action or identify the
                // precise cap crossing, and mutable registers can move the fault
                if !matches!(kind, RecoveryFailureKind::EvalFault(_)) || P::meta().pruned_checks
                    || crate::generated::writes_registers::<P>() { return false; }
                let mut sink = DiagnosticPass::new(Membership::WorkerPrefix);
                return fx.recover_action(slot, i as u64 + 1, || {
                    P::successors(&pair[0], false, &mut sink);
                }) && sink.end == DiagnosticEnd::Raised;
            }
            // a check or an earlier recovery step can change the registers and hence
            // the faults and counts of this action, even after a matching successor
            if crate::generated::writes_registers::<P>() {
                let evidence = crate::rt::at_level(i as u64 + 1, || action_fits::<P>(&pair[0], &ExpandFrom::now::<P>(), slot, cap));
                if evidence != StepEvidence::Clean {
                    match phase {
                        RecoveryPhase::PrefixRecovery => pass.prefix = evidence,
                        RecoveryPhase::LastStateRecovery => pass.last_state = evidence,
                        RecoveryPhase::FinalActionRebuild => pass.final_step = evidence,
                        RecoveryPhase::EnginePathRebuild | RecoveryPhase::Formatting => unreachable!(),
                    }
                    return false;
                }
            }
            let mut matched = None;
            if !fx.recover_action(slot, i as u64 + 1, || {
                P::traced_successors(&pair[0], &mut |k, t| {
                    let same = t.as_ref() == pair[1].as_ref();
                    if matched.is_none() && (same || (phase.matches_by_fingerprint() && P::fp(t) == P::fp(&pair[1]))) {
                        matched = Some((P::meta().action_key(k), same));
                    }
                });
            }) { return false; }
            let action = P::meta().action_key(slot);
            if matched != Some((action, true)) {
                if phase == RecoveryPhase::FinalActionRebuild && matched.is_none()
                    && pass.final_step == StepEvidence::Clean
                    && P::meta().tlc_action_ids.last().is_some_and(|&id| action == crate::generated::ActionKey::Index(id))
                    && !P::meta().pruned_checks && !P::meta().view && !P::meta().symmetry {
                    pass.final_step = StepEvidence::FailsLikeTlc(plan.exhausted_actions(phase));
                    return true;
                }
                return false;
            }
        }
        // even a pruned tail is rebuilt for the postcondition counterexample
        if visible(RecoveryPhase::FinalActionRebuild) {
            if let Some(PrunedEnd::Successor { slot, it, reads }) = &p.pruned {
                // the pruned state has no encoding to compare. The same parent, slot,
                // cursor and register inputs determine its values even if Init wrote
                // different registers from those present at the stop
                let Some(last) = p.states.last() else { return false; };
                if pass.final_step != StepEvidence::Clean { return false; }
                if crate::generated::writes_registers::<P>() {
                    pass.final_step = crate::rt::at_level(p.states.len() as u64, || action_fits::<P>(last, &ExpandFrom::now::<P>(), *slot, cap));
                    if pass.final_step != StepEvidence::Clean { return false; }
                }
                let mut matched = false;
                return fx.recover_action(*slot, p.states.len() as u64, || {
                    P::traced_pruned(last, &mut |k, _, cursor| {
                        if k == *slot && cursor == it && crate::rt::ExpansionReads::current() == *reads {
                            matched = true;
                        }
                    });
                }) && matched;
            }
            if let Some(OverflowAction::Slot { slot, .. }) = overflow && let Some(last) = p.states.last() {
                if pass.final_step != StepEvidence::Clean || crate::generated::writes_registers::<P>() { return false; }
                return fx.recover_action(slot, p.states.len() as u64, || {
                    P::traced_successors(last, &mut |_, _| {});
                });
            }
        }
        true
    };
    if !walk(first, None) { return None; }
    if matches!(plan.passes(), tr::RecoveryPasses::Twice(_)) && !walk(second, None) { return None; }
    let decided = tr::decide_recovery(plan, tr::RecoveryObservation {
        path: tr::PathEvidence::SearchStates, effects: tr::EffectEvidence::ReplayedAsTlc,
        first: *first, second: *second,
    });
    let observed = tr::WorkerObservers::from_sources(t.counterexample, P::meta().runtime.is_some_and(|r| r.prints) || crate::rt::init_prints());
    let Some(kind) = decided.counterexample(p.pruned.is_some(), observed) else { return Some(decided); };
    // the worker starts afresh; a null from the printer is not a failed build
    let mut worker = *first;
    if worker.final_step == StepEvidence::FailsLikeTlc(RecoveryFailureKind::NullSuccessor) {
        worker.final_step = StepEvidence::Clean;
    }
    if !walk(&mut worker, Some(kind)) { return None; }
    decided.with_worker(worker)
}
