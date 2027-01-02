//! The path to a failure, and TLC's walk that builds its states again

use std::cell::Cell;

use warpspec_abi::trace_recovery::{self as tr, PassEvidence, RecoveryPhase, StepEvidence};

use crate::action::{Label, Sink, Succ, enumerate_init, enumerate_named};
use crate::early::Known;
use crate::error::{Fault, R, TlcError};
use crate::eval::Deferral;
use crate::finalize::Printer;
use crate::fingerprint::{self, text_error};
use crate::list::List;
use crate::regenerated::Rebuilt;
use crate::value::{self, Budget, Items, Value};

use crate::check::failure::{At, recovery};
use crate::check::recovery::Step;
use crate::check::recovery::{PrintedPrefix, RecoveryNotes, recovered_fault};
use crate::check::report::Unshown;
use crate::check::search::Search;
use crate::check::verdict::CheckRaised;
use crate::check::witness::Evidence;

/// What a walk of a counterexample is made for
#[derive(Clone, Copy)]
pub(super) enum WalkFor {
    /// TLC's printer recovers the trace
    Printer,
    /// TLC's worker builds it again for what follows
    Worker(tr::CounterexampleRecovery),
    /// The worker builds it again with nothing to follow, so only what it generates counts.
    /// TLC takes the first state that fingerprints like the path's, whichever it is
    Count(tr::CounterexampleRecovery),
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    /// Whether `generated` is the state `kept`. A state kept under a VIEW still holds its sets
    /// as its step built them, so the values are compared, not their forms
    pub(super) fn same_state(&self, generated: &List<Value>, kept: &List<Value>) -> R<bool> {
        if generated == kept {
            return Ok(true);
        }
        let m = self.m;
        let _deferred = m.defer(Deferral::Verification);
        // comparing a function builds it, and TLC replays the step on a kept one it never built
        let built = |state: &List<Value>| {
            let parts = state.iter().map(|v| v.graph_copy(m.budget()));
            parts.collect::<R<Vec<_>>>().map(List::from)
        };
        let same = m.fast_tool(|| {
            compare_held_state(
                &built(kept)?,
                &built(generated)?,
                &m.prog.state_order,
                m.budget(),
            )
        });
        Ok(matches!(
            same.map_err(recovered_fault)?,
            HeldComparison::Equal
        ))
    }

    /// The states from an initial one to `at`, each with the action into it
    pub(in crate::check) fn path(&self, at: &At) -> Vec<Step> {
        let mut out = Vec::new();
        let mut cur = match at {
            At::Kept(i) => Some(*i),
            At::Pruned {
                parent,
                state,
                action,
            } => {
                out.push((state.clone(), action.clone(), true, None));
                *parent
            }
            At::Seen {
                parent,
                state,
                action,
            } => {
                out.push((state.clone(), Some(action.clone()), false, None));
                Some(*parent)
            }
        };
        while let Some(i) = cur {
            let n = &self.nodes[i as usize];
            out.push((
                n.state.clone(),
                n.action.clone(),
                false,
                self.seen.keys.get(i as usize).cloned(),
            ));
            cur = n.parent;
        }
        out.reverse();
        out
    }

    pub(super) fn walk(
        &self,
        path: &[Step],
        plan: &tr::RecoveryPlan,
        partial: Option<(&[Option<Value>], &Label)>,
        walk_for: WalkFor,
        mut printer: Option<&mut Printer<'_, '_>>,
        notes: &mut RecoveryNotes,
    ) -> R<PassEvidence> {
        let (m, prog) = (self.m, self.prog);
        let counts_only = matches!(walk_for, WalkFor::Count(_));
        let counterexample = match walk_for {
            WalkFor::Printer => None,
            WalkFor::Worker(c) | WalkFor::Count(c) => Some(c),
        };
        let mut evidence = PassEvidence::NOT_REQUIRED;
        if !plan.tlc_evaluates() && counterexample.is_none() {
            return Ok(evidence);
        }
        let first = path.first().ok_or_else(|| recovery("an empty path"))?;
        if prog.uses_random_search && self.cont.is_some() {
            return Err(recovery("a random draw during continued search"));
        }
        let mut buf = vec![None; prog.hir.vars.len()];
        let expanded = path.len()
            - usize::from(partial.is_none() && plan.performs(RecoveryPhase::FinalActionRebuild));
        // TLC's printing ended on a state it cannot fingerprint, and its recovery with it
        let ended = |mut evidence: PassEvidence| {
            for (phase, step) in [
                (RecoveryPhase::PrefixRecovery, &mut evidence.prefix),
                (RecoveryPhase::LastStateRecovery, &mut evidence.last_state),
                (RecoveryPhase::FinalActionRebuild, &mut evidence.final_step),
            ] {
                if plan.evidence_required(phase) && *step == StepEvidence::NotRequired {
                    *step = StepEvidence::NotReached;
                }
            }
            evidence
        };
        if printer.as_deref().is_some_and(|p| p.unshown().is_some()) {
            return Ok(ended(evidence));
        }
        // TLC goes on from each state as it built it again, which shares no function with the
        // search but those startup keeps, up to the state expanded last, which it still holds
        // A count goes on from the first one that fingerprints like the path's, whichever it is
        let mut again = first.0.clone();
        let stored = |step: &Step| {
            step.3
                .clone()
                .unwrap_or_else(|| Value::tuple(Items::small_shared(step.0.clone())))
        };
        // TLC fingerprints each state it generates recovering one, but only once it built
        // them all, an action at a time, so where the VIEW writes a register as the walk
        // keys one, the writes come in another order than TLC's, which -continue keeps
        let keyed = |t: &List<Value>, level: u64, problem: &mut Option<&'static str>| {
            let before = m.registers.writes.get();
            let key = self.key_and_state(t, level);
            if m.registers.writes.get() != before {
                *problem = Some("a VIEW that writes a register");
            }
            key
        };
        if plan.performs(RecoveryPhase::PrefixRecovery) || counterexample.is_some() {
            m.set_rng_state(self.init_rng);
            let want = stored(first);
            let want_state = &first.0;
            let mut problem: Option<&'static str> = None;
            let mut found = false;
            let res = {
                let (problem, found, again) = (&mut problem, &mut found, &mut again);
                // TLC's `getInitStates` generates every initial state, fingerprinting none
                // past the match
                let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
                    m.output.regenerated.initial();
                    if *found {
                        return Ok(true);
                    }
                    let t = t.to_list();
                    let (key, norm_t) = keyed(&t, 1, problem)?;
                    if problem.is_some() {
                        return Ok(false);
                    }
                    if key != want {
                        return Ok(true);
                    }
                    let effective = norm_t.unwrap_or(t);
                    if !self.same_state(&effective, want_state)? && !counts_only {
                        *problem = Some("an earlier initial state that fingerprints alike");
                        return Ok(false);
                    }
                    *again = effective;
                    *found = true;
                    Ok(true)
                };
                let mut sink = Sink::new(&mut emit);
                m.output.regenerated.of_init(true, || {
                    enumerate_init(m, self.init, &mut buf, &mut sink, None)
                })
            };
            if let Err(f) = res {
                return Err(recovered_fault(f.fault));
            }
            if let Some(p) = problem {
                return Err(recovery(p));
            }
            if found {
                evidence.prefix = StepEvidence::Clean;
                if let Some(p) = printer.as_deref_mut() {
                    // printTrace shows an initial state it expanded last as the search holds it
                    let shown = if expanded <= 1 { &first.0 } else { &again };
                    p.reached(m, 0, shown)?;
                    if p.threw() {
                        return Ok(plan.printed_pass());
                    }
                    if p.unshown().is_some() {
                        return Ok(ended(evidence));
                    }
                }
            } else {
                evidence.prefix =
                    StepEvidence::FailsLikeTlc(tr::RecoveryFailureKind::NoMatchingInitialState);
                // for a pruned successor of an initial state the worker still has both
                // states in hand. It rebuilds the step before reading the missing row
                if counterexample != Some(tr::CounterexampleRecovery::HeldParent)
                    || !matches!(path, [_, (_, _, true, _)])
                {
                    return Ok(evidence);
                }
            }
        }
        let cap = prog.max_set_size;
        for (j, (from, ..)) in path
            .iter()
            .take(path.len() - 1 + usize::from(partial.is_some()))
            .enumerate()
        {
            let next = path.get(j + 1);
            let depth = j as u64 + 1;
            // Tool.getState(t, s) compares the held final successor by equality
            let final_action = j + 2 > expanded;
            let held = final_action
                || (j + 2 == expanded
                    && counterexample == Some(tr::CounterexampleRecovery::HeldParent));
            let from = if final_action && !counts_only {
                from.clone()
            } else {
                again
            };
            again = next.map_or_else(|| from.clone(), |(to, ..)| to.clone());
            let mut problem = None;
            let want = match next {
                Some(_) if held => None,
                Some((to, ..)) if j + 2 == expanded => Some(
                    keyed(to, depth + 1, &mut problem)
                        .map_err(recovered_fault)?
                        .0,
                ),
                Some(step) => Some(stored(step)),
                None => None,
            };
            // the action the match is in, once found
            let mut matched: Option<u64> = None;
            let mut rebuilt = Rebuilt::new(m, true);
            let mut over_cap = false;
            let mut incomparable = false;
            let boundary = Cell::new(None);
            let _level = m.at_level(depth);
            if prog.uses_random_search {
                m.seed_state_rng(&from);
            }
            let res = {
                let (matched, problem, again) = (&mut matched, &mut problem, &mut again);

                let mut emit = |values: &[Option<Value>], act: &crate::action::Act| -> R<bool> {
                    let split = act.split();
                    if matched.is_some_and(|s| s != split) {
                        return Ok(false);
                    }

                    if rebuilt.next(act) > cap {
                        over_cap = true;
                        return Ok(false);
                    }
                    if matched.is_some() {
                        return Ok(true);
                    }
                    let Some((to, label, ..)) = next else {
                        let (expected, label) =
                            partial.ok_or_else(|| recovery("a missing partial successor"))?;
                        if values == expected {
                            if label.name != act.name || label.args != act.args {
                                return Err(recovery(
                                    "another action that builds the partial successor",
                                ));
                            }
                            *matched = Some(split);
                            boundary.set(Some(split));
                        }
                        return Ok(true);
                    };
                    let t = Succ::complete(values)
                        .ok_or_else(|| recovery("an incomplete successor"))?
                        .to_list();
                    let same_state = if held {
                        // The collector compares within the action's generation. TLC
                        // compares once the action has finished, so this must be pure.
                        let _deferred = m.defer(Deferral::Verification);
                        let order = &prog.state_order;
                        match m.fast_tool(|| compare_held_state(to, &t, order, m.budget()))? {
                            HeldComparison::Equal => true,
                            HeldComparison::Different => return Ok(true),
                            HeldComparison::Incomparable => {
                                incomparable = true;
                                return Ok(true);
                            }
                        }
                    } else {
                        let want = want.as_ref().expect("a fingerprint for a stored step");
                        let saved_rng = prog.uses_random_search.then(|| m.rng_state());
                        let key_res = keyed(&t, depth + 1, problem);
                        if let Some(r) = saved_rng {
                            m.set_rng_state(r);
                        }
                        let (key, norm_t) = key_res?;
                        if problem.is_some() {
                            return Ok(false);
                        }
                        if key != *want {
                            return Ok(true);
                        }
                        let effective = norm_t.unwrap_or(t);
                        let same = self.same_state(&effective, to)?;
                        *again = effective;
                        same || counts_only
                    };
                    let named = label
                        .as_ref()
                        .is_some_and(|l| l.name == act.name && l.args == act.args);
                    if !same_state {
                        *problem = Some("an earlier successor that fingerprints alike");
                        return Ok(false);
                    }
                    if !named
                        && (prog.plan.alias.is_some()
                            || (counterexample.is_some() && !prog.plan.postconditions.is_empty()))
                    {
                        *problem = Some("another action visible in the recovered trace");
                        return Ok(false);
                    }
                    if !named && counterexample.is_none() {
                        notes.labels.entry(j + 1).or_insert_with(|| act.label());
                    }
                    *matched = Some(split);
                    boundary.set(Some(split));
                    Ok(true)
                };
                let mut sink = Sink::Recovery(&boundary, &mut emit);
                enumerate_named(m, &from, &mut buf, &mut sink)
            };
            buf.iter_mut().for_each(|x| *x = None);
            match &res {
                Ok(_) => rebuilt.ended(),
                Err(f) => rebuilt.raised(f.split),
            }
            if over_cap && counts_only {
                return Ok(evidence);
            }
            if over_cap {
                if !final_action || problem.is_some() {
                    return Err(recovery(
                        "an action generating more than -maxSetSize successors",
                    ));
                }
                evidence.final_step =
                    StepEvidence::FailsLikeTlc(tr::RecoveryFailureKind::TooManyNextStates);
                return Ok(evidence);
            }
            match res {
                Ok(_) => {}
                // TLC never generates an action after the match's
                Err(f) if matched.is_some() && f.split.is_some() && f.split != matched => {
                    if f.fault.is_refusal() {
                        return Err(f.fault);
                    }
                }
                // TLC builds the entire matching action before it compares successors
                Err(f) if final_action && problem.is_none() => {
                    let Some(kind) = CheckRaised::of(&f.fault).map(CheckRaised::kind) else {
                        return Err(recovered_fault(f.fault));
                    };
                    notes.raised = TlcError::of(&f.fault);
                    evidence.final_step =
                        StepEvidence::FailsLikeTlc(tr::RecoveryFailureKind::EvalFault(kind));
                    return Ok(evidence);
                }
                Err(f) => return Err(recovered_fault(f.fault)),
            }
            if let Some(p) = problem {
                return Err(recovery(p));
            }
            let step = if held {
                &mut evidence.final_step
            } else if j + 2 == expanded && plan.performs(RecoveryPhase::LastStateRecovery) {
                &mut evidence.last_state
            } else {
                &mut evidence.prefix
            };
            if matched.is_none() {
                if incomparable
                    && counterexample.is_none()
                    && printer.is_some()
                    && plan.exhausted_actions(RecoveryPhase::FinalActionRebuild)
                        == tr::RecoveryFailureKind::NullSuccessor
                {
                    // The comparison did not recover this row. The diagnostic
                    // trace must end at the last row the printer could reach.
                    self.interrupted.set(Some(PrintedPrefix {
                        path: path.len(),
                        shown: j + 1,
                    }));
                }
                // TLC prints the held state by itself before it exits, and a value it cannot
                // sort raises there, which ends the trace and not the run
                if held
                    && let Some((to, ..)) = next
                    && let Some(f) = text_error(m, to.iter())?
                {
                    notes.unshown = Some(Unshown::of(&f)?);
                    *step = StepEvidence::NotReached;
                    return Ok(evidence);
                }
                *step = StepEvidence::FailsLikeTlc(tr::RecoveryFailureKind::NoMatchingTransition);
                return Ok(evidence);
            }
            *step = StepEvidence::Clean;
            if let Some(p) = printer.as_deref_mut() {
                p.reached(m, j + 1, &again)?;
                if p.threw() {
                    return Ok(plan.printed_pass());
                }
                if p.unshown().is_some() {
                    return Ok(ended(evidence));
                }
            }
        }
        Ok(evidence)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum HeldComparison {
    Equal,
    Different,
    Incomparable,
}

/// Tool.getState compares variables in `order`, which SANY's table gives them, and skips
/// candidates that raise TLCRuntimeException during equality.
pub(super) fn compare_held_state(
    held: &List<Value>,
    candidate: &List<Value>,
    order: &[usize],
    budget: Budget<'_>,
) -> R<HeldComparison> {
    if held
        .iter()
        .chain(candidate.iter())
        .all(|value| !value.needs_fingerprint_norm())
    {
        return Ok(
            if fingerprint::kept_tuple(held, budget)? == fingerprint::kept_tuple(candidate, budget)?
            {
                HeldComparison::Equal
            } else {
                HeldComparison::Different
            },
        );
    }
    for (held, candidate) in order.iter().map(|&var| (&held[var], &candidate[var])) {
        match value::eq(held, candidate, budget) {
            Ok(true) => {}
            Ok(false) => return Ok(HeldComparison::Different),
            Err(Fault::Eval(_)) => return Ok(HeldComparison::Incomparable),
            // SetCapValue.equals opens the held intersection's enumerator.
            // An intersection with a definitely non-enumerable walk raises
            // there, even when the general equality operation leaves it open.
            Err(Fault::MaybeEval(_))
                if matches!(held, Value::Lazy(set) if matches!(**set, value::Lazy::Cap(..)))
                    && value::definitely_non_enumerable(held, budget)? =>
            {
                return Ok(HeldComparison::Incomparable);
            }
            Err(fault) => return Err(fault),
        }
    }
    Ok(HeldComparison::Equal)
}
