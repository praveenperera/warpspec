//! TLC's recovery of a counterexample from fingerprints, and what prints with it

pub(super) mod init;
pub(super) mod lasso;
pub(super) mod path;
mod printed;
pub(super) mod render;
pub(super) mod step;
pub(super) mod view;

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use warpspec_abi::check_order::{CheckMode, KeepCallStack, ReplayRule};
use warpspec_abi::finalization::{
    self, CheckEnd, FiniteEnd, FiniteTrace, InitialFailure, PrinterFailure, SearchCounts, WalkEnd,
    Witness, WitnessPlan, WorkerFailure,
};
use warpspec_abi::trace_recovery::{
    self as tr, EvalErrorSite, ExpandedState, InvariantSite, PassEvidence, RecoveryPasses,
    RecoveryPhase, StepEvidence, TraceFailure, TraceRecoveryOutcome,
};

use crate::action::Label;
use crate::check::recovery::path::WalkFor;
use crate::check::{PrintAt, PrintPhase};
use crate::diag::RepeatedDisplay;
use crate::error::{Fault, R, TlcError};
use crate::finalize::{
    Finalized, Finalizers, LassoStates, PrefixStates, Printer, Rows, TraceSteps, Values,
};
use crate::fingerprint::{state_error, text_error};
use crate::list::List;
use crate::value::Value;

use crate::check::failure::{At, Failure, failure_end, recovery};
use crate::check::judge::Breach;
use crate::check::recovery::printed::Printed;
use crate::check::report::{RecoveredTrace, Unshown};
use crate::check::search::Search;
use crate::check::verdict::Replay;
use crate::check::witness::{ContinueStep, Evidence, VerifiedFailure, mismatch};

/// A state of a trace, the action into it, whether the constraints pruned it,
/// and its stored VIEW or SYMMETRY key when the state itself is not the key
pub(super) type Step = (List<Value>, Option<Label>, bool, Option<Value>);
/// A state computing which failed, with the action into it and whether a CONSTRAINT or
/// ACTION_CONSTRAINT raised on it, which a trace marks as it marks a state they prune
type PartialStep = (Rc<[Option<Value>]>, Option<Label>, bool);

pub(super) struct CompletedDisplay {
    pub(super) before: PrintAt,
    pub(super) finalized: Finalized,
    pub(super) labels: BTreeMap<usize, Label>,
}

#[derive(Default)]
struct RecoveryNotes {
    raised: Option<TlcError>,
    /// The error TLC raised writing the last state by itself, as no action gave it again
    unshown: Option<Unshown>,
    labels: BTreeMap<usize, Label>,
}

impl RecoveryNotes {
    /// What [`Self::unshown`] does to what TLC does next, which an evaluation fault does too
    fn stopped(&self) -> Option<tr::RecoveryFailureKind> {
        self.unshown
            .as_ref()
            .map(|met| tr::RecoveryFailureKind::EvalFault(met.raised))
    }
}

/// The failure a trace is recovered to, and why TLC recovers it
pub(super) enum RecoverFrom<'a> {
    /// The search stopped at it
    Verified(&'a VerifiedFailure),
    /// TLC's call-stack replay met it again, which looks for no deadlock after it
    Replayed(&'a VerifiedFailure),
    /// `--continue` goes past this false invariant
    Continued(&'a Failure, ContinueStep),
}

pub(crate) struct Finalizing {
    pub(super) finalizers: Finalizers,
    pub(super) done: RefCell<Option<CompletedDisplay>>,
}

/// The exact prefix TLC printed before an error rebuilding the next step, or fingerprinting the
/// next state, ended the trace
#[derive(Clone, Copy)]
pub(super) struct PrintedPrefix {
    path: usize,
    shown: usize,
}

impl Finalizing {
    /// Finalizing the first trace with `finalizers`
    pub(crate) fn new(finalizers: Finalizers) -> Self {
        Finalizing {
            finalizers,
            done: RefCell::new(None),
        }
    }
}

/// What a run that finalizes in the interpreter left its finalizers once the search ended
pub(crate) enum Ending {
    /// The finalizers ran on the failure the search printed
    Failure(Finalized),
    /// A temporal property's lasso, which TLC's liveness checker prints once the search is
    /// done
    Lasso(LassoStates),
    /// The finite path to a violated safety part of a temporal property, which only a search
    /// over every state met
    Prefix(PrefixStates),
    /// The search printed no trace
    NoTrace { initial: u64 },
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    pub(super) fn take_display(&self) -> Option<crate::ContinueDisplay> {
        let f = self.finalizing.as_ref()?;
        let done = f.done.take()?;
        self.interrupted.set(None);
        let (display, stopped) = done.finalized.continued(done.before);
        // the checks of the failure the search stops at end the run
        *f.done.borrow_mut() = stopped.map(|finalized| CompletedDisplay {
            before: display.before,
            finalized,
            labels: BTreeMap::new(),
        });
        Some(display)
    }

    /// Recovers the trace to a violation the diagnostic pass meets again, apart from the
    /// finalizers' results on the failure that pass replays
    pub(super) fn recover_repeated(
        &self,
        passed: &Failure,
        step: ContinueStep,
    ) -> R<(RecoveredTrace, Option<RepeatedDisplay>)> {
        let interrupted = self.interrupted.get();
        let Some(f) = &self.finalizing else {
            let recovered = self.recover(RecoverFrom::Continued(passed, step))?;
            self.interrupted.set(interrupted);
            return Ok((recovered, None));
        };
        f.finalizers.admit_repeated(self.m)?;
        let done = f.done.take();
        let recovered = self.recover(RecoverFrom::Continued(passed, step))?;
        let display = self.take_display();
        self.interrupted.set(interrupted);
        *f.done.borrow_mut() = done;
        Ok((recovered, display.map(RepeatedDisplay::Trace)))
    }

    /// The row TLC shows for an initial state whose violation its second pass over Init reports
    /// again
    pub(super) fn show_initial_again(&self, state: &List<Value>) -> R<Option<RepeatedDisplay>> {
        let Some(f) = &self.finalizing else {
            return Ok(None);
        };
        let fin = &f.finalizers;
        fin.admit_repeated(self.m)?;
        let log = &self.m.output.prints;
        let before = log.len();
        let failure = InitialFailure::new(fin.has_alias(), false);
        let shown = fin.initial(self.m, failure, state, self.stop_counts())?;
        Ok(Some(RepeatedDisplay::Initial {
            alias: shown.alias,
            prints: log.split_off(before),
        }))
    }

    /// TLC's recovery of the trace to the failure `from`, made before the call-stack replay reads
    /// the worker's registers
    pub(super) fn recover(&self, from: RecoverFrom<'_>) -> R<RecoveredTrace> {
        // the finalizers name the recovery's prints among the rows of the trace they show;
        // without finalizers, a stopping failure's recovery stands in Recovery while a
        // continued violation's recovery stays in the phase where it ran
        let prints = &self.m.output.prints;
        let phase = match (&from, &self.finalizing) {
            (RecoverFrom::Replayed(_), _) => PrintPhase::Replay,
            (RecoverFrom::Verified(_), None) => PrintPhase::Recovery,
            (RecoverFrom::Continued(..), None)
            | (RecoverFrom::Verified(_) | RecoverFrom::Continued(..), Some(_)) => prints.phase(),
        };
        prints.within(phase, || self.recover_from(from))
    }

    fn recover_from(&self, from: RecoverFrom<'_>) -> R<RecoveredTrace> {
        match from {
            RecoverFrom::Verified(f) => {
                let deadlock = match &**f {
                    Failure::Next(b) if b.then_deadlocked => tr::DeadlockAfterError::Reported,
                    Failure::Next(_)
                    | Failure::Deadlock(_)
                    | Failure::Invariant(..)
                    | Failure::Property(..)
                    | Failure::InitPropertyError { .. }
                    | Failure::ActionPropertyError { .. }
                    | Failure::Liveness { .. } => tr::DeadlockAfterError::NotReported,
                };
                self.recover_failure(f, deadlock)
            }
            RecoverFrom::Replayed(f) => {
                self.recover_failure(f, tr::DeadlockAfterError::NotReported)
            }
            RecoverFrom::Continued(f, _) => {
                let recover = || self.recover_failure(f, tr::DeadlockAfterError::NotReported);
                if E::LIVE {
                    return recover();
                }
                // the ALIAS prints with a continued violation's trace, before the rest of the
                // claim is checked. A claim that fails later drops the report with the prints
                let _run = self.m.run_effects();
                recover()
            }
        }
    }

    /// [`Self::recover`] of failure `f`, after whose error expanding a state TLC reports it as
    /// a deadlock too where `deadlock` says so
    fn recover_failure(&self, f: &Failure, deadlock: tr::DeadlockAfterError) -> R<RecoveredTrace> {
        let mut path = self.failed_path(f);
        self.convert_path(&Printed::of(f, &path))?;
        let parent = expanded(path.len().saturating_sub(1));
        let mut unprinted = None;
        let failure = match f {
            Failure::Deadlock(_) => TraceFailure::Deadlock(expanded(path.len())),
            Failure::Liveness { .. } => TraceFailure::EvalError(EvalErrorSite::Expansion(
                expanded(path.len()),
                tr::DeadlockAfterError::NotReported,
            )),
            Failure::Next(b) => {
                if let Some((values, label)) = &b.successor
                    && b.generated()
                {
                    let state = values
                        .iter()
                        .cloned()
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(|| recovery("a constraint on an incomplete successor"))?;
                    let from = expanded(path.len());
                    path.push((state.into(), Some(label.clone()), true, None));
                    return self.recover_path(
                        &path,
                        TraceFailure::EvalError(EvalErrorSite::SuccessorConstraint(from)),
                        None,
                        None,
                        failure_end(f),
                    );
                }
                if let Some((values, label)) = &b.successor {
                    return self.recover_path(
                        &path,
                        TraceFailure::EvalError(EvalErrorSite::SuccessorUnassigned(expanded(
                            path.len(),
                        ))),
                        Some((values, label)),
                        None,
                        failure_end(f),
                    );
                }
                unprinted = b.unprinted.as_ref();
                TraceFailure::EvalError(EvalErrorSite::Expansion(expanded(path.len()), deadlock))
            }
            Failure::Invariant(_, _, Breach::False) => {
                TraceFailure::Invariant(if path.len() == 1 {
                    InvariantSite::InitialState
                } else {
                    InvariantSite::Successor(parent)
                })
            }
            Failure::Invariant(..)
            | Failure::InitPropertyError { .. }
            | Failure::ActionPropertyError { .. } => TraceFailure::EvalError(if path.len() == 1 {
                EvalErrorSite::InitialState
            } else {
                EvalErrorSite::SuccessorCheck(parent)
            }),
            Failure::Property(..) if path.len() == 1 => TraceFailure::InitialProperty,
            Failure::Property(..) => TraceFailure::ActionProperty(parent),
        };
        self.recover_path(&path, failure, None, unprinted, failure_end(f))
    }

    /// The states to failure `f`, without one a later constraint or check of Next left
    /// unfinished
    fn failed_path(&self, f: &Failure) -> Vec<Step> {
        match f {
            Failure::Deadlock(i) | Failure::Liveness { from: i, .. } => self.path(&At::Kept(*i)),
            Failure::Next(b) => self.path(&At::Kept(b.from)),
            Failure::Invariant(_, at, _)
            | Failure::Property(_, at)
            | Failure::InitPropertyError { at, .. }
            | Failure::ActionPropertyError { at, .. } => self.path(at),
        }
    }

    /// What the search counted where it stopped here, which TLC's POSTCONDITIONs read
    pub(super) fn stop_counts(&self) -> SearchCounts {
        let mut counts = crate::finalize::search_counts(self.m, &self.stats);
        if let Some(row) = self.row {
            counts.generated += row.generated;
            counts.queue = row.queue;
        }
        counts
    }

    /// TLC's recovery of the trace `path` to `failure`, a check that ends at `end`. On the
    /// first trace of a run that finalizes in the interpreter, TLC's printer shows each state
    /// as the walk recovers it, its worker walks the counterexample again, and the
    /// POSTCONDITIONs read it, all in the order [`warpspec_abi::finalization`] owns
    fn recover_path(
        &self,
        path: &[Step],
        failure: TraceFailure,
        partial: Option<(&[Option<Value>], &Label)>,
        unprinted: Option<&List<Value>>,
        end: CheckEnd,
    ) -> R<RecoveredTrace> {
        let finalizing = self
            .finalizing
            .as_ref()
            .filter(|f| f.done.borrow().is_none());
        // a diagnostic replay prints another trace but does not run the finalizers again
        let fin = finalizing
            .or_else(|| {
                self.finalizing.as_ref().filter(|_| {
                    self.cont
                        .as_ref()
                        .is_some_and(crate::diag::ContinueTracker::shows_diagnostics)
                        && matches!(failure, TraceFailure::EvalError(_))
                })
            })
            .map(|f| &f.finalizers);
        let mode = if self.prog.dfid.is_some() {
            CheckMode::Dfid
        } else if self.prog.continue_search.is_some() {
            CheckMode::Continue
        } else {
            CheckMode::Bfs
        };
        // -continue goes on from a false invariant and runs the finalizers only where it stops
        let stops = mode != CheckMode::Continue || !matches!(failure, TraceFailure::Invariant(_));
        let follow = stops
            && fin.is_some_and(Finalizers::has_checks)
            && finalization::finalizers_follow(mode, end);
        let states: Vec<List<Value>> = path.iter().map(|step| step.0.clone()).collect();
        let actions: Vec<Option<Label>> = path.iter().skip(1).map(|step| step.1.clone()).collect();
        let steps = TraceSteps {
            actions: &actions,
            reported: end.counterexample_on_console(mode),
            close: None,
        };
        let initial = matches!(
            (&failure, partial, path),
            (
                TraceFailure::Invariant(InvariantSite::InitialState)
                    | TraceFailure::InitialProperty,
                None,
                [_]
            )
        );
        // an evaluation error checking an invariant or property on an initial state aborts
        // before TLC ever calls Tool.evalAlias or runs post-search finalizers
        let initial_eval_error = matches!(
            (&failure, partial, path),
            (
                TraceFailure::EvalError(EvalErrorSite::InitialState),
                None,
                [_]
            )
        );
        let shape = match (fin, partial) {
            (None, _) => None,
            (Some(fin), Some(_)) => {
                if fin.has_alias() && mode != CheckMode::Dfid {
                    return Err(Fault::unsupported(
                        "an ALIAS on a trace whose last state is incomplete",
                    ));
                }
                // TLC writes no trace dump for an error evaluating the spec
                if follow && fin.has_cfg_checks() {
                    return Err(Fault::unsupported(
                        "POSTCONDITIONs over a trace whose last state is incomplete",
                    ));
                }
                None
            }
            // DFIDWorker.printInvariantTrace / printErrorTrace print raw states without ALIAS,
            // while DFIDModelChecker.doInit still applies ALIAS to single-state initial violations
            (Some(_), None) if initial || initial_eval_error || mode == CheckMode::Dfid => None,
            (Some(_), None) => {
                let ends = match &failure {
                    TraceFailure::Deadlock(_)
                    | TraceFailure::EvalError(EvalErrorSite::Expansion(..)) => FiniteEnd::Expanded,
                    TraceFailure::Invariant(_)
                    | TraceFailure::InitialProperty
                    | TraceFailure::ActionProperty(_)
                    | TraceFailure::EvalError(
                        EvalErrorSite::InitialState
                        | EvalErrorSite::SuccessorConstraint(_)
                        | EvalErrorSite::SuccessorUnassigned(_)
                        | EvalErrorSite::SuccessorCheck(_),
                    )
                    | TraceFailure::Liveness => match path.last().is_some_and(|step| step.2) {
                        true => FiniteEnd::Pruned,
                        false => FiniteEnd::Stored,
                    },
                };
                Some(FiniteTrace::new(states.len(), ends).ok_or_else(|| {
                    Fault::unsupported("a trace too short for the failure TLC prints it for")
                })?)
            }
        };
        let plan = tr::plan_trace_recovery(&tr::RecoveryContext {
            mode,
            storage: tr::StorageMode::Exact,
            engine_states: tr::StateSource::HeldState,
            features: tr::SpecFeatures {
                symmetry: !self.perms.is_empty(),
                view: self.prog.plan.view.is_some(),
                constraint: self.m.constraints().prunes_states(),
                action_constraint: self.m.constraints().prunes_steps(),
            },
            failure,
            display: tr::TraceDisplayPolicy::Full,
        });
        let m = self.m;
        let writes = m.registers.writes.get();
        let prints = m.output.prints.next();
        // each pass fails on the same step, so the last error raised is TLC's
        let notes = RefCell::new(RecoveryNotes::default());
        let pass = |counterexample: Option<tr::CounterexampleRecovery>,
                    printer: Option<&mut Printer<'_, '_>>| {
            self.walk(
                path,
                &plan,
                partial,
                counterexample.map_or(WalkFor::Printer, WalkFor::Worker),
                printer,
                &mut notes.borrow_mut(),
            )
        };
        let counts = self.stop_counts();
        // the error that keeps TLC from fingerprinting the last state, which the search did not
        // keep, as it does before it prints the state's row
        let pruned = path.last().is_some_and(|step| step.2);
        let last_error = || match states.split_last() {
            Some((last, before)) if pruned => {
                state_error(m, self.prog, &self.perms, last, before.len() as u64 + 1)
            }
            Some(_) | None => Ok(None),
        };
        // a replay prints the trace again, which the report shows once
        if finalizing.is_some() || self.finalizing.is_none() {
            self.interrupted.set(None);
        }
        let mut unshown = None;
        let mut made = (0, 0);
        let mut display_pass = || -> R<_> {
            let mut printer = match (fin, shape) {
                (Some(fin), Some(trace)) => Some(Printer::start(
                    m,
                    fin,
                    states.clone(),
                    WorkerFailure::new(trace).display(Rows::default()),
                    counts,
                    &self.perms,
                )?),
                _ => None,
            };
            let first = pass(None, printer.as_mut())?;
            let printed = match printer {
                Some(mut printer) => {
                    let met = plan.printer_failure(first);
                    if let Some(kind) = met.or_else(|| notes.borrow().stopped()) {
                        printer.failed(m, kind)?;
                    }
                    let (prints, writes) = printer.made();
                    made.0 += prints;
                    made.1 += writes;
                    let (end, error) = printer.end(m, plan.tlc_evaluates())?;
                    unshown = error;
                    Some(end)
                }
                None => None,
            };
            Ok((first, printed))
        };
        let (first, printed) = display_pass()?;
        let second = match plan.passes() {
            RecoveryPasses::Once => PassEvidence::NOT_REQUIRED,
            RecoveryPasses::Twice(_) => display_pass()?.0,
        };
        if let Some(to) = unprinted {
            self.rebuild_unprinted(path, to)?;
        }
        let effects = if writes + made.1 == m.registers.writes.get()
            && prints.index() + made.0 == m.output.prints.len()
        {
            tr::EffectEvidence::NoEffects
        } else {
            tr::EffectEvidence::ReplayedAsTlc
        };
        let decided = tr::decide_recovery(
            &plan,
            tr::RecoveryObservation {
                path: tr::PathEvidence::SearchStates,
                effects,
                first,
                second,
            },
        );
        if unshown.is_none() {
            unshown = notes.borrow().unshown.clone();
        }
        if shape.is_none() && !initial && !initial_eval_error {
            let values = partial.map(|(values, _)| values.iter().flatten());
            let fault = match (mode, values) {
                _ if unshown.is_some() => None,
                // TLC fingerprints no incomplete successor
                (_, Some(values)) => text_error(m, values)?,
                // its depth-first worker fingerprints a state only for a violated invariant,
                // and writes a state's text first in every trace
                (CheckMode::Dfid, None) if pruned => match &failure {
                    TraceFailure::Invariant(_) => last_error()?,
                    TraceFailure::InitialProperty
                    | TraceFailure::ActionProperty(_)
                    | TraceFailure::Deadlock(_)
                    | TraceFailure::EvalError(_)
                    | TraceFailure::Liveness => None,
                }
                .map_or_else(
                    || text_error(m, states.iter().skip(path.len() - 1).flat_map(|s| s.iter())),
                    |f| Ok(Some(f)),
                )?,
                (CheckMode::Dfid, None) => None,
                (_, None) => last_error()?,
            };
            if let Some(fault) = fault {
                let printed = mode != CheckMode::Dfid;
                unshown = Some(Unshown {
                    printed,
                    ..Unshown::of(&fault)?
                });
            }
            if unshown.is_some() {
                let path = path.len() + usize::from(partial.is_some());
                self.interrupted.set(Some(PrintedPrefix {
                    path,
                    shown: path - 1,
                }));
            }
        }
        // under -continue the exception becomes an error evaluating the invariant, or meets the
        // trace TLC prints again, which the check does not follow
        if unshown.is_some()
            && (matches!(plan.continuation(), tr::SearchContinuation::Continuing)
                || matches!(plan.passes(), RecoveryPasses::Twice(_)))
        {
            return Err(recovery(
                "-continue past a trace holding a state TLC cannot fingerprint",
            ));
        }
        let walk = decided.counterexample(pruned, self.prog.observe_counterexample);
        // nothing shows a walk the worker makes that is not followed below, but it counts
        if self.prog.coverage
            && walk.is_none()
            && let Some(walk) = decided.counterexample(pruned, tr::WorkerObservers::Present)
        {
            let mut notes = RecoveryNotes::default();
            m.recounting(|| {
                self.walk(path, &plan, partial, WalkFor::Count(walk), None, &mut notes)
            })?;
        }
        let decided = match (finalizing, printed) {
            (Some(finalizing), Some(printed)) => {
                let fin = &finalizing.finalizers;
                let witness_plan = match walk {
                    Some(walk) => WitnessPlan::Walk {
                        walk,
                        alias: fin.has_alias(),
                        postconditions: follow,
                    },
                    None => WitnessPlan::None,
                };
                // where no action gives the last step again, TLC's printer has no state to show,
                // but the search's own path is still the counterexample
                let interrupted = match &printed {
                    finalization::DisplayEnd::Interrupted(_, failure) => match failure {
                        PrinterFailure::Recovery { kind, .. } => {
                            *kind != tr::RecoveryFailureKind::NullSuccessor
                        }
                        PrinterFailure::Row { .. } => false,
                    },
                    finalization::DisplayEnd::Unshown(..) => true,
                    finalization::DisplayEnd::Complete(_) | finalization::DisplayEnd::Exited(_) => {
                        false
                    }
                };
                let (rows, witness) = printed.into_witness(witness_plan);
                if interrupted {
                    let shown = rows
                        .as_ref()
                        .ok_or_else(|| {
                            Fault::Internal("missing prefix after interrupted recovery".into())
                        })?
                        .0
                        .len();
                    self.interrupted.set(Some(PrintedPrefix {
                        path: path.len(),
                        shown,
                    }));
                }
                let mut decided = decided;
                let finalized = match witness {
                    Witness::Walk(pending) => {
                        let seed = match pending.seed() {
                            Some(_) => last_error()?.as_ref().map(Unshown::of).transpose()?,
                            None => None,
                        };
                        let failed = match seed {
                            Some(met) => Some(tr::RecoveryFailureKind::EvalFault(met.raised)),
                            None => {
                                let worker = pass(Some(pending.walk()), None)?;
                                // the worker's walk relabels a null successor its printer met;
                                // what the finalizers do follows the walk's own evidence
                                decided = decided.with_worker(worker).unwrap_or(decided);
                                fails_like_tlc(&worker).or_else(|| notes.borrow().stopped())
                            }
                        };
                        let end = match failed {
                            None => match pending.recovered(Values::default()) {
                                WalkEnd::Aliases(aliases) => {
                                    fin.witness_aliases(m, aliases, &states, counts)?
                                }
                                WalkEnd::Done(end) => end,
                            },
                            // a failed worker walk skips postconditions and dumps without
                            // retracting the printer's rows, even if Init no longer matches
                            Some(
                                kind @ (tr::RecoveryFailureKind::EvalFault(_)
                                | tr::RecoveryFailureKind::TooManyNextStates
                                | tr::RecoveryFailureKind::NoMatchingInitialState
                                | tr::RecoveryFailureKind::NoMatchingTransition
                                | tr::RecoveryFailureKind::NullSuccessor),
                            ) => pending.failed(kind),
                            Some(kind) => {
                                return Err(recovery(&format!(
                                    "a worker's walk of the counterexample that fails ({kind:?})"
                                )));
                            }
                        };
                        fin.after_witness(m, rows, end, (&states, steps), counts)?
                    }
                    Witness::NotScheduled(end) => {
                        fin.after_witness(m, rows, end, (&states, steps), counts)?
                    }
                };
                *finalizing.done.borrow_mut() = Some(CompletedDisplay {
                    before: prints,
                    finalized,
                    labels: std::mem::take(&mut notes.borrow_mut().labels),
                });
                decided
            }
            (Some(finalizing), None) => {
                let fin = &finalizing.finalizers;
                let finalized = if initial {
                    let failure =
                        InitialFailure::new(fin.has_alias(), follow && mode != CheckMode::Dfid);
                    fin.initial(m, failure, &states[0], counts)?
                } else {
                    // an initial-state evaluation error, incomplete successor, or DFID
                    // successor trace, where TLC's finalizers evaluate neither ALIAS nor
                    // POSTCONDITION; DFID still prints each raw state row of the path
                    if !initial_eval_error && let Some(walk) = walk {
                        decided
                            .with_worker(pass(Some(walk), None)?)
                            .ok_or_else(|| {
                                recovery("a different counterexample for the worker's walk")
                            })?;
                    }
                    let rows = if partial.is_some() {
                        Some(path.len() + 1)
                    } else if mode == CheckMode::Dfid && !initial_eval_error {
                        Some(states.len())
                    } else {
                        None
                    };
                    let shown = rows.map(|rows| rows - usize::from(unshown.is_some()));
                    let error = unshown.as_ref().is_some_and(|met| met.printed);
                    Finalized::failure(fin.not_run(), shown, error)
                };
                *finalizing.done.borrow_mut() = Some(CompletedDisplay {
                    before: prints,
                    finalized,
                    labels: std::mem::take(&mut notes.borrow_mut().labels),
                });
                decided
            }
            (None, _) => match walk {
                Some(walk) => decided
                    .with_worker(pass(Some(walk), None)?)
                    .ok_or_else(|| recovery("a different counterexample for the postcondition"))?,
                None => decided,
            },
        };
        if finalizing.is_none()
            && let Some(fin) = fin
        {
            let mut done = self
                .finalizing
                .as_ref()
                .ok_or_else(mismatch)?
                .done
                .borrow_mut();
            done.as_mut()
                .ok_or_else(mismatch)?
                .finalized
                .transcript
                .append(fin.transcript(m));
        }
        let recovered = |rebuild_error| RecoveredTrace {
            decided,
            rebuild_error,
            unshown: unshown.clone(),
        };
        match decided.outcome() {
            TraceRecoveryOutcome::Succeeded => Ok(recovered(None)),
            TraceRecoveryOutcome::FailedLikeTlc(f)
                if f.phase() == RecoveryPhase::FinalActionRebuild =>
            {
                match f.kind() {
                    tr::RecoveryFailureKind::EvalFault(_) => match notes.into_inner().raised {
                        Some(message) => Ok(recovered(Some(message))),
                        None => Err(recovery("a rebuild fault without its error")),
                    },
                    tr::RecoveryFailureKind::TooManyNextStates
                    | tr::RecoveryFailureKind::NullSuccessor
                    | tr::RecoveryFailureKind::RecoveredNull => Ok(recovered(None)),
                    other => Err(recovery(&format!("a failed recovery ({other:?})"))),
                }
            }
            TraceRecoveryOutcome::FailedLikeTlc(f) => {
                Err(recovery(&format!("a failed recovery ({:?})", f.kind())))
            }
            TraceRecoveryOutcome::Unresolved(why) => {
                Err(recovery(&format!("an unresolved trace ({why:?})")))
            }
        }
    }
}

pub(super) fn replay_stack(decision: &tr::DecidedRecovery, replay: Replay) -> KeepCallStack {
    match decision.plan().context().mode.replay_rule() {
        ReplayRule::Recorded => KeepCallStack::Recorded(replay),
        ReplayRule::Override { .. } | ReplayRule::Off => match replay {
            Replay::Skipped => KeepCallStack::Cleared,
            Replay::Quiet | Replay::Deadlock | Replay::Violated(_) | Replay::Raised { .. } => {
                KeepCallStack::Kept
            }
        },
    }
}

/// [`replay_stack`] once TLC's replay of the step `failure` stopped met `replay`
pub(super) fn settled_stack(
    decision: &tr::DecidedRecovery,
    failure: &Failure,
    replay: Replay,
) -> KeepCallStack {
    let stack = replay_stack(decision, replay);
    match failure {
        Failure::Next(_) | Failure::ActionPropertyError { .. }
            if replay == Replay::Quiet
                && matches!(decision.stack_replay(stack), tr::StackReplay::Actions(_)) =>
        {
            KeepCallStack::Unrepeated
        }
        Failure::Next(_)
        | Failure::ActionPropertyError { .. }
        | Failure::Deadlock(_)
        | Failure::Invariant(..)
        | Failure::Property(..)
        | Failure::InitPropertyError { .. }
        | Failure::Liveness { .. } => stack,
    }
}

pub(super) fn expanded(states: usize) -> ExpandedState {
    if states <= 1 {
        ExpandedState::Initial
    } else {
        ExpandedState::Reached
    }
}

/// The refusal of a trace whose recovery raised `f`, which TLC raises recovering it too
fn recovered_fault(f: Fault) -> Fault {
    match f {
        u if u.is_refusal() => u,
        _ => recovery("an error"),
    }
}

/// The first step of a recovery pass that failed as TLC's does, and how
fn fails_like_tlc(evidence: &PassEvidence) -> Option<tr::RecoveryFailureKind> {
    [evidence.prefix, evidence.last_state, evidence.final_step]
        .into_iter()
        .find_map(|step| match step {
            StepEvidence::FailsLikeTlc(kind) => Some(kind),
            StepEvidence::Clean
            | StepEvidence::NotRequired
            | StepEvidence::NotGathered
            | StepEvidence::NotReached
            | StepEvidence::Undetermined(_) => None,
        })
}
