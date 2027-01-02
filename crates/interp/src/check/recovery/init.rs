//! TLC's second pass over Init, which places the error the first one met

use std::rc::Rc;

use crate::DiagnosticStack;
use crate::action::{Act, NextFault, Sink, Succ, enumerate_init};
use crate::diagnostic::{DiagnosticPass, EvaluationDiagnostic, Thrown};
use crate::early::Known;
use crate::error::{Fault, R, TlcError};
use crate::eval::{Machine, St, Stage};
use crate::fingerprint::State;
use crate::list::List;
use crate::memory::BudgetedVec;
use crate::value::Value;

use crate::check::dfid;
use crate::check::failure::recovery;
use crate::check::initial::{InitAtomError, InitialSite};
use crate::check::judge::{Breach, Checks, ConstraintError, scan_invariants};
use crate::check::recovery::render::Head;
use crate::check::report::{PrintPhase, Trace};
use crate::check::search::Search;
use crate::check::store::Admitted;
use crate::check::verdict::{
    CheckError, CheckRaised, InitDiagnostic, InitReported, InitStep, InitTotals, InitialContext,
    InvariantErrorAt, PropertyKind, StateAttachment, StateCheck, Verdict,
};
use crate::check::witness::{Evidence, WitnessMismatch};
use crate::startup::{InitialPart, Invariant, Ordinal};

pub(in crate::check) enum InitReplay {
    Evaluation {
        fault: TlcError,
        /// How many functions had been converted before Init
        converted: u64,
    },
    Check {
        /// Whether the first pass built a function checking this state or printing it, which
        /// the second then finds built and may fail on differently
        converted: bool,
        site: InitialSite,
        /// Whether Pass 1 stored this state in the seen set (not pruned by CONSTRAINT)
        stored: bool,
        fault: CheckError,
        context: Box<InitialContext>,
    },
    Live(InitAtomError),
}

/// The refusal of a second pass that finds a function built that the first held unbuilt, and then
/// fails another check or none
fn changed_by_printing() -> Fault {
    Fault::unsupported("printing a stored function changes the initial check on replay")
}

/// What the interpreter cannot tell of an error the second pass met
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Unfollowed {
    /// Whether the value the error was raised on holds a source, which decides the totals alone
    Source,
    /// Whether TLC raises this error or another in its place
    Error,
}

/// How TLC's second pass over Init raises an error, as far as the interpreter can tell
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Replayed {
    /// The pass raises it as this kind
    Known(CheckRaised),
    /// An operation on a value whose source the interpreter does not track, which TLC raises
    /// as a `FingerprintException` (going past it) only when the pass built that value
    Unfollowed(Unfollowed),
}

/// How a diagnostic pass with TLC's call-stack tool raises an error of kind `raised`, from
/// where the replay placed it: an operation on a value the pass built raises a
/// `FingerprintException` (which TLC's second pass over Init goes past, counting every initial
/// state), and an error raised outside any value's source, the evaluator's own included, is
/// raised where it is, keeping its own kind. A core error the replay did not place is of unknown
/// source
fn replayed(raised: CheckRaised, thrown: Option<Thrown>) -> Replayed {
    match (raised, thrown) {
        // the pass tests the value for a Boolean itself, past any operation on a value
        (CheckRaised::NotBoolean | CheckRaised::Runtime, _) => Replayed::Known(raised),
        (CheckRaised::Sourced, _) | (_, Some(Thrown::Fingerprint)) => {
            Replayed::Known(CheckRaised::Sourced)
        }
        (_, Some(Thrown::UnknownError)) => Replayed::Unfollowed(Unfollowed::Error),
        (_, Some(Thrown::UnknownSource)) | (CheckRaised::Tlc, None) => {
            Replayed::Unfollowed(Unfollowed::Source)
        }
        (CheckRaised::Tlc | CheckRaised::Undefined, Some(Thrown::Nested)) => {
            Replayed::Known(CheckRaised::Runtime)
        }
        (CheckRaised::Undefined, None)
        | (
            CheckRaised::Method | CheckRaised::Module | CheckRaised::Overflow | CheckRaised::Assert,
            Some(Thrown::Nested) | None,
        ) => Replayed::Known(raised),
    }
}

/// The error that stops the second pass checking an initial state, or that it goes past
enum Pass2 {
    Unprintable(String),
    InitError(StateCheck, CheckError, CheckRaised),
    AtomError {
        atom: String,
        message: CheckError,
        raised: CheckRaised,
    },
    InvError {
        k: Ordinal<Invariant>,
        state: List<Value>,
        pruned: bool,
        message: CheckError,
        raised: CheckRaised,
    },
    InitPropError {
        k: Ordinal<InitialPart>,
        message: CheckError,
        raised: CheckRaised,
    },
}

/// How far TLC's second pass over Init got
struct SecondPass {
    /// Whether Init gives all its states before any is checked, as under `--dfid`
    batch: bool,
    /// The lines printed before the pass
    prints_before: usize,
    generated: u64,
    /// The states counted so far by a pass that went past an error
    past: Option<u64>,
    stop: Option<Pass2>,
    /// Where the pass placed the error of the check it repeats
    placed: Option<EvaluationDiagnostic>,
    /// The state the pass found failing a check
    reported: Option<(InitReported, List<Value>)>,
    /// What is unknown of an error the pass went past
    unfollowed: Option<Unfollowed>,
    /// The class the evaluation raised the error with, which a value's source may have replaced
    repeated: Option<CheckRaised>,
}

impl SecondPass {
    fn new(batch: bool, prints_before: usize) -> SecondPass {
        SecondPass {
            batch,
            prints_before,
            generated: 0,
            past: None,
            stop: None,
            placed: None,
            reported: None,
            unfollowed: None,
            repeated: None,
        }
    }

    /// [`replayed`] in this pass, which goes past an error of unknown source as if it were a
    /// `FingerprintException`, noting it so the pass can tell afterwards whether the source
    /// changed TLC's answer
    fn replayed(&mut self, m: &Machine<'_>, raised: CheckRaised) -> CheckRaised {
        self.repeated = Some(raised);
        match replayed(raised, m.thrown()) {
            Replayed::Known(r) => r,
            Replayed::Unfollowed(what) => {
                self.unfollowed = Some(what);
                CheckRaised::Sourced
            }
        }
    }

    /// Stops the pass at `stop`. Like the methods below, it returns whether the pass goes on
    fn stop_at(&mut self, stop: Pass2) -> bool {
        self.stop = Some(stop);
        false
    }

    /// Stops the pass at `stop`, or goes past it where TLC does on an error of kind `raised`
    fn raise(&mut self, raised: CheckRaised, stop: Pass2) -> bool {
        self.stop = Some(stop);
        if raised.counts_past() {
            self.past = Some(self.generated);
        }
        raised.counts_past()
    }

    /// Raises the error `check` met deciding whether an initial state is in the model
    fn init_error(&mut self, m: &Machine<'_>, check: StateCheck, f: Fault) -> R<bool> {
        let Some(raised) = CheckRaised::of(&f) else {
            return Err(f);
        };
        let raised = self.replayed(m, raised);
        let stop = Pass2::InitError(check, CheckError::raised(f)?, raised);
        Ok(self.raise(raised, stop))
    }

    /// Stops the pass at the initial state `t`, which fails `check`
    fn report(&mut self, check: InitReported, t: &List<Value>) -> bool {
        self.reported = Some((check, t.clone()));
        false
    }

    /// Places the error the pass stopped at, if it did, which must be the `fault` the first
    /// pass met at `site`. TLC reports that one, and the other only where it places it, where
    /// the first pass `converted` a function between the two
    fn place(
        &mut self,
        m: &Machine<'_>,
        (site, fault): (InitialSite, &CheckError),
        converted: bool,
    ) -> R<()> {
        let Some(stop) = &mut self.stop else {
            return Ok(());
        };
        let (replayed_site, replayed_fault) = match stop {
            Pass2::InitError(check, message, _) => (InitialSite::Admission(*check), message),
            Pass2::InvError { k, message, .. } => (InitialSite::Invariant(*k), message),
            Pass2::InitPropError { k, message, .. } => (InitialSite::Property(*k), message),
            Pass2::Unprintable(_) | Pass2::AtomError { .. } => {
                return Err(Fault::Internal(
                    "a different error checking an initial state".into(),
                ));
            }
        };
        let repeated = fault.replayed_as(replayed_fault) || m.error_escaped();
        match (replayed_site == site, repeated, converted) {
            (true, true, _) | (true, false, true) => {}
            (false, _, true) => return Err(changed_by_printing()),
            (false, _, false) | (true, false, false) => {
                return Err(Fault::Internal(
                    "a different failure replaying initial checks".into(),
                ));
            }
        }
        // a pass that goes past the error keeps pushing onto TLC's frozen stack
        // an error of unknown source counts as TLC's only if no state follows it,
        // where TLC stops there with nothing pushed
        self.placed = Some(match self.past {
            Some(_) if self.unfollowed.is_none() => m.diagnostic_going_on(replayed_fault),
            Some(_) | None => m.diagnostic_at(replayed_fault),
        });
        if !repeated {
            *replayed_fault = fault.clone();
        }
        Ok(())
    }

    /// Places `fault`, which the first pass met, where a pass that skips its state met an error
    /// on a later one, which may be another. An error of unknown source is raised there too, as
    /// `--dfid` stops its second pass at any error
    fn place_later(&mut self, m: &Machine<'_>, first: &CheckError) -> R<()> {
        self.unfollowed = None;
        let fault = match &self.stop {
            None => return Ok(()),
            Some(
                Pass2::InitError(_, message, _)
                | Pass2::InvError { message, .. }
                | Pass2::InitPropError { message, .. },
            ) => message,
            Some(Pass2::Unprintable(_) | Pass2::AtomError { .. }) => {
                return Err(Fault::unsupported(
                    "an initial state under --dfid that TLC fails to print on its second pass",
                ));
            }
        };
        // `DFIDModelChecker` catches a `FingerprintException` as any other error
        let stack = match m.diagnostic_at(fault).stack {
            DiagnosticStack::Fingerprint { frames, .. } => DiagnosticStack::Nested(frames),
            stack @ (DiagnosticStack::Nested(_)
            | DiagnosticStack::State { .. }
            | DiagnosticStack::Unplaced) => stack,
        };
        self.placed.get_or_insert(EvaluationDiagnostic {
            fault: first.clone(),
            stack,
        });
        Ok(())
    }

    /// TLC goes past an error of unknown source, counting every initial state after it, only
    /// when the pass built the value it applied to. So where Init gives a state after it, the
    /// error stands but neither its totals nor the stack TLC places it with are known. This is
    /// the only place that leaves the totals of an answer out for want of a source
    fn settle_unfollowed(&mut self, failed: bool) -> R<()> {
        let Some(unfollowed) = self.unfollowed else {
            return Ok(());
        };
        if failed {
            return Err(Fault::unsupported(
                "an error checking an initial state, on a value whose source the \
                 interpreter does not track, where Init fails on a later one and TLC \
                 meets that only when its second pass built that value",
            ));
        }
        let last = self.past.take() == Some(self.generated);
        match (last, unfollowed) {
            (true, Unfollowed::Source | Unfollowed::Error) => {}
            (false, Unfollowed::Source) => {
                if let Some(placed) = &mut self.placed {
                    placed.stack = DiagnosticStack::Unplaced;
                }
            }
            (false, Unfollowed::Error) => {
                return Err(Fault::unsupported(
                    "an error checking an initial state, where TLC raises one of two and \
                     counts the initial states after it for only one of them, and the \
                     interpreter cannot tell which",
                ));
            }
        }
        match self.stop.as_mut() {
            Some(
                Pass2::InitError(_, _, raised)
                | Pass2::AtomError { raised, .. }
                | Pass2::InvError { raised, .. }
                | Pass2::InitPropError { raised, .. },
            ) => {
                *raised = match last {
                    true => CheckRaised::Runtime,
                    false => CheckRaised::Tlc,
                }
            }
            Some(Pass2::Unprintable(_)) | None => {}
        }
        Ok(())
    }
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    fn replay_initial_invariants(
        &mut self,
        t: &List<Value>,
        pruned: bool,
    ) -> R<Option<(Ordinal<Invariant>, Breach)>> {
        let _level = self.m.at_level(1);
        scan_invariants(self.m, self.props, St::Full(t), |name| {
            let Some(cont) = &mut self.cont else {
                return Ok(false);
            };
            if cont.shows_diagnostics() {
                let trace =
                    self.render(&[(t.clone(), None, pruned, None)], Head::Violated(name))?;
                let display = self.show_initial_again(t)?;
                self.cont.as_mut().expect("continued replay").diagnostic(
                    name.to_owned(),
                    trace,
                    display,
                );
            }
            Ok(true)
        })
    }

    /// CallStackTool repeats Init with the registers and seen states of the first pass
    /// It forces initial checks even on repeats but adds only new states to LiveCheck
    pub(in crate::check) fn replay_init(
        &mut self,
        cause: InitReplay,
        level: &mut BudgetedVec<u32>,
    ) -> R<(Verdict, Option<Trace>)> {
        let batch = self.deepens();
        let prior_level = level.len() as u64;
        let m = self.m;
        let conversions = m.functions_converted();
        if let Some(g) = &mut self.graph {
            g.init_stopped(self.stats.generated);
        }
        let mut pass = SecondPass::new(batch, m.output.prints.len());
        m.start_diagnostic(DiagnosticPass::Init);
        let res = self.run_second_pass(&mut pass, &cause, level)?;
        if let Some(d) = pass.placed.as_mut() {
            m.keep_frozen_pushes(d);
        }
        let caught = m.finish_diagnostic();
        // a limit or the memory gate stopped the second pass, whose counts are then not TLC's
        let res = match res {
            Err(f) if self.stopped_short() => return Err(f.fault),
            res => res,
        };
        pass.settle_unfollowed(res.is_err())?;
        let live = match cause {
            InitReplay::Check {
                site,
                stored: true,
                fault,
                context,
                ..
            } if batch => {
                if let Err(f) = res {
                    return Err(f.fault);
                }
                return self.settle_skipped(&mut pass, site, fault, context);
            }
            InitReplay::Check {
                context,
                converted,
                site,
                fault,
                ..
            } => {
                if let Err(f) = res {
                    return Err(f.fault);
                }
                if pass.placed.is_none() && pass.reported.is_none() && !batch {
                    let queue = level.len() as u64;
                    return self.settle_unrepeated_check(&pass, (site, fault), context, queue);
                }
                if converted && pass.placed.is_none() {
                    return Err(changed_by_printing());
                }
                if let Some(raised) = pass.repeated {
                    E::initial_class(self, raised)?;
                }
                let expected = if batch { prior_level } else { self.stats.queue };
                self.settle_check(&mut pass, context, level.len() as u64 == expected)?;
                None
            }
            InitReplay::Evaluation { fault, converted } => {
                if res.is_ok()
                    && conversions != converted
                    && pass.stop.is_none()
                    && pass.placed.is_none()
                {
                    if batch {
                        return Err(Fault::unsupported(
                            "an error evaluating Init under --dfid that TLC's second pass does \
                             not meet again, after which it exits 0",
                        ));
                    }
                    return self.settle_unrepeated(&pass, fault, level.len() as u64);
                }
                return self.settle_evaluation(&pass, res, fault, caught);
            }
            InitReplay::Live(error) => Some(error),
        };
        self.stats.queue(if batch { 0 } else { level.len() as u64 });
        if let Some(stop) = pass.stop.take() {
            self.stats.generated(pass.generated);
            let all_initial = pass.past.filter(|_| res.is_ok());
            return self.stopped_verdict(stop, pass.generated, all_initial);
        }
        if let Err(f) = res {
            return self.failed_verdict(f, pass.generated);
        }
        // TLC resets numberOfInitialStates before Pass 2 and increments it on every emitted
        // initial state, including duplicates and CONSTRAINT-pruned states
        self.stats.generated(pass.generated);
        let error = live.ok_or_else(|| recovery("initial check did not repeat"))?;
        // TLC reports the atom's error between the prints of the two passes
        let replayed = m.output.prints.split_off(pass.prints_before);
        m.output.prints.within(PrintPhase::Replay, || {
            replayed.into_iter().for_each(|v| m.output.prints.record(v));
        });
        self.live_verdict(error, pass.reported)
    }

    /// Enumerates Init again, rechecking each state it gives, and returns how Init itself ended
    fn run_second_pass(
        &mut self,
        pass: &mut SecondPass,
        cause: &InitReplay,
        level: &mut BudgetedVec<u32>,
    ) -> R<Result<(), NextFault>> {
        let (m, init) = (self.m, self.init);
        let mut next = vec![None; self.prog.hir.vars.len()];
        if pass.batch {
            let mut all = dfid::Batch::default();
            m.enter_stage(Stage::Init);
            let mut collect = |vars: &[Option<Value>], act: &_| {
                m.output.regenerated.initial();
                all.collect(m, vars, act)
            };
            let mut sink = Sink::Batch(&mut collect);
            let built = m
                .output
                .regenerated
                .of_init(true, || enumerate_init(m, init, &mut next, &mut sink, None));
            m.enter_stage(Stage::Search);
            if let Err(f) = built {
                return Ok(Err(f));
            }
            let states = all.states();
            pass.generated = states.len() as u64;
            for (values, _) in states {
                let t = Succ::complete(&values)
                    .ok_or_else(|| WitnessMismatch::IncompleteBatchInitState.into_fault())?;
                if !self.second_pass_state(pass, cause, t, level)? {
                    break;
                }
            }
            Ok(Ok(()))
        } else {
            let mut emit =
                |t: Succ<'_>, _: &Act, _: &Known| self.second_pass_state(pass, cause, t, level);
            let mut sink = Sink::new(&mut emit);
            m.enter_stage(Stage::Init);
            let out = m
                .output
                .regenerated
                .of_init(true, || enumerate_init(m, init, &mut next, &mut sink, None));
            m.enter_stage(Stage::Search);
            Ok(out)
        }
    }

    /// Takes one state of the second pass, returning whether the pass goes on
    fn second_pass_state(
        &mut self,
        pass: &mut SecondPass,
        cause: &InitReplay,
        t: Succ<'_>,
        level: &mut BudgetedVec<u32>,
    ) -> R<bool> {
        if !pass.batch {
            self.m.output.regenerated.initial();
        }
        if let Some(n) = &mut pass.past {
            if pass.batch {
                return Ok(false);
            }
            *n += 1;
            // a count cut short by a limit is not TLC's, so the limit stops the check
            self.within_time()?;
            return Ok(true);
        }
        let t = t.to_list();
        if !pass.batch {
            pass.generated += 1;
        }
        if self.prog.uses_trace {
            let rec = self.m.state_record(&t)?;
            *self.m.search.trace_prefix.borrow_mut() = Some(vec![rec]);
        }
        let going_on = self.recheck_initial(pass, &t, level);
        // a callback stops enumeration with Ok(false), while Init's frames are still active
        if let InitReplay::Check {
            site,
            stored,
            fault,
            converted,
            ..
        } = cause
        {
            if pass.batch && *stored {
                pass.place_later(self.m, fault)?;
            } else {
                pass.place(self.m, (*site, fault), *converted)?;
            }
        }
        if self.prog.uses_trace {
            *self.m.search.trace_prefix.borrow_mut() = None;
        }
        going_on
    }

    /// Repeats the checks of initial state `t`, noting in `pass` what stops it, and returns
    /// whether it goes on
    fn recheck_initial(
        &mut self,
        pass: &mut SecondPass,
        t: &List<Value>,
        level: &mut BudgetedVec<u32>,
    ) -> R<bool> {
        let constrained =
            (self.m).state_constraints_hold(St::Full(t), 1, &Known::NONE, self.checks);
        let kept = match constrained {
            Ok(kept) => kept,
            Err(error) => {
                let check = self.prog.written_constraints.checks(error.place());
                return match error {
                    ConstraintError::NotBoolean(_, why) => {
                        let raised = CheckRaised::NotBoolean;
                        Ok(pass.stop_at(Pass2::InitError(check, why, raised)))
                    }
                    ConstraintError::Raised(_, f) => pass.init_error(self.m, check, f),
                };
            }
        };
        if kept {
            let derived = match self.derived_key(State::Built(t), 1) {
                Ok(d) => d,
                Err(f) => {
                    if let Some(err) = self.unprintable(t, &f)? {
                        return Ok(pass.stop_at(Pass2::Unprintable(err.to_string())));
                    }
                    // `CallStackTool` handles neither exception this can be, so the pass goes on
                    if self.prog.plan.view.is_none()
                        && self.prog.plan.symmetry.is_none()
                        && self.m.unlisted_variable(t, &f)
                    {
                        let raised = CheckRaised::Sourced;
                        let check = self.identity();
                        let stop = Pass2::InitError(check, CheckError::raised(f)?, raised);
                        return Ok(pass.raise(raised, stop));
                    }
                    return pass.init_error(self.m, self.identity(), f);
                }
            };
            self.room(Some(level))?;
            let admitted = self.admit(State::Built(t), derived, None, || None, 1)?;
            // `DFIDModelChecker.doInit` checks a kept state only where its fingerprint is new,
            // on its second pass too
            if pass.batch && !matches!(admitted, Admitted::New(_)) {
                return Ok(true);
            }
            if let Admitted::New(id) = admitted {
                level.push_within_capacity(id);
                if let Some(g) = &mut self.graph {
                    let state = &self.nodes[id as usize].state;
                    g.initial(self.m, state, pass.generated, level.len() as u64)?;
                }
                if let Some((atom, error)) = self.liveness_init(id)? {
                    let message = CheckError::raised(error.fault().clone())?;
                    let raised =
                        CheckRaised::of(error.fault()).ok_or_else(|| error.fault().clone())?;
                    // an error of unknown source keeps its kind, whose totals are then unknown
                    let raised = match replayed(raised, self.m.thrown()) {
                        Replayed::Known(placed) => placed,
                        Replayed::Unfollowed(_) => raised,
                    };
                    let stop = Pass2::AtomError {
                        atom,
                        message,
                        raised,
                    };
                    return Ok(pass.raise(raised, stop));
                }
            }
        }
        // the breadth-first second pass runs with `forceChecks = true`, checking invariants and
        // impliedInits on every state (seen or new, kept or pruned)
        if self.checks != Checks::Temporal {
            if let Some((k, breach)) = self.replay_initial_invariants(t, !kept)? {
                return Ok(match breach {
                    Breach::False => {
                        let name = self.props.invariants[k].name.clone();
                        pass.report(InitReported::Invariant(name), t)
                    }
                    Breach::Error { message, raised } => {
                        let raised = pass.replayed(self.m, raised);
                        let stop = Pass2::InvError {
                            k,
                            state: t.clone(),
                            pruned: !kept,
                            message,
                            raised,
                        };
                        pass.raise(raised, stop)
                    }
                });
            }
            if let Some((k, breach)) = self.init_properties(St::Full(t))? {
                return Ok(match breach {
                    Breach::False => {
                        let name = self.props.init_props[k].name.clone();
                        pass.report(InitReported::Property(name), t)
                    }
                    Breach::Error { message, raised } => {
                        let raised = pass.replayed(self.m, raised);
                        pass.raise(raised, Pass2::InitPropError { k, message, raised })
                    }
                });
            }
        }
        self.within_limits()?;
        Ok(true)
    }

    /// The verdict of a check that failed on a kept initial state under `--dfid`, whose second
    /// pass skips every state the first one kept. TLC exits as for an error only where a later
    /// initial state raises one on that pass, and with 0 otherwise
    fn settle_skipped(
        &mut self,
        pass: &mut SecondPass,
        site: InitialSite,
        fault: CheckError,
        context: Box<InitialContext>,
    ) -> R<(Verdict, Option<Trace>)> {
        let Some(diagnostic) = pass.placed.take() else {
            return Err(Fault::unsupported(
                "evaluating an initial check failed on a kept state under --dfid, where TLC's \
                 second pass skips the initial states already seen, meets no other error, and \
                 exits 0",
            ));
        };
        self.m
            .output
            .init_diagnostic
            .replace(Some(InitDiagnostic::Evaluation {
                context,
                diagnostic,
                prints: self.m.output.prints.split_off(pass.prints_before),
            }));
        self.stats.generated(pass.generated);
        self.stats.queue(0);
        Ok((self.failed_check(site, fault, InitTotals::SoFar), None))
    }

    /// The verdict of the check at `site`, which raised `fault` on an initial state
    fn failed_check(&self, site: InitialSite, fault: CheckError, totals: InitTotals) -> Verdict {
        match site {
            InitialSite::Admission(check) => Verdict::InitError {
                message: fault,
                at: InitStep::State(check, totals),
            },
            InitialSite::Invariant(k) => Verdict::InvariantError {
                invariant: self.props.invariants[k].name.clone(),
                message: fault,
                at: InvariantErrorAt::Initial(totals),
            },
            InitialSite::Property(k) => Verdict::InitPropertyError {
                atom: self.props.init_props[k].atom(),
                message: fault,
                totals,
            },
        }
    }

    /// The verdict of the check at `site`, which raised `fault` in the first pass and nothing in
    /// the second. Only the form in which each pass finds a function can tell them apart: the
    /// first may have built one the second finds built, and the second builds only its copies
    fn settle_unrepeated_check(
        &mut self,
        pass: &SecondPass,
        (site, fault): (InitialSite, CheckError),
        context: Box<InitialContext>,
        queue: u64,
    ) -> R<(Verdict, Option<Trace>)> {
        if matches!(fault, CheckError::Raised(TlcError::Undefined(_))) {
            return Err(Fault::unsupported(
                "an undefined value checking an initial state, which a replay did not meet again",
            ));
        }
        let prints = self.m.output.prints.split_off(pass.prints_before);
        (self.m.output.init_diagnostic)
            .replace(Some(InitDiagnostic::Unrepeated { context, prints }));
        self.stats.generated(pass.generated);
        self.stats.queue(queue);
        Ok((self.failed_check(site, fault, InitTotals::Unrepeated), None))
    }

    /// Records how the second pass placed a failed initial check, whose counts it repeats
    fn settle_check(
        &self,
        pass: &mut SecondPass,
        context: Box<InitialContext>,
        same_level: bool,
    ) -> R<()> {
        if pass.generated != self.stats.generated || !same_level {
            return Err(Fault::Internal(
                "different counts replaying initial checks".into(),
            ));
        }
        let diagnostic = pass
            .placed
            .take()
            .ok_or_else(|| Fault::Internal("an initial check that did not fail again".into()))?;
        self.m
            .output
            .init_diagnostic
            .replace(Some(InitDiagnostic::Evaluation {
                context,
                diagnostic,
                prints: self.m.output.prints.split_off(pass.prints_before),
            }));
        Ok(())
    }

    /// The verdict of an Init whose evaluation failed with `fault` on a function the pass over
    /// it again found built
    fn settle_unrepeated(
        &mut self,
        pass: &SecondPass,
        fault: TlcError,
        queue: u64,
    ) -> R<(Verdict, Option<Trace>)> {
        let prints = self.m.output.prints.split_off(pass.prints_before);
        let mut diagnostic = self.m.output.init_diagnostic.borrow_mut();
        match diagnostic.as_mut() {
            Some(InitDiagnostic::Predicate { prints: lines, .. }) => *lines = prints,
            Some(InitDiagnostic::Evaluation { .. } | InitDiagnostic::Unrepeated { .. }) | None => {
                *diagnostic = Some(InitDiagnostic::Unrepeated {
                    context: Box::new(InitialContext::Predicate),
                    prints,
                });
            }
        }
        drop(diagnostic);
        self.stats.generated(pass.generated);
        self.stats.queue(queue);
        Ok((
            Verdict::InitError {
                message: CheckError::Raised(fault),
                at: InitStep::Unrepeated,
            },
            None,
        ))
    }

    /// The verdict of an Init whose evaluation failed with `fault`, which must fail so again
    fn settle_evaluation(
        &mut self,
        pass: &SecondPass,
        res: Result<(), NextFault>,
        fault: TlcError,
        caught: Option<EvaluationDiagnostic>,
    ) -> R<(Verdict, Option<Trace>)> {
        // the replay can attach a record key's source to the same comparison error
        let message = CheckError::Raised(fault);
        match res {
            Err(f) if f.fault.is_refusal() => return Err(f.fault),
            Err(f)
                if f.partial.is_none()
                    && TlcError::of(&f.fault)
                        .is_some_and(|error| message.replayed_as(&CheckError::Raised(error)))
                    && pass.stop.is_none() => {}
            _ => {
                return Err(Fault::unsupported(
                    "Init did not repeat its evaluation error",
                ));
            }
        }
        let prints = self.m.output.prints.split_off(pass.prints_before);
        let mut diagnostic = self.m.output.init_diagnostic.borrow_mut();
        if let Some(caught) = caught {
            match diagnostic.as_mut() {
                Some(InitDiagnostic::Predicate { stack, .. }) => {
                    if let DiagnosticStack::Nested(frames) = caught.stack {
                        *stack = frames;
                    }
                }
                None => {
                    *diagnostic = Some(InitDiagnostic::Evaluation {
                        context: Box::new(InitialContext::Predicate),
                        diagnostic: caught,
                        prints: Vec::new(),
                    })
                }
                Some(InitDiagnostic::Evaluation { .. } | InitDiagnostic::Unrepeated { .. }) => {}
            }
        }
        match diagnostic.as_mut() {
            Some(
                InitDiagnostic::Predicate { prints: lines, .. }
                | InitDiagnostic::Evaluation { prints: lines, .. }
                | InitDiagnostic::Unrepeated { prints: lines, .. },
            ) => *lines = prints,
            None => {
                return Err(Fault::unsupported(
                    "an error evaluating Init that its replay did not place",
                ));
            }
        }
        self.stats.generated(pass.generated);
        Ok((
            Verdict::InitError {
                message,
                at: InitStep::Predicate,
            },
            None,
        ))
    }

    /// The verdict of the error `stop` the second pass raised after `generated` states, where
    /// `all` counts every initial state if the pass went past it
    fn stopped_verdict(
        &mut self,
        stop: Pass2,
        generated: u64,
        all: Option<u64>,
    ) -> R<(Verdict, Option<Trace>)> {
        let verdict = match stop {
            Pass2::Unprintable(message) => Verdict::InitError {
                message: CheckError::Unprintable(message),
                at: InitStep::Unprintable,
            },
            Pass2::InitError(check, message, r) => Verdict::InitError {
                message,
                at: InitStep::State(check, r.totals(generated, all)),
            },
            Pass2::AtomError {
                atom,
                message,
                raised,
            } => Verdict::InitPropertyError {
                atom,
                message,
                totals: raised.totals(generated, all),
            },
            Pass2::InitPropError { k, message, raised } => Verdict::InitPropertyError {
                atom: self.props.init_props[k].atom(),
                message,
                totals: raised.totals(generated, all),
            },
            Pass2::InvError {
                k,
                state,
                pruned,
                message,
                raised,
            } => {
                let name = self.props.invariants[k].name.clone();
                let trace =
                    self.render(&[(state, None, pruned, None)], Head::InvariantError(&name))?;
                let verdict = Verdict::InvariantError {
                    invariant: name,
                    message,
                    at: InvariantErrorAt::Initial(raised.totals(generated, all)),
                };
                return Ok((verdict, Some(trace)));
            }
        };
        Ok((verdict, None))
    }

    /// The verdict of a second pass whose Init failed itself, after `generated` states
    fn failed_verdict(&mut self, f: NextFault, generated: u64) -> R<(Verdict, Option<Trace>)> {
        match (f.fault, f.partial) {
            (
                Fault::Eval(message)
                | Fault::Method(message)
                | Fault::Sourced(message)
                | Fault::Undefined(message),
                Some(partial),
            ) => {
                let last = (Rc::from(partial.vars), None, false);
                let t = self.render_with(&[], Some(&last), Head::InitIncomplete)?;
                // TLC's DoInitFunctor increments numOfGenStates before checking allAssigned()
                self.stats.generated(generated + 1);
                Ok((
                    Verdict::InitError {
                        message: CheckError::Incomplete(message),
                        at: InitStep::Incomplete,
                    },
                    Some(t),
                ))
            }
            (fault, _) if fault.is_tlc_error() => {
                self.stats.generated(generated);
                Ok((
                    Verdict::InitError {
                        message: CheckError::raised(fault)?,
                        at: InitStep::Predicate,
                    },
                    None,
                ))
            }
            (fault, _) => Err(fault),
        }
    }

    /// The verdict of a temporal atom that failed on an initial state in the first pass, where
    /// the second pass found the state in `reported` failing a check, if any
    fn live_verdict(
        &mut self,
        InitAtomError { state, atom, error }: InitAtomError,
        reported: Option<(InitReported, List<Value>)>,
    ) -> R<(Verdict, Option<Trace>)> {
        let attachment = CheckRaised::of(&error.to_fault())
            .map(|raised| StateAttachment::of(self.init_batch(), raised))
            .ok_or_else(|| error.to_fault())?;
        // the second pass prints the state it found failing a check, past the error's own
        let shown = match (&reported, attachment) {
            (Some((check, state)), _) => Some((
                state.clone(),
                match check {
                    InitReported::Invariant(name) => Head::Violated(name),
                    InitReported::Property(name) => Head::Property(PropertyKind::Initial, name),
                },
            )),
            (None, StateAttachment::Named) => Some((
                self.nodes[state as usize].state.clone(),
                Head::InitTemporal(&atom),
            )),
            (None, StateAttachment::Alone) => None,
        };
        let trace = shown
            .map(|(state, head)| self.render(&[(state, None, false, None)], head))
            .transpose()?;
        let reported = reported.map(|(check, _)| check);
        Ok((
            Verdict::InitTemporalError {
                atom,
                error,
                reported,
                totals: InitTotals::SoFar,
            },
            trace,
        ))
    }
}
