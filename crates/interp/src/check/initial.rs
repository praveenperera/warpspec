//! Init's states, each checked as TLC generates it

use std::cell::Cell;
use std::rc::Rc;
use std::time::{Duration, Instant};

use warpspec_abi::check_order::{CheckMode, InitBatch, InvariantScan};
use warpspec_abi::wire::claim;

use crate::ShownState;
use crate::action::{Sink, Succ, enumerate_init, generation_result};
use crate::check::PrintPhase;
use crate::early::Known;
use crate::error::{Fault, R, TlcError};
use crate::eval::{Ctx, Machine, St};
use crate::fingerprint::State;
use crate::list::List;
use crate::load::Program;
use crate::memory::BudgetedVec;
use crate::par::{self, Handoff, ParPool};
use crate::render::show_state;
use crate::value::{self, Value};

use crate::check::dfid;
use crate::check::failure::{At, FailedPart, Failure};
use crate::check::judge::{Breach, Checks};
use crate::check::limits::{Limits, Progress};
use crate::check::recovery::RecoverFrom;
use crate::check::recovery::init::InitReplay;
use crate::check::recovery::render::Head;
use crate::check::report::Trace;
use crate::check::search::{RowCounts, Search};
use crate::check::store::Admitted;
use crate::check::verdict::{
    CheckError, CheckRaised, InitStep, InitTotals, InitialContext, InvariantErrorAt,
    StateAttachment, StateCheck, Verdict,
};
use crate::check::witness::{Evidence, mismatch};
use crate::startup::{InitialPart, Invariant, Ordinal};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum InitialSite {
    Admission(StateCheck),
    Invariant(Ordinal<Invariant>),
    Property(Ordinal<InitialPart>),
}

pub(super) struct InitAtomError {
    pub(super) state: u32,
    pub(super) atom: String,
    pub(super) error: TlcError,
}

/// How long a bounded search walks Init's first choice on its own before it hands the rest
/// to the workers, so a small Init never starts them
const FAN_AFTER: Duration = Duration::from_millis(5);

/// The members of Init's first choice one window hands to the workers
const FAN_CHUNK: usize = 1024;

/// A parallel Init's coordinator ([`crate::action::Fanout`]): it starts the worker pool once
/// Init's first choice looks worth it and hands the workers windows of its members
struct InitFan<'a, 'm, 'p> {
    pub(super) m: &'m Machine<'p>,
    pub(super) prog: &'p Program,
    pub(super) limits: Limits,
    /// What the workers take over, none once the pool has it or where they cannot
    pub(super) handoff: Option<Handoff>,
    /// Whether the workers may evaluate the invariants: they read no `TLCGet("level")`
    pub(super) check_invs: bool,
    /// When the walk reached the choice
    pub(super) started: Option<Instant>,
    pub(super) pool: &'a mut Option<ParPool>,
    /// What the next state's emission learns of its invariants
    hint: &'a Cell<bool>,
    /// The pool did not start, so the walk stays on this thread
    no_pool: bool,
    /// A worker gave a member up, so it may hold interned values the coordinator lacks
    gave_up: bool,
}

impl crate::action::Fanout for InitFan<'_, '_, '_> {
    fn wants(&mut self, n: u128, done: u128) -> bool {
        if self.no_pool || n.saturating_sub(done) < 2 {
            return false;
        }
        let started = *self.started.get_or_insert_with(Instant::now);
        // a search with no limit was handed on as no small one, so its workers start at once
        let bounded = self.limits.max_distinct.is_some() || self.limits.max_elapsed.is_some();
        if bounded && started.elapsed() < FAN_AFTER {
            return false;
        }
        if self.pool.is_none() {
            *self.pool = self.handoff.take().and_then(|handoff| {
                ParPool::new(self.m, self.prog, handoff, &self.limits, self.m.deadline())
            });
            self.no_pool = self.pool.is_none();
        }
        self.pool.is_some()
    }

    fn chunk(&self) -> usize {
        FAN_CHUNK
    }

    fn window(&mut self, members: Vec<Value>) -> R<crate::action::Window> {
        let pool = self
            .pool
            .as_ref()
            .expect("a window follows the pool's start");
        let window = pool.init_window(self.m, self.prog, &members, self.check_invs)?;
        if window.then == crate::action::WindowEnd::HandBack {
            self.gave_up = true;
        }
        Ok(window)
    }

    fn hint(&mut self, invariants_hold: bool) {
        self.hint.set(invariants_hold);
    }
}

/// What checking an initial state found
pub(super) enum Initial {
    /// The failure that stops the search there, if any
    Checked(Option<Failure>),
    /// An error TLC raises deciding whether to keep it, in TLC's words, and its kind
    Raised(StateCheck, CheckError, CheckRaised),
    /// An error fingerprinting a state whose variable holds an unsorted set enumeration that
    /// TLC also fails to print (`errState.toString()` throws uncaught, exit 255)
    Unprintable(String),
    /// An error evaluating a temporal PROPERTY's tableau state predicate on this initial state
    /// (`LiveCheck.addInitState`), which triggers TLC's second pass over Init
    LiveError(InitAtomError),
}

impl Initial {
    pub(super) fn failure(&self) -> Option<(InitialSite, &CheckError, CheckRaised, bool)> {
        match self {
            Self::Raised(check, fault, raised) => {
                Some((InitialSite::Admission(*check), fault, *raised, false))
            }
            Self::Checked(Some(Failure::Invariant(k, at, Breach::Error { message, raised }))) => {
                Some((
                    InitialSite::Invariant(*k),
                    message,
                    *raised,
                    matches!(at, At::Kept(_)),
                ))
            }
            Self::Checked(Some(Failure::InitPropertyError {
                k,
                at,
                message,
                raised,
            })) => Some((
                InitialSite::Property(*k),
                message,
                *raised,
                matches!(at, At::Kept(_)),
            )),
            Self::Checked(
                None
                | Some(
                    Failure::Invariant(_, _, Breach::False)
                    | Failure::Deadlock(_)
                    | Failure::Next(_)
                    | Failure::Property(..)
                    | Failure::ActionPropertyError { .. }
                    | Failure::Liveness { .. },
                ),
            )
            | Self::Unprintable(_)
            | Self::LiveError(_) => None,
        }
    }
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    pub(super) fn initial_failure(
        &mut self,
        progress: &mut dyn FnMut(Progress),
        past_init: Fault,
    ) -> R<(Verdict, Option<Trace>)> {
        self.initial_only(progress)?.ok_or(past_init)
    }

    pub(super) fn initial_only(
        &mut self,
        progress: &mut dyn FnMut(Progress),
    ) -> R<Option<(Verdict, Option<Trace>)>> {
        let Some(result) = self.initial_then(progress, |_, _, _, _| Ok(None))? else {
            return Ok(None);
        };
        self.stats
            .close_depth(if matches!(result.0, Verdict::Violated { .. }) {
                0
            } else {
                self.depth()
            });
        Ok(Some(result))
    }

    /// Whether the check deepens iteratively, on its own or in the claim it replays, so that TLC
    /// computes every initial state before checking the first
    pub(super) fn deepens(&self) -> bool {
        self.dfid.is_some() || self.evidence.deepened()
    }

    /// What an error telling one state from another comes from
    pub(super) fn identity(&self) -> StateCheck {
        match self.prog.plan.view.is_some() {
            true => StateCheck::View,
            false => StateCheck::Fingerprint,
        }
    }

    /// How TLC's checker takes the states Init gives
    pub(super) fn init_batch(&self) -> InitBatch {
        match self.deepens() {
            true => InitBatch::Whole,
            false => InitBatch::Streamed,
        }
    }

    pub(super) fn initial_then<T: From<(Verdict, Option<Trace>)>>(
        &mut self,
        progress: &mut dyn FnMut(Progress),
        expand: impl FnOnce(
            &mut Self,
            &mut dyn FnMut(Progress),
            BudgetedVec<u32>,
            Option<ParPool>,
        ) -> R<T>,
    ) -> R<T> {
        let mut found: Option<Failure> = None;
        let mut level: BudgetedVec<u32> = BudgetedVec::new();

        // Init's states, each checked as it is generated, as TLC's TLCGet and TLCSet see them;
        // TLC counts every state Init gives as generated, a repeat too, runs the CONSTRAINT
        // on each, a repeat too, and checks each distinct one it keeps once.
        // TLCGet("level") is 0 computing Init and 1 checking an initial state
        let (m, prog, init) = (self.m, self.prog, self.init);
        let mut next = vec![None; prog.hir.vars.len()];
        let mut replay_check = None;
        // Init's first choice may be walked on the workers, its states taken here in order;
        // the pool it starts searches Next too unless a worker gave a member up
        let mut init_pool: Option<ParPool> = None;
        let invariants_hold = Cell::new(false);
        let batch = self.deepens();
        let mut fan = (self.parallel() && self.prog.plan.view.is_none() && self.perms.is_empty())
            .then(|| InitFan {
                m,
                prog,
                handoff: Handoff::of(m, self.props, &self.perms, self.live.as_ref()).ok(),
                limits: self.limits.clone(),
                check_invs: self.checks == Checks::All && !par::inv_uses_level(prog),
                started: None,
                pool: &mut init_pool,
                hint: &invariants_hold,
                no_pool: false,
                gave_up: false,
            });
        // an error fingerprinting an initial state whose variable holds an unsorted set that
        // TLC also fails to print (uncaught RuntimeException, exit 255, no totals)
        let mut unprintable: Option<String> = None;
        // an error evaluating a temporal PROPERTY's tableau state predicate during Init
        // (`LiveCheck.addInitState`), which triggers TLC's second pass over Init
        let mut live_init_err = None;
        let converted = m.functions_converted();
        // DFID finishes Init before the first constraint or invariant can fail
        let initial = if batch {
            let mut all = dfid::Batch::default();
            m.enter_stage(crate::eval::Stage::Ordered);
            let mut collect = |vars: &[Option<Value>], act: &_| all.collect(m, vars, act);
            let mut sink = Sink::Batch(&mut collect);
            let built = m.output.regenerated.of_init(self.graph.is_some(), || {
                enumerate_init(m, init, &mut next, &mut sink, None)
            });
            m.enter_stage(crate::eval::Stage::Search);
            if let Err(f) = generation_result(built)? {
                return self
                    .failed_generation(f.fault, converted, &mut level)
                    .map(T::from);
            }
            let all = all.states();
            self.stats.generated(all.len() as u64);
            Some(all)
        } else {
            None
        };
        let reports = self.graph.is_some();
        let res = {
            let this = &mut *self;
            let (found, level, unprintable, live_init_err) =
                (&mut found, &mut level, &mut unprintable, &mut live_init_err);
            let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
                // what a worker found of this state's invariants, and of no later one
                let hold = invariants_hold.replace(false);
                if !batch {
                    this.stats.credit(1)?;
                }
                let conversions = this.m.functions_converted();
                let checked = match this.initial(t.to_list(), level, hold) {
                    Ok(c) => c,
                    Err(f) => match CheckRaised::of(&f) {
                        Some(raised) => {
                            Initial::Raised(this.identity(), CheckError::raised(f)?, raised)
                        }
                        None => return Err(f),
                    },
                };
                // TLC prints the error and places it with a second pass over Init, whose
                // totals it closes with, counting from 0 again. A compiled claim ends where
                // this pass does, and the same second pass places its error
                if let Some((site, fault, raised, stored)) = checked.failure() {
                    let context = InitialContext::of(this.init_batch(), raised, || {
                        let (text, vars, tla) =
                            show_state(prog, this.m.budget(), t.iter().map(Some))?;
                        for v in t.iter() {
                            v.convert_shown(this.m.budget())?;
                        }
                        Ok(ShownState { text, vars, tla })
                    })?;
                    let fault = fault.clone();
                    let converted = this.m.functions_converted() != conversions;
                    let claimed = match checked {
                        Initial::Checked(f) => f,
                        Initial::Raised(..) | Initial::Unprintable(_) | Initial::LiveError(_) => {
                            None
                        }
                    };
                    replay_check = Some((
                        context.clone(),
                        InitReplay::Check {
                            converted,
                            site,
                            stored,
                            fault,
                            context: Box::new(context),
                        },
                        claimed,
                    ));
                    return Ok(false);
                }
                *found = match checked {
                    Initial::Checked(f) => f,
                    Initial::Unprintable(message) => {
                        *unprintable = Some(message);
                        return Ok(false);
                    }
                    Initial::LiveError(error) => {
                        *live_init_err = Some(error);
                        return Ok(false);
                    }
                    Initial::Raised(..) => unreachable!("initial error scheduled for replay"),
                };
                // the limits hold within Init, which may give more states than they allow
                if found.is_none() {
                    this.within_limits()?;
                    if this.stats.generated == 1 || this.stats.generated.is_multiple_of(256) {
                        progress(this.counts(0, level.len() as u64, 1));
                    }
                }
                Ok(found.is_none())
            };
            if let Some(states) = initial {
                let mut out = Ok(());
                for (values, act) in states {
                    let Some(t) = Succ::complete(&values) else {
                        out = Err(crate::action::NextFault {
                            fault: Fault::eval("current state is not a legal state"),
                            action: Some(act.name.clone()),
                            split: Some(act.split()),
                            partial: Some(Box::new(crate::action::Partial {
                                vars: values,
                                label: act.label(),
                            })),
                            extra_generated: 0,
                            in_compose: false,
                        });
                        break;
                    };
                    if !emit(t, &act, &Known::NONE)? {
                        break;
                    }
                }
                out
            } else {
                let mut sink = Sink::new(&mut emit);
                let fork = fan
                    .as_mut()
                    .map(|f| crate::action::Fork::Fan(f as &mut dyn crate::action::Fanout));
                m.enter_stage(crate::eval::Stage::Ordered);
                let out = m.output.regenerated.of_init(reports, || {
                    enumerate_init(m, init, &mut next, &mut sink, fork)
                });
                m.enter_stage(crate::eval::Stage::Search);
                out
            }
        };
        let reuse = fan.is_some_and(|f| !f.gave_up);
        // TLC queues each initial state it keeps as it keeps it, before checking it
        self.stats.queue(if batch { 0 } else { level.len() as u64 });
        match generation_result(res)? {
            Ok(_) => {}
            Err(f) => match f.fault {
                // Init's own error stops TLC's first pass, before a second one could place it
                Fault::Eval(message)
                | Fault::Method(message)
                | Fault::Sourced(message)
                | Fault::Undefined(message)
                    if f.partial.is_some() =>
                {
                    let partial = f.partial.unwrap();
                    E::initial_incomplete(self, &partial.vars)?;
                    let last = (Rc::from(partial.vars), None, false);
                    let t = self.render_with(&[], Some(&last), Head::InitIncomplete)?;
                    if self.cont.as_ref().is_some_and(|c| !c.is_empty()) {
                        let mut snap = self.stats.clone();
                        snap.depth = self.depth();
                        let mut cont = self.cont.take().expect("checked Some");
                        cont.record(
                            crate::diag::ContinueKind::InitIncomplete { message },
                            1,
                            (0, self.stats.generated, 0),
                            Some(snap),
                            Some(t),
                            self.take_display(),
                        );
                        return Ok(T::from((Verdict::Continued(cont.finish()), None)));
                    }
                    return Ok(T::from((
                        Verdict::InitError {
                            message: CheckError::Incomplete(message),
                            at: InitStep::Incomplete,
                        },
                        Some(t),
                    )));
                }
                fault if fault.is_tlc_error() => {
                    return self
                        .failed_generation(fault, converted, &mut level)
                        .map(T::from);
                }
                u => return Err(u),
            },
        }
        if let Some((context, cause, claimed)) = replay_check {
            E::initial_check(self, claimed)?;
            let result = self.initial_error(cause, &mut level)?;
            return self.initial_result(result, &context).map(T::from);
        }
        if let Some(message) = unprintable {
            if self.cont.is_some() {
                return Err(Fault::unsupported(format!(
                    "fingerprinting an initial state that TLC cannot print under --continue: \
                     {message}"
                )));
            }
            return Ok(T::from((
                Verdict::InitError {
                    message: CheckError::Unprintable(message),
                    at: InitStep::Unprintable,
                },
                None,
            )));
        }
        if let Some(error) = live_init_err {
            E::initial_atom(self, &error)?;
            return self
                .initial_error(InitReplay::Live(error), &mut level)
                .map(T::from);
        }
        if let Some(f) = found {
            return self.failed(f).map(T::from);
        }
        self.end_of_level()?;
        self.stats.finish_init();
        if self.checks == Checks::All {
            self.m.output.prints.enter(PrintPhase::Search);
            *self.m.registers.after_init.borrow_mut() =
                Some(self.m.registers.values.borrow().clone());
        }
        if let Some(g) = &mut self.graph {
            let states = level.iter().map(|&id| &*self.nodes[id as usize].state);
            g.init(self.m, self.stats.generated, states)?;
            self.orbit_step(true)?;
        }
        self.within_limits()?;

        expand(self, progress, level, init_pool.filter(|_| reuse))
    }

    /// Checks initial state `t` as TLC does when Init generates it, keeping it in `level`
    /// unless the CONSTRAINT prunes it or it was seen
    /// `invariants_hold` when a parallel Init's worker found every invariant TRUE on `t`
    pub(super) fn initial(
        &mut self,
        t: List<Value>,
        level: &mut BudgetedVec<u32>,
        invariants_hold: bool,
    ) -> R<Initial> {
        if self.prog.uses_trace {
            let rec = self.m.state_record(&t)?;
            *self.m.search.trace_prefix.borrow_mut() = Some(vec![rec]);
        }
        let r = self.initial_inner(t, level, invariants_hold);
        if self.prog.uses_trace {
            *self.m.search.trace_prefix.borrow_mut() = None;
        }
        r
    }

    /// The error TLC raises printing initial state `t` after `fault` stopped its checks, which
    /// ends the run. None where its report of `fault` names no state
    pub(super) fn unprintable(&self, t: &List<Value>, fault: &Fault) -> R<Option<Fault>> {
        let named =
            |raised| StateAttachment::of(self.init_batch(), raised) == StateAttachment::Named;
        if !CheckRaised::of(fault).is_some_and(named) {
            return Ok(None);
        }
        for v in t.iter() {
            if let Some(raised) = value::unprintable(v, self.m.budget())? {
                return Ok(Some(raised));
            }
        }
        Ok(None)
    }

    fn initial_inner(
        &mut self,
        t: List<Value>,
        level: &mut BudgetedVec<u32>,
        invariants_hold: bool,
    ) -> R<Initial> {
        // an error evaluating the CONSTRAINT or VIEW of an initial state stops the run as
        // one computing Init does; an unsorted set in a state variable fails both
        // `fingerPrint()` and `errState.toString()`, throwing uncaught (exit 255)
        let m = self.m;
        let constrained =
            m.fast_tool(|| m.state_constraints_hold(St::Full(&t), 1, &Known::NONE, self.checks));
        let kept = match constrained {
            Ok(true) => match self.m.fast_tool(|| self.derived_key(State::Built(&t), 1)) {
                Ok(d) => Some(d),
                Err(f) => {
                    if let Some(err) = self.unprintable(&t, &f)? {
                        return Ok(Initial::Unprintable(err.to_string()));
                    }
                    if self.prog.plan.view.is_some() {
                        self.evidence
                            .failed_view(self.m.budget(), State::Built(&t), None, &f)?;
                    }
                    return Err(f);
                }
            },
            Ok(false) => None,
            Err(error) => {
                let (index, why, raised) = error.raised()?;
                self.evidence
                    .failed_constraint(self.m, State::Built(&t), index, raised)?;
                let check = self.prog.written_constraints.checks(index);
                return Ok(Initial::Raised(check, why, raised));
            }
        };
        if kept.is_none() {
            self.evidence.candidate(
                self.m.budget(),
                State::Built(&t),
                None,
                claim::Admission::Pruned,
            )?;
        }
        let (at, t) = match kept {
            Some(derived) => {
                let norm = derived.state.clone();
                self.room(Some(level))?;
                let admitted = self.admit(State::Built(&t), derived, None, || None, 1)?;
                self.evidence.candidate(
                    self.m.budget(),
                    State::Built(&t),
                    None,
                    admitted.disposition(),
                )?;
                let id = match admitted {
                    Admitted::New(id) => id,
                    Admitted::Seen(id) => {
                        if let Some(g) = &mut self.live
                            && g.view()
                        {
                            g.check_alias(self.m, id, norm.as_ref().unwrap_or(&t))?;
                        }
                        return Ok(Initial::Checked(None));
                    }
                };
                level.push_within_capacity(id);
                self.enqueued(id)?;
                if let Some(g) = &mut self.graph {
                    let state = &self.nodes[id as usize].state;
                    g.initial(self.m, state, self.stats.generated, level.len() as u64)?;
                }
                if let Some((atom, err)) = self.liveness_init(id)? {
                    let error = TlcError::of(err.fault()).ok_or_else(|| err.fault().clone())?;
                    return Ok(Initial::LiveError(InitAtomError {
                        state: id,
                        atom,
                        error,
                    }));
                }
                (At::Kept(id), norm.unwrap_or(t))
            }
            None => (
                At::Pruned {
                    parent: None,
                    state: t.clone(),
                    action: None,
                },
                t,
            ),
        };
        if self.checks == Checks::Temporal {
            return Ok(Initial::Checked(None));
        }
        // TLC checks a new initial state's invariants, then the PROPERTY's state predicates;
        // a worker evaluated the invariants of a parallel Init's state as this would
        if self.cont.is_some() {
            // Under --continue, TLC checks every invariant of an initial state past a false
            // one (`CheckMode::Continue.invariant_scan`) and keeps going
            let scan = CheckMode::Continue.invariant_scan(true);
            for (k, inv) in self.props.invariants.ordered() {
                let _level = self.m.at_level(1);
                let name = &inv.name;
                let holds =
                    m.fast_tool(|| m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&t))));
                match holds {
                    Ok(Value::Bool(true)) => {}
                    Ok(Value::Bool(false)) => {
                        let name = name.clone();
                        let passed = self.evidence.violation(k, &name)?;
                        let f = Failure::Invariant(k, at.clone(), Breach::False);
                        // the states of Init are counted one by one
                        self.row = Some(RowCounts {
                            generated: 0,
                            queue: level.len() as u64,
                        });
                        let decision = self.recover(RecoverFrom::Continued(&f, passed))?;
                        self.row = None;
                        let path = self.path(&at);
                        let mut trace = self.render(&path, Head::Violated(&name))?;
                        trace.recovery = Some(decision);
                        let display = self.take_display();
                        if let Some(cont) = &mut self.cont {
                            cont.record(
                                crate::diag::ContinueKind::Invariant(name),
                                1,
                                (0, self.stats.generated.saturating_sub(1), 0),
                                None,
                                Some(trace),
                                display,
                            );
                        }
                        if scan == InvariantScan::FirstFailure {
                            break;
                        }
                    }
                    Ok(_) => {
                        let breach = Breach::Error {
                            message: CheckError::predicate(self.prog, inv.expr, name),
                            raised: CheckRaised::NotBoolean,
                        };
                        return Ok(Initial::Checked(Some(Failure::Invariant(k, at, breach))));
                    }
                    Err(f) => {
                        if let Some(raised) = CheckRaised::of(&f) {
                            let breach = Breach::Error {
                                message: CheckError::raised(f)?,
                                raised,
                            };
                            return Ok(Initial::Checked(Some(Failure::Invariant(k, at, breach))));
                        }
                        return Err(f);
                    }
                }
            }
        } else if !invariants_hold
            && let Some((k, breach)) = m.fast_tool(|| self.invariants(St::Full(&t), 1))?
        {
            return Ok(Initial::Checked(Some(Failure::Invariant(k, at, breach))));
        }
        let property = m.fast_tool(|| self.init_properties(St::Full(&t)))?;
        Ok(Initial::Checked(property.map(|(k, breach)| match breach {
            Breach::False => Failure::Property(FailedPart::Initial(k), at),
            Breach::Error { message, raised } => Failure::InitPropertyError {
                k,
                at,
                message,
                raised,
            },
        })))
    }

    /// TLC repeats a failed generation before inspecting any state from a failed batch, over
    /// the functions converted past the first `converted`
    fn failed_generation(
        &mut self,
        fault: Fault,
        converted: u64,
        level: &mut BudgetedVec<u32>,
    ) -> R<(Verdict, Option<Trace>)> {
        E::initial_raised(self, &fault)?;
        let fault = fault.into_deferred().map_err(|r| r.into_fault())?;
        let result = self.initial_error(InitReplay::Evaluation { fault, converted }, level)?;
        self.initial_result(result, &InitialContext::Predicate)
    }

    /// Places the error `cause` with TLC's second pass over Init, then dumps the states Init
    /// kept in `level`. TLC writes each as it keeps it, but only an error it reports with its
    /// totals closes the dump: a violation or an uncaught exception leaves them unwritten
    fn initial_error(
        &mut self,
        cause: InitReplay,
        level: &mut BudgetedVec<u32>,
    ) -> R<(Verdict, Option<Trace>)> {
        let result = self.replay_init(cause, level)?;
        let closed = match &result.0 {
            Verdict::InitError { at, .. } => match at {
                InitStep::Predicate | InitStep::Unrepeated | InitStep::State(..) => true,
                InitStep::Incomplete | InitStep::Unprintable => false,
            },
            Verdict::InvariantError { at, .. } => match at {
                InvariantErrorAt::Initial(_) => true,
                InvariantErrorAt::Successor(_) => false,
            },
            Verdict::InitPropertyError { .. } | Verdict::InitTemporalError { .. } => true,
            Verdict::Passed
            | Verdict::NoNextAction
            | Verdict::Violated { .. }
            | Verdict::Deadlock
            | Verdict::PropertyViolated { .. }
            | Verdict::NextError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::Assumption { .. }
            | Verdict::LivenessViolated { .. }
            | Verdict::ActionPropertyError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::SpecError { .. }
            | Verdict::Continued(_) => false,
        };
        if closed && let Some(g) = &mut self.graph {
            let states = level.iter().map(|&id| &*self.nodes[id as usize].state);
            g.init_raised(self.m, states)?;
        }
        Ok(result)
    }

    /// The answer to an error the search stops at on Init, which TLC reports in `context`. Under
    /// `--continue` it joins the failures before it
    fn initial_result(
        &mut self,
        result: (Verdict, Option<Trace>),
        context: &InitialContext,
    ) -> R<(Verdict, Option<Trace>)> {
        use crate::diag::ContinueKind;
        let Some(mut cont) = self.cont.take() else {
            return Ok(result);
        };
        let (kind, depth, error) = match result.0 {
            Verdict::InvariantError {
                invariant,
                message,
                at: InvariantErrorAt::Initial(totals),
            } => (
                ContinueKind::InvariantError {
                    name: invariant,
                    message: message.clone(),
                    at: crate::diag::ContinueRaise::Initial(totals),
                },
                1,
                message,
            ),
            Verdict::InitError {
                message,
                at: InitStep::State(_, totals),
            } if !cont.is_empty() => (
                ContinueKind::InitError {
                    message: message.clone(),
                    totals,
                },
                1,
                message,
            ),
            Verdict::InitError {
                message,
                at: InitStep::Predicate,
            } if !cont.is_empty() => (
                ContinueKind::InitError {
                    message: message.clone(),
                    totals: InitTotals::SoFar,
                },
                0,
                message,
            ),
            Verdict::InitError {
                message,
                at: InitStep::Unrepeated,
            } if !cont.is_empty() => (
                ContinueKind::InitUnrepeated {
                    message: message.clone(),
                },
                0,
                message,
            ),
            Verdict::InitError { .. } => return Ok(result),
            Verdict::Passed
            | Verdict::NoNextAction
            | Verdict::Violated { .. }
            | Verdict::InvariantError {
                at: InvariantErrorAt::Successor(_),
                ..
            }
            | Verdict::Deadlock
            | Verdict::PropertyViolated { .. }
            | Verdict::NextError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::Assumption { .. }
            | Verdict::LivenessViolated { .. }
            | Verdict::InitPropertyError { .. }
            | Verdict::InitTemporalError { .. }
            | Verdict::ActionPropertyError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::SpecError { .. }
            | Verdict::Continued(_) => return Err(mismatch()),
        };
        let trace = match context {
            InitialContext::Predicate => None,
            InitialContext::AtState(state) => Some(
                result
                    .1
                    .unwrap_or_else(|| Trace::at_initial_state(&error, state)),
            ),
        };
        let mut snap = self.stats.clone();
        snap.depth = self.depth();
        cont.record(
            kind,
            depth,
            (0, self.stats.generated, 0),
            Some(snap),
            trace,
            self.take_display(),
        );
        Ok((Verdict::Continued(cont.finish()), None))
    }
}
