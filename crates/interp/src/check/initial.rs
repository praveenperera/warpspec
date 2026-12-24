//! Init's states, each checked as TLC generates it

use std::cell::Cell;
use std::collections::HashMap;
use std::rc::Rc;
use std::time::{Duration, Instant};

use warpspec_abi::check_order::{CheckMode, InvariantScan};
use warpspec_abi::finalization::CheckEnd;
use warpspec_abi::trace_recovery::{InvariantSite, TraceFailure};
use warpspec_abi::wire::claim;

use crate::ShownState;
use crate::action::{Sink, Succ, enumerate_init, generation_result};
use crate::early::Known;
use crate::error::{Fault, R, TlcError};
use crate::eval::{Ctx, Effects, Machine, St};
use crate::fingerprint::State;
use crate::list::List;
use crate::load::Program;
use crate::memory::BudgetedVec;
use crate::par::{self, ParPool};
use crate::render::show_state;
use crate::value::{self, Atom, Value};

use crate::check::dfid;
use crate::check::failure::{At, Failure};
use crate::check::judge::{Breach, Checks, InModel};
use crate::check::limits::{Limits, Progress};
use crate::check::recovery::init::InitReplay;
use crate::check::recovery::render::Head;
use crate::check::report::{InitCount, Trace};
use crate::check::search::Search;
use crate::check::store::Admitted;
use crate::check::verdict::{
    CheckError, InitDiagnostic, InitStep, InitTotals, InitialContext, InvariantErrorAt,
    PropertyKind, Raised, Verdict,
};
use crate::check::witness::claim::Terminal;
use crate::check::witness::{mismatch, require};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum InitialSite {
    Admission,
    Invariant(usize),
    Property(usize),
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
const FAN_CHUNK: u128 = 1024;

/// A parallel Init's coordinator ([`crate::action::Fanout`]): it starts the worker pool once
/// Init's first choice looks worth it and hands the workers windows of its members
struct InitFan<'a, 'm, 'p> {
    pub(super) m: &'m Machine<'p>,
    pub(super) prog: &'p Program,
    /// The SYMMETRY's permutations, for the pool this may leave to Next
    pub(super) perms: Vec<HashMap<Atom, Value>>,
    pub(super) limits: Limits,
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
            *self.pool = ParPool::new(
                self.m,
                self.prog,
                &self.perms,
                &self.limits,
                self.m.deadline(),
            );
            self.no_pool = self.pool.is_none();
        }
        self.pool.is_some()
    }

    fn chunk(&self) -> u128 {
        FAN_CHUNK
    }

    fn window(&mut self, range: std::ops::Range<u128>) -> R<crate::action::Window> {
        let pool = self
            .pool
            .as_ref()
            .expect("a window follows the pool's start");
        let window = pool.init_window(self.m, self.prog, range, self.check_invs)?;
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
    /// An error TLC raises checking it, in TLC's words, and its kind
    Raised(CheckError, Raised),
    /// An error fingerprinting a state whose variable holds an unsorted set enumeration that
    /// TLC also fails to print (`errState.toString()` throws uncaught, exit 255)
    Unprintable(String),
    /// An error evaluating a temporal PROPERTY's tableau state predicate on this initial state
    /// (`LiveCheck.addInitState`), which triggers TLC's second pass over Init
    LiveError(InitAtomError),
}

impl Initial {
    pub(super) fn failure(&self) -> Option<(InitialSite, &CheckError, Raised, bool)> {
        match self {
            Self::Raised(fault, raised) => Some((InitialSite::Admission, fault, *raised, false)),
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
            _ => None,
        }
    }
}

impl<'m, 'p> Search<'m, 'p> {
    pub(super) fn initial_failure(
        &mut self,
        progress: &mut dyn FnMut(Progress),
        past_init: Fault,
    ) -> R<(Verdict, Option<Trace>)> {
        let result = self.initial_then(progress, |_, _, _, _| Err(past_init))?;
        self.stats.depth = if matches!(result.0, Verdict::Violated { .. }) {
            0
        } else {
            self.depth()
        };
        Ok(result)
    }

    /// Whether the check deepens iteratively, on its own or in the claim it replays, so that TLC
    /// computes every initial state before checking the first
    pub(super) fn deepens(&self) -> bool {
        self.dfid.is_some()
            || self
                .replay
                .as_ref()
                .is_some_and(|w| matches!(w.claim.request().search, claim::Search::Dfid { .. }))
    }

    pub(super) fn initial_then(
        &mut self,
        progress: &mut dyn FnMut(Progress),
        expand: impl FnOnce(
            &mut Self,
            &mut dyn FnMut(Progress),
            BudgetedVec<u32>,
            Option<ParPool>,
        ) -> R<(Verdict, Option<Trace>)>,
    ) -> R<(Verdict, Option<Trace>)> {
        let mut found: Option<Failure> = None;
        let mut level: BudgetedVec<u32> = BudgetedVec::new();

        // Init's states, each checked as it is generated, as TLC's TLCGet and TLCSet see them;
        // TLC counts every state Init gives as generated, a repeat too, runs the CONSTRAINT
        // on each, a repeat too, and checks each distinct one it keeps once.
        // TLCGet("level") is 0 computing Init and 1 checking an initial state
        let (m, prog, init) = (self.m, self.prog, self.init);
        let mut next = vec![None; prog.hir.vars.len()];
        let before = m.prints.borrow().len();
        let mut tableau_prints = Vec::new();
        let mut replay_check = None;
        m.level.set(0);
        // Init's first choice may be walked on the workers, its states taken here in order;
        // the pool it starts searches Next too unless a worker gave a member up
        let mut init_pool: Option<ParPool> = None;
        let invariants_hold = Cell::new(false);
        let batch = self.deepens();
        let mut fan = (!batch
            && self.replay.is_none()
            && self.checks == Checks::All
            && self.prog.plan.view.is_none()
            && self.perms.is_empty()
            && self.graph.is_none()
            && self.cont.is_none()
            && par::can_parallelize(self.m, &self.limits, self.live.as_ref()))
        .then(|| InitFan {
            m,
            prog,
            perms: self.perms.clone(),
            limits: self.limits.clone(),
            check_invs: !par::inv_uses_level(prog),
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
        // DFID finishes Init before the first constraint or invariant can fail
        let initial = if batch {
            let mut all = dfid::Batch::default();
            m.enter_stage(crate::eval::Stage::Ordered);
            let built = enumerate_init(
                m,
                init,
                &mut next,
                &mut Sink::Batch(&mut |vars, act| all.collect(m, vars, act)),
                None,
            );
            m.enter_stage(crate::eval::Stage::Search);
            if let Err(f) = generation_result(built)? {
                if self.replay.is_some() {
                    return Err(mismatch());
                }
                return Ok((
                    Verdict::InitError {
                        message: CheckError::raised(f.fault)?,
                        at: InitStep::State(InitTotals::SoFar),
                    },
                    None,
                ));
            }
            let all = all.states();
            self.stats.generated = all.len() as u64;
            Some(all)
        } else {
            None
        };
        let res = {
            let this = &mut *self;
            let (found, level, unprintable, live_init_err) =
                (&mut found, &mut level, &mut unprintable, &mut live_init_err);
            let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
                // what a worker found of this state's invariants, and of no later one
                let hold = invariants_hold.replace(false);
                if !batch {
                    this.stats.generated += 1;
                }
                let checked = match this.initial(t.to_list(), level, hold, &mut tableau_prints) {
                    Ok(c) => c,
                    Err(f) => match Raised::of(&f) {
                        Some(raised) => Initial::Raised(CheckError::raised(f)?, raised),
                        None => return Err(f),
                    },
                };
                // TLC prints the error and places it with a second pass over Init, whose
                // totals it closes with, counting from 0 again. A compiled claim ends where
                // this pass does, and the same second pass places its error
                if let Some((site, fault, raised, stored)) = checked.failure() {
                    let context = if raised.at_state() {
                        let (text, vars, tla) = show_state(prog, t.iter().map(Some))?;
                        InitialContext::AtState(ShownState { text, vars, tla })
                    } else {
                        InitialContext::Predicate
                    };
                    let fault = fault.clone();
                    this.m.level.set(0);
                    let claimed = match checked {
                        Initial::Checked(f) => f,
                        _ => None,
                    };
                    replay_check = Some((
                        InitReplay::Check {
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
                        this.m.level.set(0);
                        return Ok(false);
                    }
                    Initial::LiveError(error) => {
                        *live_init_err = Some(error);
                        this.m.level.set(0);
                        return Ok(false);
                    }
                    Initial::Raised(..) => unreachable!("initial error scheduled for replay"),
                };
                this.m.level.set(0);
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
                let out = enumerate_init(m, init, &mut next, &mut sink, fork);
                m.enter_stage(crate::eval::Stage::Search);
                out
            }
        };
        let reuse = fan.is_some_and(|f| !f.gave_up);
        // TLC queues each initial state it keeps as it keeps it, before checking it
        self.stats.queue = if batch { 0 } else { level.len() as u64 };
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
                    if let Some(a) = self.replay.as_deref() {
                        let Terminal::Init(i) = a.terminal()? else {
                            return Err(mismatch());
                        };
                        require(
                            matches!(&i.failure,claim::InitFault::Incomplete(p) if a.partial_matches(&partial.vars,p)?),
                        )?;
                        // the wire counts the incomplete emission, the diagnostic excludes it
                        let mut counts = crate::finalize::search_counts(self.m, &self.stats);
                        if !batch {
                            counts.generated =
                                counts.generated.checked_add(1).ok_or_else(mismatch)?;
                            counts.initial = counts.generated;
                        }
                        a.evidence_at(self, counts)?;
                        a.verified.set(true);
                    }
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
                        return Ok((Verdict::Continued(cont.finish()), None));
                    }
                    return Ok((
                        Verdict::InitError {
                            message: CheckError::Incomplete(message),
                            at: InitStep::Incomplete,
                        },
                        Some(t),
                    ));
                }
                fault if fault.is_tlc_error() => {
                    if let Some(a) = self.replay.as_deref() {
                        let Terminal::Init(exit) = a.terminal()? else {
                            return Err(mismatch());
                        };
                        require(matches!(&exit.failure,claim::InitFault::Generation(site)
                            if site.site==0 && Raised::of(&fault).and_then(Raised::claimed)==Some(site.raised)))?;
                        a.evidence(self)?;
                        a.verified.set(true);
                        // the claim stands, so TLC's second pass may make its effects
                        self.m.effects.set(Effects::Run);
                    }
                    let fault = fault.into_deferred().map_err(|r| r.into_fault())?;
                    let result = self.replay_init(InitReplay::Evaluation(fault), &mut level)?;
                    return self.initial_result(result);
                }
                u => return Err(u),
            },
        }
        if let Some((cause, claimed)) = replay_check {
            if let Some(a) = self.replay.as_deref() {
                if a.view_failure.is_some() {
                    require(claimed.is_none())?;
                    a.evidence(self)?;
                    a.verified.set(true);
                } else {
                    a.failure(self, &claimed.ok_or_else(mismatch)?)?;
                }
                self.m.effects.set(Effects::Run);
            }
            let result = self.replay_init(cause, &mut level)?;
            return self.initial_result(result);
        }
        if let Some(message) = unprintable {
            if self.cont.is_some() {
                return Err(Fault::unsupported(format!(
                    "fingerprinting an initial state that TLC cannot print under --continue: \
                     {message}"
                )));
            }
            return Ok((
                Verdict::InitError {
                    message: CheckError::Unprintable(message),
                    at: InitStep::Unprintable,
                },
                None,
            ));
        }
        if let Some(error) = live_init_err {
            if let Some(a) = self.replay.as_deref() {
                a.initial_atom(self, &error)?;
                self.m.effects.set(Effects::Run);
            }
            return self.replay_init(
                InitReplay::Live {
                    error,
                    first: before,
                    tableau_prints,
                },
                &mut level,
            );
        }
        if let Some(f) = found {
            return self.failed(f);
        }
        self.end_of_level()?;
        self.stats.init = Some(InitCount {
            generated: self.stats.generated,
            distinct: self.stats.distinct,
        });
        if self.checks == Checks::All {
            self.m.init_end.set(Some(self.m.prints.borrow().len()));
            *self.m.init_regs.borrow_mut() = Some(self.m.regs.borrow().clone());
        }
        if let Some(g) = &mut self.graph {
            let states = level.iter().map(|&id| &*self.nodes[id as usize].state);
            g.init(self.m, self.stats.generated, states)?;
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
        tableau_prints: &mut Vec<std::ops::Range<usize>>,
    ) -> R<Initial> {
        if self.prog.uses_trace {
            let rec = self.m.state_record(&t)?;
            *self.m.trace_prefix.borrow_mut() = Some(vec![rec]);
        }
        let r = self.initial_inner(t, level, invariants_hold, tableau_prints);
        if self.prog.uses_trace {
            *self.m.trace_prefix.borrow_mut() = None;
        }
        r
    }

    fn initial_inner(
        &mut self,
        t: List<Value>,
        level: &mut BudgetedVec<u32>,
        invariants_hold: bool,
        tableau_prints: &mut Vec<std::ops::Range<usize>>,
    ) -> R<Initial> {
        // an error evaluating the CONSTRAINT or VIEW of an initial state stops the run as
        // one computing Init does; an unsorted set in a state variable fails both
        // `fingerPrint()` and `errState.toString()`, throwing uncaught (exit 255)
        let kept = match self.in_model(None, St::Full(&t), 1, &Known::NONE)? {
            InModel::Kept => {
                for v in t.iter() {
                    if let Some(err) = value::unprintable_initial(v, self.m.budget()) {
                        return Ok(Initial::Unprintable(err.to_string()));
                    }
                }
                match self.derived_key(State::Built(&t), 1) {
                    Ok(d) => Some(d),
                    Err(f)
                        if self.prog.plan.view.is_none()
                            && self.prog.plan.symmetry.is_none()
                            && self.prog.fingerprint_source.is_some()
                            && t.len() == 1
                            && matches!(&t[0], Value::Lazy(l) if matches!(**l, value::Lazy::Product(_) | value::Lazy::FunSet(..) | value::Lazy::RecSet(_) | value::Lazy::Subset(_)))
                            && matches!(f, Fault::Eval(_)) =>
                    {
                        let Value::Lazy(l) = &t[0] else {
                            unreachable!()
                        };
                        let shown = match &**l {
                            value::Lazy::Product(sets) => format!(
                                "({})",
                                sets.iter()
                                    .map(ToString::to_string)
                                    .collect::<Vec<_>>()
                                    .join(r" \X ")
                            ),
                            value::Lazy::FunSet(d, c) => format!("[{d} -> {c}]"),
                            value::Lazy::RecSet(fields) => format!(
                                "[{}]",
                                fields
                                    .iter()
                                    .map(|(k, v)| format!("{}: {v}", k.as_str()))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            ),
                            value::Lazy::Subset(base) => format!("SUBSET {base}"),
                            _ => unreachable!(),
                        };
                        let state = format!("{} = {shown}", self.prog.hir.vars[0]);
                        self.m
                            .init_diagnostic
                            .replace(Some(InitDiagnostic::Fingerprint {
                                state,
                                source: self.prog.fingerprint_source.clone().unwrap(),
                            }));
                        return Err(f);
                    }
                    Err(f)
                        if Raised::of(&f).is_some()
                            && t.iter().any(value::holds_unlisted_union) =>
                    {
                        return Ok(Initial::Unprintable(f.to_string()));
                    }
                    Err(f) => {
                        if self.prog.plan.view.is_some()
                            && let Some(a) = self.replay.as_deref_mut()
                        {
                            a.failed_view(State::Built(&t), None, &f)?;
                        }
                        return Err(f);
                    }
                }
            }
            InModel::Pruned => None,
            InModel::NotBoolean(_, why) => {
                return Ok(Initial::Raised(why, Raised::NotBoolean));
            }
        };
        if kept.is_none()
            && let Some(a) = self.replay.as_deref_mut()
        {
            a.candidate(State::Built(&t), None, claim::Admission::Pruned)?;
        }
        let (at, t) = match kept {
            Some(derived) => {
                let norm = derived.state.clone();
                self.room(Some(level))?;
                let admitted = self.admit(State::Built(&t), derived, None, || None, 1)?;
                if let Some(a) = self.replay.as_deref_mut() {
                    a.candidate(State::Built(&t), None, admitted.disposition())?;
                }
                let id = match admitted {
                    Admitted::New(id) => id,
                    Admitted::Seen(id) => {
                        if let Some(g) = &mut self.live
                            && g.view
                        {
                            g.check_alias(self.m, id, norm.as_ref().unwrap_or(&t))?;
                        }
                        return Ok(Initial::Checked(None));
                    }
                };
                level.push_within_capacity(id);
                if let Some(g) = &mut self.live {
                    self.m.level.set(1);
                    let start = self.m.prints.borrow().len();
                    let result = g.init_state(self.m, id, &self.nodes[id as usize].state)?;
                    let end = self.m.prints.borrow().len();
                    if end > start {
                        tableau_prints.push(start..end);
                    }
                    if let Some((atom, err)) = result {
                        let error = TlcError::of(err.fault()).ok_or_else(|| err.fault().clone())?;
                        return Ok(Initial::LiveError(InitAtomError {
                            state: id,
                            atom,
                            error,
                        }));
                    }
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
            for (k, inv) in self.props.invariants.iter().enumerate() {
                self.m.level.set(1);
                let name = &inv.name;
                match self
                    .m
                    .eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&t)))
                {
                    Ok(Value::Bool(true)) => {}
                    Ok(Value::Bool(false)) => {
                        let name = name.clone();
                        if let Some(w) = self.replay.as_deref_mut() {
                            w.violation(k, &name)?;
                        }
                        let step = (t.clone(), None, matches!(at, At::Pruned { .. }), None);
                        let decision = self.recovered(
                            std::slice::from_ref(&step),
                            TraceFailure::Invariant(InvariantSite::InitialState),
                            CheckEnd::Answered,
                        )?;
                        let mut trace = self.render(&[step], Head::Violated(&name))?;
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
                            raised: Raised::NotBoolean,
                        };
                        return Ok(Initial::Checked(Some(Failure::Invariant(k, at, breach))));
                    }
                    Err(f) => {
                        if let Some(raised) = Raised::of(&f) {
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
        } else if invariants_hold {
            self.m.level.set(1);
        } else if let Some((k, breach)) = self.invariants(St::Full(&t), 1)? {
            return Ok(Initial::Checked(Some(Failure::Invariant(k, at, breach))));
        }
        Ok(Initial::Checked(self.init_properties(St::Full(&t))?.map(
            |(k, breach)| match breach {
                Breach::False => Failure::Property(PropertyKind::Initial, k, at),
                Breach::Error { message, raised } => Failure::InitPropertyError {
                    k,
                    at,
                    message,
                    raised,
                },
            },
        )))
    }

    fn initial_result(&mut self, result: (Verdict, Option<Trace>)) -> R<(Verdict, Option<Trace>)> {
        use crate::diag::ContinueKind;
        let Some(mut cont) = self.cont.take() else {
            return Ok(result);
        };
        let (kind, depth) = match result.0 {
            Verdict::InvariantError {
                invariant,
                message,
                at: InvariantErrorAt::Initial(totals),
            } => (
                ContinueKind::InvariantError {
                    name: invariant,
                    message,
                    at: crate::diag::ContinueRaise::Initial(totals),
                },
                1,
            ),
            Verdict::InitError {
                message,
                at: InitStep::State(totals),
            } if !cont.is_empty() => (ContinueKind::InitError { message, totals }, 1),
            Verdict::InitError {
                message,
                at: InitStep::Predicate,
            } if !cont.is_empty() => (
                ContinueKind::InitError {
                    message,
                    totals: InitTotals::SoFar,
                },
                0,
            ),
            Verdict::InitError { .. } => return Ok(result),
            _ => return Err(mismatch()),
        };
        let mut snap = self.stats.clone();
        snap.depth = self.depth();
        cont.record(
            kind,
            depth,
            (0, self.stats.generated, 0),
            Some(snap),
            result.1,
            self.take_display(),
        );
        Ok((Verdict::Continued(cont.finish()), None))
    }
}
