//! Expansion of the search's levels, one parent at a time in one worker's order

use std::rc::Rc;

use warpspec_abi::RaisedKind;
use warpspec_abi::check_order::{CheckMode, InvariantScan};
use warpspec_abi::finalization::CheckEnd;
use warpspec_abi::trace_recovery::{InvariantSite, TraceFailure};
use warpspec_abi::wire::claim;

use crate::action::{Sink, Succ, enumerate_named, generation_result};
use crate::early::Known;
use crate::error::{Fault, R, TlcError};
use crate::eval::{Ctx, St};
use crate::fingerprint::State;
use crate::list::List;
use crate::live::{AtomFault, Expansion};
use crate::memory::BudgetedVec;
use crate::par::{self, ParPool};
use crate::value::Value;

use crate::check::failure::{At, Broken, Failure};
use crate::check::judge::{Breach, Checks, InModel};
use crate::check::limits::Progress;
use crate::check::parallel::{ParStep, Window};
use crate::check::recovery::expanded;
use crate::check::recovery::render::Head;
use crate::check::recovery::step::Diagnostic;
use crate::check::report::Trace;
use crate::check::search::Search;
use crate::check::store::Admitted;
use crate::check::verdict::{CheckError, NextCause, PropertyKind, Raised, Replay, Verdict};
use crate::check::witness::claim::WireReplay;
use crate::check::witness::{mismatch, require};

impl<'m, 'p> Search<'m, 'p> {
    pub(super) fn levels(
        &mut self,
        progress: &mut dyn FnMut(Progress),
    ) -> R<(Verdict, Option<Trace>)> {
        self.initial_then(progress, Self::expand_levels)
    }

    fn expand_levels(
        &mut self,
        progress: &mut dyn FnMut(Progress),
        mut level: BudgetedVec<u32>,
        init_pool: Option<ParPool>,
    ) -> R<(Verdict, Option<Trace>)> {
        let m = self.m;
        // ModelChecker tests the actual split after Init, before a deadlock check
        if !level.is_empty() && m.actions.get().is_some_and(Vec::is_empty) {
            return Ok((Verdict::NoNextAction, None));
        }
        let mut buf = vec![None; self.prog.hir.vars.len()];
        let mut depth = 0;
        let mut par_eligible = self.replay.is_none()
            && self.checks == Checks::All
            && self.graph.is_none()
            && self.cont.is_none()
            && par::can_parallelize(self.m, &self.limits, self.live.as_ref());
        let check_invs_on_kept = self.prog.plan.view.is_none()
            && self.perms.is_empty()
            && !par::inv_uses_level(self.prog);
        // a pool whose workers interned nothing past the coordinator's atoms searches Next
        let mut pool: Option<ParPool> =
            init_pool.filter(|p| par_eligible && p.base_ranked == self.prog.interner.ranked());

        while !level.is_empty() && m.queue.get() == crate::eval::Queue::Running {
            depth += 1;
            self.stats.widest_level = self.stats.widest_level.max(level.len() as u64);
            let mut next_level: BudgetedVec<u32> = BudgetedVec::new();

            let use_par = par_eligible && level.len() >= par::PAR_THRESHOLD;
            if use_par && pool.is_none() {
                pool = ParPool::new(
                    self.m,
                    self.prog,
                    &self.perms,
                    &self.limits,
                    self.m.deadline(),
                );
                if pool.is_none() {
                    par_eligible = false;
                }
            }

            let mut win_start = 0;
            if use_par && let Some(ref p) = pool {
                while win_start < level.len() {
                    let queue = (level.len() - win_start + next_level.len()) as u64;
                    progress(self.counts(depth, queue, self.prog.workers));
                    let win_end = (win_start + par::WINDOW).min(level.len());
                    let window = Window {
                        pool: p,
                        level: &level,
                        start: win_start,
                        end: win_end,
                        depth,
                        check_invs_on_kept,
                    };
                    match self.expand_window_par(window, &mut next_level, &mut buf)? {
                        ParStep::Continue => {}
                        ParStep::Done(verdict) => return Ok(*verdict),
                        ParStep::FallbackSeq => {
                            // a worker interned a string, so retry from this window in TLC order
                            par_eligible = false;
                            break;
                        }
                    }
                    win_start = win_end;
                }
            }
            for (at, &i) in level.iter().enumerate().skip(win_start) {
                if at.is_multiple_of(256) {
                    let queue = (level.len() - at + next_level.len()) as u64;
                    progress(self.counts(depth, queue, 1));
                }
                if let Some(done) =
                    self.expand_parent_seq(at, level.len(), i, depth, &mut buf, &mut next_level)?
                {
                    return Ok(done);
                }
                if m.queue.get() == crate::eval::Queue::Finished {
                    break;
                }
            }
            self.end_of_level()?;
            if let Some(g) = &mut self.graph {
                g.level()?;
            }
            level = next_level;
        }
        if m.queue.get() == crate::eval::Queue::Running {
            self.stats.queue = 0;
        }
        if let Some(cont) = self.cont.take()
            && !cont.is_empty()
        {
            return Ok((Verdict::Continued(cont.finish()), None));
        }
        Ok((Verdict::Passed, None))
    }

    /// Expands one parent state sequentially in exact 1-worker TLC order.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn expand_parent_seq(
        &mut self,
        at: usize,
        level_len: usize,
        i: u32,
        depth: u64,
        buf: &mut Vec<Option<Value>>,
        next_level: &mut BudgetedVec<u32>,
    ) -> R<Option<(Verdict, Option<Trace>)>> {
        let mut found: Option<Failure> = None;
        if let Some(w) = self.replay.as_deref_mut() {
            w.begin_row(i)?;
        }
        let parent_start = self.nodes.len();
        let s = self.nodes[i as usize].state.clone();
        if let Some(g) = &mut self.graph {
            g.expand();
        }
        if self.prog.uses_trace {
            let prefix = self.trace_records(i)?;
            *self.m.trace_prefix.borrow_mut() = Some(prefix);
        }
        let mut count = 0u64;
        let (m, prog) = (self.m, self.prog);
        // TLCGet("level") expanding a state is its level, the depth it was found at
        m.level.set(depth);
        if prog.uses_random_search {
            m.seed_state_rng(&s);
        }
        let res = {
            let this = &mut *self;
            let (found, next_level) = (&mut found, &mut *next_level);
            let mut emit = |t: Succ<'_>, act: &crate::action::Act, known: &Known| -> R<bool> {
                count += 1;
                let saved_rng = prog.uses_random_search.then(|| {
                    let r = m.rng_state();
                    // Give successor checks their own derived RNG state so random draws in
                    // invariants, constraints, or views never perturb Next's replayable stream
                    m.set_rng_state(
                        r.wrapping_mul(0x9e37_79b9_7f4a_7c15)
                            ^ count.wrapping_mul(0xbf58_476d_1ce4_e5b9),
                    );
                    r
                });
                let succ_res = this.successor(
                    i,
                    at as u64,
                    count - 1,
                    &s,
                    t,
                    act,
                    known,
                    depth + 1,
                    next_level,
                );
                if let Some(r) = saved_rng {
                    m.set_rng_state(r);
                }
                *found = succ_res?;
                m.level.set(depth);
                // and within one state's successors, however many it has
                if found.is_none() {
                    this.within_limits()?;
                }
                Ok(found.is_none())
            };
            let mut sink = Sink::new(&mut emit);
            m.enter_stage(crate::eval::Stage::Ordered);
            let result = enumerate_named(m, &s, buf, &mut sink);
            m.enter_stage(crate::eval::Stage::Search);
            result
        };
        let res = generation_result(res)?;
        match &res {
            Ok(extra) => count += *extra,
            Err(f) => {
                count += f.extra_generated;
                // TLC's Worker.addElement increments statesGenerated before checking whether
                // every variable is assigned, so an incomplete successor counts once in
                // generated without entering the distinct set or the queue
                if f.partial.is_some() {
                    count += 1;
                }
            }
        }
        self.record_outdegree(parent_start);
        self.stats.generated += count;
        // TLC's queue holds the rest of this level and the successors kept so far,
        // never a successor that failed, which it queues only once it passes
        // (the scan for that successor runs only on a failure, which ends the search)
        let failed = found
            .as_ref()
            .and_then(Failure::kept)
            .is_some_and(|id| next_level.contains(&id));
        let queued = next_level.len() - usize::from(failed);
        self.stats.queue = (level_len - at - 1 + queued) as u64;
        if let Some(recorded) = self
            .replay
            .as_deref()
            .filter(|w| w.continued.is_none())
            .map(WireReplay::stats)
        {
            require(
                recorded.generated >= self.stats.generated
                    && recorded.distinct >= self.stats.distinct
                    && recorded.depth >= self.depth()
                    && recorded.depth <= depth + 1,
            )?;
            self.stats = recorded;
            self.install_counts();
        }
        buf.iter_mut().for_each(|x| *x = None);
        if let Err(f) = res {
            if let Some(a) = self.replay.as_deref_mut()
                && a.view_failure.is_none()
            {
                a.generation(f.split)?;
            }
            let (message, cause) =
                CheckError::generation(f.fault, f.partial.is_some(), f.in_compose)?;
            let successor = f.partial.map(|p| (Rc::from(p.vars), p.label));
            let then_deadlocked = self.raised_first(count, cause);
            let broken = Failure::Next(Broken {
                from: i,
                action: f.action.clone(),
                message,
                cause,
                successor,
                then_deadlocked,
            });
            // TLC's -continue stops at that deadlock, after the error
            let deadlock_after = self.cont.is_some() && then_deadlocked;
            let decision = self.recover_failure(&broken, count == 0)?;
            let replay = self.liveness_replay(&broken, i)?;
            let replay = self.replay(
                i,
                &s,
                depth,
                buf,
                Diagnostic {
                    failure: &broken,
                    decision: &decision.decided,
                    stack: replay,
                },
            )?;
            if self.cont.is_some() {
                let (Verdict::NextError { message, .. }, trace) =
                    self.failed_after(broken, replay, decision)?
                else {
                    return Err(mismatch());
                };
                let mut snap = self.stats.clone();
                snap.depth = self.depth();
                let deadlocked = match deadlock_after {
                    true => Some(self.render(&self.path(&At::Kept(i)), Head::Deadlock)?),
                    false => None,
                };
                let level = self.nodes[i as usize].level;
                let mut cont = self.cont.take().expect("checked Some");
                // the deadlock TLC stops at takes its totals, recorded after the error
                let mut display = self.take_display();
                let deadlock_display = if deadlock_after {
                    display.as_mut().and_then(|d| {
                        d.repeated.take().map(|first| crate::ContinueDisplay {
                            before: d.before,
                            first,
                            repeated: None,
                        })
                    })
                } else {
                    None
                };
                cont.record(
                    crate::diag::ContinueKind::NextError {
                        message,
                        action: f.action.map(|a| a.to_string()),
                        cause,
                    },
                    level,
                    (depth, at as u64, count),
                    deadlocked.is_none().then(|| snap.clone()),
                    trace,
                    display,
                );
                if let Some(t) = deadlocked {
                    cont.record(
                        crate::diag::ContinueKind::Deadlock,
                        level,
                        (depth, at as u64, 0),
                        Some(snap),
                        Some(t),
                        deadlock_display,
                    );
                }
                return Ok(Some((Verdict::Continued(cont.finish()), None)));
            }
            return self.failed_after(broken, replay, decision).map(Some);
        }
        if let Some(f) = found {
            let decision = self.recover_failure(&f, count == 0)?;
            let stack = self.liveness_replay(&f, i)?;
            let replay = self.replay(
                i,
                &s,
                depth,
                buf,
                Diagnostic {
                    failure: &f,
                    decision: &decision.decided,
                    stack,
                },
            )?;
            // `-continue` exits for an invariant's error on a kept successor with the class it
            // records again, so that error is a continued failure even as the first; one on a
            // pruned successor stops as it does without `-continue`
            if self.cont.is_some()
                && let Failure::Invariant(k, site, Breach::Error { raised, message }) = &f
            {
                use crate::diag::ContinueRaise;
                let own = raised.kind().unwrap_or(RaisedKind::Core);
                let site = match site {
                    At::Kept(_) => ContinueRaise::Kept {
                        own,
                        replay: replay.0,
                    },
                    At::Pruned { .. } => ContinueRaise::Pruned(own),
                    At::Seen { .. } => return Err(mismatch()),
                };
                let name = self.props.invariants[*k].name.clone();
                let message = message.clone();
                if let Some(diagnostic) = replay.1.as_ref() {
                    self.m.messages.borrow_mut().evaluation = Some(Box::new(diagnostic.clone()));
                }
                let (_, trace) = self.failed_after(f, replay, decision)?;
                let mut snap = self.stats.clone();
                snap.depth = self.depth();
                let mut cont = self.cont.take().expect("checked Some");
                cont.record(
                    crate::diag::ContinueKind::InvariantError {
                        name,
                        at: site,
                        message,
                    },
                    depth + 1,
                    (depth, at as u64, count),
                    Some(snap),
                    trace,
                    self.take_display(),
                );
                return Ok(Some((Verdict::Continued(cont.finish()), None)));
            }
            if self.cont.is_some()
                && let Failure::Next(broken) = &f
            {
                let action = broken.action.as_ref().map(|a| a.to_string());
                let cause = broken.cause;
                let message = broken.message.clone();
                let (_, trace) = self.failed_after(f, replay, decision)?;
                let mut snap = self.stats.clone();
                snap.depth = self.depth();
                let mut cont = self.cont.take().expect("checked Some");
                cont.record(
                    crate::diag::ContinueKind::NextError {
                        action,
                        cause,
                        message,
                    },
                    depth + 1,
                    (depth, at as u64, count),
                    Some(snap),
                    trace,
                    self.take_display(),
                );
                return Ok(Some((Verdict::Continued(cont.finish()), None)));
            }
            return self.failed_after(f, replay, decision).map(Some);
        }
        if count == 0 && self.prog.check_deadlock && self.checks == Checks::All {
            // TLC's -continue stops at the first deadlock, so no later queued state runs Next
            // or prints
            if self.cont.is_some() {
                let path = self.path(&At::Kept(i));
                // TLC prints the trace as it meets the deadlock, and where it fails
                // recovering it, stops with that error instead
                let decision = self.recover_failure(&Failure::Deadlock(i), true)?;
                let mut trace = self.render(&path, Head::Deadlock)?;
                trace.recovery = Some(decision);
                let d = self.nodes[i as usize].level;
                let mut snap = self.stats.clone();
                snap.depth = self.depth();
                let mut cont = self.cont.take().expect("checked Some");
                cont.record(
                    crate::diag::ContinueKind::Deadlock,
                    d,
                    (depth, at as u64, 0),
                    Some(snap),
                    Some(trace),
                    self.take_display(),
                );
                return Ok(Some((Verdict::Continued(cont.finish()), None)));
            } else {
                if let Some(g) = &mut self.graph {
                    g.stop();
                }
                let f = Failure::Deadlock(i);
                let decision = self.recover_failure(&f, false)?;
                let replay = self.liveness_replay(&f, i)?;
                return self.failed_after(f, (replay, None), decision).map(Some);
            }
        }
        if let Some(g) = &mut self.graph {
            g.expanded(self.m, &s)?;
        }
        let expansion = match self.claimed_step(i)? {
            Some(raised) => raised,
            None => self.liveness_step(i)?,
        };
        match expansion {
            Expansion::Complete => {}
            Expansion::AtomFault { atom, fault } => {
                if self.cont.is_some() {
                    return Err(Fault::unsupported(
                        "a liveness error during continued search",
                    ));
                }
                let error = TlcError::of(fault.fault()).ok_or_else(|| fault.fault().clone())?;
                if let Some(g) = &mut self.graph {
                    g.stop();
                }
                let f = Failure::Liveness {
                    from: i,
                    atom,
                    error,
                    stacked: matches!(fault, AtomFault::Raised(_)),
                };
                let decision = self.recover_failure(&f, false)?;
                // TLC expands the state again after the trace only to rebuild a call stack, so
                // what that diagnostic expansion prints is not part of the answer, and the check
                // does not repeat it where it can fail where the search did not
                self.exec
                    .diagnostic_expansion()
                    .map_err(|r| Fault::unsupported(r.to_string()))?;
                return self
                    .failed_after(f, (Replay::Quiet, None), decision)
                    .map(Some);
            }
            Expansion::SafetyHit { property, trace } => {
                return self.safety_temporal(property, &trace, None).map(Some);
            }
        }
        self.within_limits()?;
        Ok(None)
    }

    pub(super) fn record_outdegree(&self, start: usize) {
        if self.checks == Checks::All && self.replay.as_ref().is_none_or(|w| w.continued.is_some())
        {
            self.m
                .messages
                .borrow_mut()
                .outdegree
                .get_or_insert_with(Default::default)
                .record(self.nodes.len() - start);
        }
    }

    /// Checks successor `t` of kept state `i` as TLC does when it generates it: a state the
    /// CONSTRAINT or ACTION_CONSTRAINT prunes, at TLC level `depth`, has its invariants
    /// checked each time, and a kept one the first time; `known` is what the enumeration
    /// asked of its CONSTRAINT. The successor is read where the enumeration holds it, and
    /// built only to keep it or show it in a trace
    #[allow(clippy::too_many_arguments)]
    pub(super) fn successor(
        &mut self,
        i: u32,
        parent_at: u64,
        succ_seq: u64,
        s: &List<Value>,
        t: Succ<'_>,
        act: &crate::action::Act,
        known: &Known,
        depth: u64,
        next_level: &mut BudgetedVec<u32>,
    ) -> R<Option<Failure>> {
        if self.prog.uses_trace {
            let vals: Vec<Value> = t.iter().cloned().collect();
            let rec = self.m.state_record(&vals)?;
            if let Some(p) = self.m.trace_prefix.borrow_mut().as_mut() {
                p.push(rec);
            }
        }
        let res = self.successor_inner(i, parent_at, succ_seq, s, t, act, known, depth, next_level);
        if self.prog.uses_trace
            && let Some(p) = self.m.trace_prefix.borrow_mut().as_mut()
        {
            p.pop();
        }
        res
    }

    /// Matches the successor a constraint just raised on, one of action `split`, with the
    /// claimed one
    fn failed_constraint(&mut self, split: u64) -> R<()> {
        match self.replay.as_deref_mut() {
            Some(w) => w.generation(Some(split)),
            None => Ok(()),
        }
    }

    /// Builds the behavior prefix of state records from an initial state to kept state `id`.
    pub(super) fn trace_records(&self, id: u32) -> R<Vec<Value>> {
        let mut chain = Vec::new();
        let mut cur = Some(id);
        while let Some(n) = cur {
            chain.push(n);
            cur = self.nodes[n as usize].parent;
        }
        chain.reverse();
        chain
            .into_iter()
            .map(|n| self.m.state_record(&self.nodes[n as usize].state))
            .collect()
    }

    #[allow(clippy::too_many_arguments)]
    fn successor_inner(
        &mut self,
        i: u32,
        parent_at: u64,
        succ_seq: u64,
        s: &List<Value>,
        t: Succ<'_>,
        act: &crate::action::Act,
        known: &Known,
        depth: u64,
        next_level: &mut BudgetedVec<u32>,
    ) -> R<Option<Failure>> {
        // TLC traces the successor a constraint failed to evaluate on, and exits by the Java
        // class of the exception as it does in Next: 255 for a standard module's
        // `EvalException` (`\div` by 0, `Head(<<>>)`), 75 for another error (an index outside
        // a tuple)
        let broken = |message: CheckError, cause| {
            Ok(Some(Failure::Next(Broken {
                from: i,
                action: Some(act.name.clone()),
                message,
                cause,
                successor: Some((t.iter().cloned().map(Some).collect(), act.label())),
                // a constraint's error comes after TLC generated the successor
                then_deadlocked: false,
            })))
        };
        let kept = match self.m.judge(Some(s), t.st(), depth, known, self.checks) {
            Ok(InModel::Kept) => true,
            Ok(InModel::Pruned) => false,
            Ok(InModel::NotBoolean(by, why)) => {
                self.failed_constraint(act.split())?;
                return broken(why, NextCause::ConstraintNotBoolean(by));
            }
            Err((by, fault)) => {
                let (message, cause) = CheckError::constraint(fault, by)?;
                self.failed_constraint(act.split())?;
                return broken(message, cause);
            }
        };
        /// Where the successor went, its state built only when a failure shows it
        enum Went {
            Pruned,
            Seen(u32),
            VerifiedRepeat(u64),
            Kept(u32),
        }
        let mut norm_t: Option<List<Value>> = None;
        let went = if kept {
            self.room(Some(next_level))?;
            let derived = match self.derived_key(State::Held(t), depth) {
                Ok(d) => d,
                Err(f) => {
                    if self.prog.plan.view.is_some()
                        && let Some(a) = self.replay.as_deref_mut()
                    {
                        a.failed_view(State::Held(t), Some(act.split()), &f)?;
                    }
                    return Err(f);
                }
            };
            norm_t = derived.state.clone();
            // a repeat can name a discovery outside the witness. Check its original
            // representative with the same key policy as the running search
            if let Some(w) = self.replay.as_deref()
                && w.continued.is_none()
                && let Some((discovery, prior)) = w.prior()?
            {
                let prior_key = self.derived_key(State::Built(&prior), depth)?;
                require(derived.same_state(State::Held(t), &prior_key, &prior))?;
                Went::VerifiedRepeat(discovery)
            } else {
                let admitted = self.admit(
                    State::Held(t),
                    derived,
                    Some(i),
                    || Some(act.label()),
                    depth,
                )?;
                match admitted {
                    Admitted::New(id) => {
                        next_level.push_within_capacity(id);
                        if let Some(g) = &mut self.graph {
                            let new = crate::diag::Went::New(&self.nodes[id as usize].state);
                            g.step(self.m, s, act, new)?;
                        }
                        Went::Kept(id)
                    }
                    Admitted::Seen(j) => {
                        if let Some(g) = &mut self.graph {
                            let seen = crate::diag::Went::Seen(&self.nodes[j as usize].state);
                            g.step(self.m, s, act, seen)?;
                        }
                        Went::Seen(j)
                    }
                }
            }
        } else {
            if let Some(g) = &mut self.graph {
                g.step(self.m, s, act, crate::diag::Went::Pruned)?;
            }
            Went::Pruned
        };
        if let Some(walk) = &mut self.dfid {
            match went {
                Went::Seen(id) => walk.successor(id as usize, ()),
                Went::Kept(id) => {
                    require(walk.discover() == id as usize)?;
                    walk.successor(id as usize, ());
                }
                Went::Pruned => {}
                Went::VerifiedRepeat(_) => return Err(mismatch()),
            }
        }
        if let Some(a) = self.replay.as_deref_mut() {
            a.candidate(
                State::Held(t),
                Some(act.split()),
                match went {
                    Went::Pruned => claim::Admission::Pruned,
                    Went::VerifiedRepeat(discovery) => claim::Admission::Seen { discovery },
                    Went::Seen(j) => claim::Admission::Seen {
                        discovery: u64::from(j),
                    },
                    Went::Kept(_) => claim::Admission::New,
                },
            )?;
        }
        let eff_st = match &norm_t {
            Some(v) => St::Full(v),
            None => t.st(),
        };
        let eff_list = || norm_t.clone().unwrap_or_else(|| t.to_list());
        let at = |went: &Went| match *went {
            Went::Kept(id) => At::Kept(id),
            Went::Pruned => At::Pruned {
                parent: Some(i),
                state: eff_list(),
                action: Some(act.label()),
            },
            Went::Seen(_) | Went::VerifiedRepeat(_) => At::Seen {
                parent: i,
                state: eff_list(),
                action: act.label(),
            },
        };
        // Worker includes a kept successor even when its own checks stop Next
        if let (Went::Kept(to) | Went::Seen(to), Some(g)) = (&went, &mut self.live) {
            let to = *to;
            if matches!(went, Went::Kept(_)) {
                g.admit_state(self.m, to, &self.nodes[to as usize].state, false)?;
            }
            // equal values can expose different representations through DOMAIN and ToString
            let concrete = g.view
                || (matches!(went, Went::Seen(_))
                    && !State::Held(t)
                        .values()
                        .zip(self.nodes[to as usize].state.iter())
                        .all(|(a, b)| a.identical(b)));
            g.edge(self.m, i, to, act.label(), concrete.then(eff_list))?;
        }
        if self.checks != Checks::Temporal {
            // TLC checks the invariants of a state it has not seen, then the PROPERTY's
            // [][A]_v on every step it generates, at the level of the state the step leaves
            if !matches!(went, Went::Seen(_) | Went::VerifiedRepeat(_)) {
                if self.cont.is_some() {
                    // Under --continue, TLC stops at the first false invariant of a successor
                    // (`CheckMode::Continue.invariant_scan`) and keeps exploring
                    let scan = CheckMode::Continue.invariant_scan(false);
                    for (k, inv) in self.props.invariants.iter().enumerate() {
                        self.m.level.set(depth);
                        let name = &inv.name;
                        match self.m.eval(inv.expr, &inv.env, &Ctx::succ(None, eff_st)) {
                            Ok(Value::Bool(true)) => {}
                            Ok(Value::Bool(false)) => {
                                let name = name.clone();
                                if let Some(w) = self.replay.as_deref_mut() {
                                    w.violation(k, &name)?;
                                }
                                let mut steps = self.path(&At::Kept(i));
                                steps.push((
                                    eff_list(),
                                    Some(act.label()),
                                    matches!(went, Went::Pruned),
                                    None,
                                ));
                                // TLC prints the trace as it meets the state, and where it
                                // fails recovering it, stops there with that error
                                let decision = self.recovered(
                                    &steps,
                                    TraceFailure::Invariant(InvariantSite::Successor(expanded(
                                        steps.len() - 1,
                                    ))),
                                    CheckEnd::Answered,
                                )?;
                                let mut trace = self.render(&steps, Head::Violated(&name))?;
                                trace.recovery = Some(decision);
                                let display = self.take_display();
                                if let Some(cont) = &mut self.cont {
                                    cont.record(
                                        crate::diag::ContinueKind::Invariant(name),
                                        depth,
                                        (depth - 1, parent_at, succ_seq),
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
                                return Ok(Some(Failure::Invariant(k, at(&went), breach)));
                            }
                            Err(f) => {
                                if let Some(raised) = Raised::of(&f) {
                                    let breach = Breach::Error {
                                        message: CheckError::raised(f)?,
                                        raised,
                                    };
                                    return Ok(Some(Failure::Invariant(k, at(&went), breach)));
                                }
                                return Err(f);
                            }
                        }
                    }
                } else if let Some((k, breach)) = self.invariants(eff_st, depth)? {
                    if let Some(g) = &mut self.graph {
                        g.stop();
                    }
                    return Ok(Some(Failure::Invariant(k, at(&went), breach)));
                }
            }
            let popped = if self.prog.uses_trace && !self.props.action_props.is_empty() {
                self.m.trace_prefix.borrow_mut().as_mut().and_then(Vec::pop)
            } else {
                None
            };
            let prop_res = self.action_properties(s, eff_st, depth - 1).map(|opt| {
                opt.map(|(k, breach)| match breach {
                    Breach::False => Failure::Property(PropertyKind::Action, k, at(&went)),
                    Breach::Error { message, raised } => Failure::ActionPropertyError {
                        k,
                        at: at(&went),
                        message,
                        raised,
                    },
                })
            });
            if let Some(rec) = popped
                && let Some(p) = self.m.trace_prefix.borrow_mut().as_mut()
            {
                p.push(rec);
            }
            if let Some(f) = prop_res? {
                return Ok(Some(f));
            }
        }
        Ok(None)
    }
}
