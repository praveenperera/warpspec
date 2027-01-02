//! TLC's liveness step on an expanded state, and the temporal check past a SYMMETRY

use std::cell::Cell;
use std::collections::BTreeMap;

use warpspec_abi::check_order::CycleSearch;
use warpspec_abi::finalization::{self, CheckEnd};
use warpspec_sema::hir::Expr;

use crate::action::{Label, Sink, Succ};
use crate::check::PrintPhase;
use crate::early::Known;
use crate::error::{Fault, R};
use crate::eval::{Machine, St};
use crate::finalize::{
    Finalized, Finalizers, LassoStates, LivenessRecovery, PrefixStates, TraceSteps, Unreplayed,
    liveness_postconditions, recover_liveness,
};
use crate::list::List;
use crate::live::{self, AtomFault, Expansion, Nodes, Plan, Raised, Recorder, Retried, WalkReplay};
use crate::memory::{BudgetedTable, BudgetedVec};
use crate::startup::ResolvedChecks;
use crate::value::Value;

use crate::check::failure::Failure;
use crate::check::judge::{Checks, InModel};
use crate::check::limits::Limits;
use crate::check::recovery::lasso::{Recovered, regenerate};
use crate::check::recovery::render::Head;
use crate::check::recovery::view::ViewReplay;
use crate::check::recovery::{CompletedDisplay, Finalizing, Step};
use crate::check::report::Trace;
use crate::check::search::Search;
use crate::check::stop::{Stop, stop};
use crate::check::store::{Pool, Seen, node_id};
use crate::check::symmetry::Permutations;
use crate::check::verdict::{Lasso, PropertyKind, Replay, Verdict};
use crate::check::witness::SearchTotals;
use crate::check::witness::{Evidence, Live};
use crate::regenerated::OrbitWalk;

/// Who makes TLC's liveness step where the search records no graph for it
pub(super) enum Unrecorded<'p> {
    /// The graph of orbits cannot tell what TLC's step meets from here on, as `why` says. A
    /// second search over every state checks the temporal PROPERTIES
    Symmetry { plan: Box<Plan<'p>>, why: String },
    /// The compiled search a witness replays made it, over the graph only it recorded
    Claimed(Box<Plan<'p>>),
}

/// What the search over every state of a spec with a SYMMETRY found wrong with its temporal
/// PROPERTIES
pub(super) enum Unreduced {
    /// A cycle that violates the PROPERTY, and the states of its lasso
    Lasso(String, Lasso, LassoStates),
    /// A finite path that violates the safety part of one, with its verdict
    Prefix(Verdict, Option<Trace>, PrefixStates),
    /// A temporal predicate raised on a state or step no orbit's state stood for, with the trace
    /// to the state expanded
    Raised(Verdict, Option<Trace>, Option<Finalized>),
}

/// The temporal PROPERTIES of `plan` checked over every state of a spec whose search by
/// orbits passed: a second search, with no SYMMETRY, that records the graph and makes no
/// other check, under the first one's limits. It runs no effect, as it expands
/// the states a second time, and the counts stay the first search's, as TLC's are
pub(super) fn unreduced_liveness<'p>(
    m: &Machine<'p>,
    props: &ResolvedChecks<'p>,
    init: &'p Expr,
    plan: Plan<'p>,
    exec: crate::uses::ExecutionPlan,
    limits: Limits,
) -> Result<Option<Unreduced>, Stop> {
    let prog = m.prog;
    // the cfg's own finalizers read the counts of the first search
    let finalizers = match Finalizers::has_user_finalizers(prog) {
        true => None,
        false => Finalizers::of(prog),
    };
    let mut s = Search {
        init_rng: m.rng_state(),
        m,
        prog,
        props,
        init,
        nodes: BudgetedVec::new(),
        seen: Seen::default(),
        pool: Pool::default(),
        perms: Permutations::default(),
        stats: SearchTotals::default(),
        limits,
        limit: None,
        full: false,
        past_slots: false,
        since_measured: 0,
        unprinted: None,
        live: Some(Recorder::new(plan, Nodes::States, &exec)),
        unrecorded: None,
        exec,
        checks: Checks::Temporal,
        graph: None,
        cont: None,
        finalizing: finalizers.map(Finalizing::new),
        prefix: None,
        interrupted: Cell::new(None),
        evidence: Live,
        dfid: None,
        row: None,
    };
    let deferred = m.defer_as(crate::eval::Deferral::Unreduced);
    let was_distinct = m.search.distinct.replace(None);
    let regs = m.registers.values.borrow().clone();
    let prev_diameter = m.search.diameter.replace(None);
    let _level = m.at_level(0);
    let r = s.search(&mut |_| {});
    *m.registers.values.borrow_mut() = regs;
    m.search.distinct.set(was_distinct);
    m.search.diameter.set(prev_diameter);
    drop(deferred);
    if let Some(why) = s.limit.take() {
        return Err(Stop::Limit(why));
    }
    let (verdict, trace) = r.map_err(stop)?;
    let met = match verdict {
        Verdict::Passed => None,
        violated @ Verdict::PropertyViolated {
            kind: PropertyKind::SafetyTemporal,
            ..
        } => {
            // this search runs no effect, so the recovery it stands for may have none
            let recovery = s.exec.unwalked_recovery();
            recovery.map_err(|r| Stop::Unsupported(r.to_string()))?;
            let path = s.prefix.take().ok_or_else(|| {
                Stop::Fault("a safety-temporal violation without its path".into())
            })?;
            return Ok(Some(Unreduced::Prefix(violated, trace, path)));
        }
        // the error is on a behavior of the spec, which a pass over the orbits only missed
        v @ (Verdict::LivenessError { .. } | Verdict::InitTemporalError { .. }) => {
            let done = (s.finalizing.take()).and_then(|f| f.done.take());
            let finalized = done.map(|d| d.finalized);
            return Ok(Some(Unreduced::Raised(v, trace, finalized)));
        }
        Verdict::NextError { message, .. } => Some(format!("computing a successor, {message}")),
        Verdict::InitError { message, .. } => Some(format!("computing Init, {message}")),
        v @ (Verdict::NoNextAction
        | Verdict::Violated { .. }
        | Verdict::InvariantError { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. }
        | Verdict::Assumption { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::ActionPropertyError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::SpecError { .. }
        | Verdict::Continued(_)) => Some(format!("{v:?}")),
    };
    if let Some(met) = met {
        return Err(Stop::Unsupported(format!(
            "under the SYMMETRY, the search over every state for the temporal PROPERTIES met \
             an error on a state the search by orbits did not stand for: {met}"
        )));
    }
    let g = s.live.take().expect("the search records the graph");
    let exec = std::mem::take(&mut s.exec);
    drop(s);
    // with no replay the graph keeps no lasso walk to recover, and the check refuses a
    // lasso whose recovery could print or write a register
    let found = live::check_finished(m, &g, None, &exec).map_err(stop)?;
    if let Some(found) = &found {
        regenerate(m, init, found.states.recovered(), None).map_err(stop)?;
    }
    Ok(found.map(|f| Unreduced::Lasso(f.property, f.lasso, f.states)))
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    /// TLC's report of a safety part of temporal `property` that the graph's trace `path`
    /// violates: its liveness checker prints the trace as it prints a lasso with no stem,
    /// recovering the states by running Init and Next again between the ALIAS rows, names the
    /// property, then runs the POSTCONDITIONs, with no worker walk of the counterexample.
    /// `claimed` names the action of each step where a claim gives the path, as only the
    /// compiled search has the graph
    pub(super) fn safety_temporal(
        &mut self,
        property: String,
        path: &[u32],
        claimed: Option<&[Label]>,
    ) -> R<(Verdict, Option<Trace>)> {
        if let Some(g) = &mut self.graph {
            g.stop();
        }
        let m = self.m;
        let Some(g) = self.live.as_ref() else {
            return Err(Fault::unsupported(
                "a safety-temporal violation with no liveness graph",
            ));
        };
        // TLC evaluates the properties again on the trace to name the violated one, which the
        // interpreter does not repeat
        self.exec
            .property_naming()
            .map_err(|r| Fault::unsupported(r.to_string()))?;
        // the trace is the search's own path, so Init and Next run again along it whatever
        // order the graph evaluated its atoms in; a graph of merged states recovers its
        // concrete states without repeating what they print
        let replayed = !g.merges();
        if !replayed {
            self.exec
                .unwalked_recovery()
                .map_err(|r| Fault::unsupported(r.to_string()))?;
        }
        let steps = if g.merges() {
            let replay = ViewReplay::new(self);
            let steps = replay.safety_path(path)?;
            if !self.violates(&g.plan, &property, &steps) && !replay.merges_nothing(path, &steps)? {
                return Err(Fault::unsupported(format!(
                    "TLC's counterexample to {property} is a path of merged states, and the \
                     behavior recovered from it does not violate {property}"
                )));
            }
            steps
        } else {
            let mut steps = Vec::with_capacity(path.len());
            for (pos, &sid) in path.iter().enumerate() {
                let node = &self.nodes[sid as usize];
                let label = if pos == 0 {
                    None
                } else if let Some(labels) = claimed {
                    labels.get(pos - 1).cloned()
                } else {
                    g.edge_between(path[pos - 1], sid)
                        .and_then(|e| g.labels.get(e).cloned())
                        .or_else(|| node.action.clone())
                };
                steps.push((node.state.clone(), label, false, None));
            }
            steps
        };
        let states: Vec<List<Value>> = steps.iter().map(|step| step.0.clone()).collect();
        let finalizing = self
            .finalizing
            .as_ref()
            .filter(|f| f.done.borrow().is_none());
        let fin = finalizing.map(|f| &f.finalizers);
        let lasso = finalization::Lasso::safety_prefix(
            states.len(),
            liveness_postconditions(fin, CheckEnd::Answered),
        )
        .ok_or_else(|| Fault::unsupported("an empty safety-temporal trace"))?;
        let actions: Vec<_> = steps.iter().skip(1).map(|step| step.1.clone()).collect();
        let trace = TraceSteps {
            actions: &actions,
            reported: true,
            close: None,
        };
        let rp = ViewReplay::new(self);
        let mut walked;
        let recovery: &mut dyn LivenessRecovery = if replayed {
            walked = WalkReplay::safety(m, g, &rp, path);
            &mut walked
        } else {
            let trace = Recovered {
                states: &states,
                back: None,
            };
            self.regenerate(trace)?;
            &mut Unreplayed
        };
        let counts = self.stop_counts();
        match finalizing {
            Some(f) => {
                let prints = m.output.prints.next();
                let finalized =
                    f.finalizers
                        .print_liveness(m, lasso, (&states, trace), counts, recovery)?;
                *f.done.borrow_mut() = Some(CompletedDisplay {
                    before: prints,
                    finalized,
                    labels: BTreeMap::new(),
                });
            }
            None => m.output.prints.within(PrintPhase::Recovery, || {
                recover_liveness(lasso, &states, recovery)
            })?,
        }
        self.prefix = Some(PrefixStates { states, actions });
        let kind = PropertyKind::SafetyTemporal;
        let trace = self.render(&steps, Head::Property(kind, &property))?;
        Ok((Verdict::PropertyViolated { kind, property }, Some(trace)))
    }

    /// Whether `path`, which TLC reports against the safety part of temporal `property`, joins
    /// states of an orbit into no behavior known to violate it. Where the run looks for cycles
    /// too, the kept states alone must be one. This search then goes on without a liveness step
    /// for TLC's counts, and the one over every state decides
    pub(super) fn left_to_every_state(&mut self, property: &str, path: &[u32]) -> R<bool> {
        let Some(g) = self.live.as_ref().filter(|g| g.orbits()) else {
            return Ok(false);
        };
        match self.prog.cycle_search {
            CycleSearch::Run => {
                if self.exec.property_naming().is_ok() && self.ends_badly(g, property, path) {
                    return Ok(false);
                }
            }
            CycleSearch::Skip => {
                let replay = ViewReplay::new(self);
                let steps = replay.safety_path(path)?;
                if self.violates(&g.plan, property, &steps)
                    || replay.merges_nothing(path, &steps)?
                {
                    return Ok(false);
                }
            }
        }
        if let Some(g) = self.live.take() {
            let why = format!("a finite counterexample to {property} through orbits");
            self.leave_undecided(g, why)?;
        }
        Ok(true)
    }

    /// Whether the recovered states violate the safety part of temporal `property`. A node of
    /// the graph stands for every state of its view or orbit, and TLC follows the tableau from a
    /// successor to the state its node stands for, so its path need not be one behavior
    fn violates(&self, plan: &Plan<'p>, property: &str, steps: &[Step]) -> bool {
        let states: Vec<&[Value]> = steps.iter().map(|step| &step.0[..]).collect();
        let _deferred = self.m.defer_as(crate::eval::Deferral::Liveness);
        let mut named = (0..plan.checks.len()).filter(|&i| plan.checks[i].property == property);
        named.any(|i| plan.ends_badly(self.m, i, &states))
    }

    /// TLC's liveness step on expanded state `from`, whose Next `finished` unless a failure
    /// stopped it, with the search to run Next again where the step revisits a state
    pub(super) fn liveness_step(&mut self, from: u32, finished: bool) -> R<Expansion> {
        if finished {
            self.orbit_step(false)?;
        }
        let Some(mut g) = self.live.take() else {
            return Ok(Expansion::Complete);
        };
        let level = self.nodes[from as usize].level;
        let m = self.m;
        let orbits = g.orbits();
        let unkept = match orbits && !finished {
            true => Unkept::Numbered(BudgetedTable::new()),
            false => Unkept::Refused,
        };
        let mut revisit = Revisit::new(self, unkept);
        let mut step = || g.expanded_schedule(m, from, level, finished, &mut revisit);
        let result = match orbits {
            true => m.output.regenerated.of_orbits(OrbitWalk::Recorded, step),
            false => step(),
        };
        self.recorded(g, result, Expansion::Complete)
    }

    /// TLC's `addInitState` of its liveness checker on kept initial state `id`: the temporal
    /// predicate that raised and its error, if one did
    pub(super) fn liveness_init(&mut self, id: u32) -> R<Option<(String, AtomFault)>> {
        let Some(mut g) = self.live.take() else {
            return Ok(None);
        };
        let result = {
            let _level = self.m.at_level(1);
            g.init_state(self.m, id, &self.nodes[id as usize].state)
        };
        self.recorded(g, result, None)
    }

    /// What recording into `g` gave. A graph of orbits that cannot answer leaves the check to
    /// the second search, which decides it over every state, so the search goes on as `passed`
    fn recorded<T>(&mut self, g: Recorder<'p>, result: R<T>, passed: T) -> R<T> {
        match result {
            Err(Fault::Unsupported(why)) if g.orbits() && !self.stopped_short() => {
                self.leave_undecided(g, why)?;
                Ok(passed)
            }
            result => {
                self.live = Some(g);
                result
            }
        }
    }

    /// Gives up the graph of orbits, for `why`. A step it does not make can neither print nor
    /// write, or the answer would lack that
    fn leave_undecided(&mut self, g: Recorder<'p>, why: String) -> R<()> {
        if self.exec.temporal.observable() {
            return Err(undecided_step(&why));
        }
        self.m.output.regenerated.recorded_gave_up();
        let plan = Box::new(g.plan);
        self.unrecorded = Some(Unrecorded::Symmetry { plan, why });
        Ok(())
    }

    /// Counts what TLC's liveness step generates again on the state just expanded under a
    /// SYMMETRY, or enters the initial states where `root`, for the coverage of a run whose graph
    /// of orbits gives up. Each orbit is read here by the state that stands for it
    pub(super) fn orbit_step(&mut self, root: bool) -> R<()> {
        let Some(graph) = &mut self.graph else {
            return Ok(());
        };
        let plan = match (&self.live, &self.unrecorded) {
            (Some(g), _) if g.orbits() => &g.plan,
            (None, Some(Unrecorded::Symmetry { plan, .. })) => plan,
            (Some(_), _) | (None, Some(Unrecorded::Claimed(_)) | None) => return Ok(()),
        };
        let Some(newest) = self.nodes.as_slice().last() else {
            return Ok(());
        };
        let states = self.nodes.as_slice();
        let m = self.m;
        m.output.regenerated.of_orbits(OrbitWalk::Numbered, || {
            graph.walked(m, plan, states, |node| &node.state, newest.level, root)
        })
    }

    /// The error the claimed search met in TLC's liveness step on `from`, whose expansion the
    /// witness has just run again
    pub(super) fn claimed_step(&self, from: u32) -> R<Option<Expansion>> {
        let Some(Unrecorded::Claimed(plan)) = &self.unrecorded else {
            return Ok(None);
        };
        let state = &self.nodes[from as usize].state;
        self.evidence.raised_step(self.m, plan, state)
    }

    /// TLC's liveness step on kept state `from` after failure `f` stopped its expansion:
    /// `Worker.run` calls `doNextCheckLiveness` after every stop, a false invariant, a
    /// deadlock or a violated `[][A]_v` too, on the successors generated so far and the
    /// stutter, so its prints and writes follow the trace. Only a liveness retry with a call
    /// stack suppresses the earlier failure's replay. After a failure that keeps no call
    /// stack, that retry prints a Java call stack, a diagnostic the answer leaves out, and
    /// evaluates the temporal PROPERTIES again, which the plan must show changes nothing
    pub(super) fn liveness_replay(&mut self, f: &Failure, from: u32) -> R<Replay> {
        let keeps = match f {
            // the liveness step raised the failure itself
            Failure::Liveness { .. } => return Ok(Replay::Quiet),
            _ if self.cont.is_some() => return Ok(Replay::Quiet),
            f => f.keeps_call_stack(),
        };
        let second = match &self.unrecorded {
            Some(Unrecorded::Symmetry { why, .. }) => return Err(undecided_step(why)),
            Some(Unrecorded::Claimed(plan)) => E::stopped_step(self, plan, from)?,
            None if self.live.is_none() => return Ok(Replay::Quiet),
            None => {
                let m = self.m;
                let step = || self.liveness_step(from, false);
                let met = m.output.prints.within(PrintPhase::Liveness, step)?;
                if let Some(Unrecorded::Symmetry { why, .. }) = &self.unrecorded {
                    return Err(undecided_step(why));
                }
                match met {
                    Expansion::Complete => SecondError::None,
                    Expansion::SafetyHit { property, trace } => {
                        self.exec
                            .second_report()
                            .map_err(|r| Fault::unsupported(r.to_string()))?;
                        let g = self.live.as_ref();
                        match g.is_none_or(|g| self.ends_badly(g, &property, &trace)) {
                            true => SecondError::Violation(property),
                            false => SecondError::None,
                        }
                    }
                    Expansion::AtomFault { atom, fault } => SecondError::Atom(atom, fault),
                }
            }
        };
        Ok(match second {
            SecondError::None | SecondError::Atom(_, AtomFault::AfterEval(_)) => Replay::Quiet,
            SecondError::Atom(atom, AtomFault::Raised(raised)) if keeps => {
                match self.retried(&atom, &raised, from) {
                    Retried::Caught => Replay::Skipped,
                    Retried::Passed => Replay::Quiet,
                    Retried::Unknown => {
                        return Err(Fault::unsupported(
                            "a liveness atom raising after the search stopped, in an operation on a \
                         value whose source the interpreter does not track, where whether TLC \
                         replays the state depends on it",
                        ));
                    }
                }
            }
            // TLC prints the call stack of a retry of the step after the trace, which words a
            // diagnostic only, and keeps the first failure's exit; the retry evaluates the
            // temporal PROPERTIES again, which changes nothing where they do nothing observable
            SecondError::Atom(_, AtomFault::Raised(..)) if !self.exec.temporal.observable() => {
                Replay::Quiet
            }
            SecondError::Atom(_, AtomFault::Raised(..)) => {
                return Err(Fault::unsupported(
                    "a liveness atom raising after the search stopped, where TLC's retry of \
                     the step evaluates temporal PROPERTIES that print or write again",
                ));
            }
            // TLC reports the violation after the first error's trace, and keeps the first
            // error's exit and call stack
            SecondError::Violation(property) => {
                self.exec
                    .second_report()
                    .map_err(|r| Fault::unsupported(r.to_string()))?;
                self.m.output.messages.borrow_mut().also_violated = Some(property);
                Replay::Quiet
            }
        })
    }

    /// What TLC's retry of its liveness step on kept state `from` makes of the error `raised` of
    /// its predicate `atom`
    fn retried(&self, atom: &str, raised: &Raised, from: u32) -> Retried {
        let plan = match (&self.unrecorded, &self.live) {
            (Some(Unrecorded::Claimed(plan)), _) => plan,
            (_, Some(g)) => &g.plan,
            (_, None) => return Retried::Unknown,
        };
        plan.retried(self.m, atom, raised, &self.nodes[from as usize].state)
    }

    /// Whether the finite counterexample to `property` that TLC's liveness step met along the
    /// kept states `path` is a behavior that violates it. A step through orbits that did not
    /// find the state kept for its orbit may belong to none
    fn ends_badly(&self, g: &Recorder<'p>, property: &str, path: &[u32]) -> bool {
        if !g.orbits() {
            return true;
        }
        let found = |w: &[u32]| w[0] == w[1] || self.nodes[w[1] as usize].parent == Some(w[0]);
        if !path.windows(2).all(found) {
            return false;
        }
        let _effects = self.m.defer(self.exec.verification());
        let states: Vec<&[Value]> = (path.iter())
            .map(|&id| &*self.nodes[id as usize].state)
            .collect();
        let named = |checks: &[usize]| {
            (checks.first()).is_some_and(|&first| g.plan.checks[first].property == property)
        };
        (g.plan.schedule.solutions.iter())
            .filter(|s| named(&s.safety_checks))
            .flat_map(|s| &s.safety_checks)
            .any(|&check| g.plan.ends_badly(self.m, check, &states))
    }
}

/// The refusal where the answer needs a liveness step on a graph of orbits that `why` left
/// undecided
fn undecided_step(why: &str) -> Fault {
    Fault::unsupported(format!(
        "what TLC's liveness step meets on the states a SYMMETRY keeps: {why}"
    ))
}

/// What TLC's liveness step met on a state whose expansion a failure had stopped
pub(super) enum SecondError {
    None,
    /// The finite violation of this temporal property
    Violation(String),
    /// This temporal predicate raised
    Atom(String, AtomFault),
}

/// What TLC's liveness revisit of an expanded state runs again through the search: Next,
/// action by action, then the CONSTRAINT, ACTION_CONSTRAINT and VIEW on each successor,
/// adding nothing to the search's counts. An error there, which TLC raises from its liveness
/// checker, is refused
struct Revisit<'s, 'm, 'p, E> {
    search: &'s Search<'m, 'p, E>,
    buf: Vec<Option<Value>>,
    unkept: Unkept,
}

/// What a revisit makes of a successor the search never kept
enum Unkept {
    /// The search's own expansion of the state would have kept it
    Refused,
    /// A failure stopped the expansion that would have kept its orbit, so TLC's graph holds the
    /// orbit alone. The keys of these orbits, numbered after the kept states
    Numbered(BudgetedTable<(Value, u32)>),
}

impl<'s, 'm, 'p, E: Evidence> Revisit<'s, 'm, 'p, E> {
    fn new(search: &'s Search<'m, 'p, E>, unkept: Unkept) -> Self {
        let buf = vec![None; search.prog.hir.vars.len()];
        Revisit {
            search,
            buf,
            unkept,
        }
    }

    /// The number of `t`, at depth `level`, whose orbit the search never kept
    fn unkept(&mut self, t: &List<Value>, level: u64) -> R<u32> {
        let Unkept::Numbered(orbits) = &mut self.unkept else {
            return Err(Fault::unsupported(
                "a successor TLC's liveness revisit generates that the search's expansion of \
                 the same state never kept",
            ));
        };
        let (key, _) = self.search.key_and_state(t, level)?;
        let hash = key.hash64();
        if let Some(&(_, id)) = orbits.find(hash, |(k, _)| *k == key) {
            return Ok(id);
        }
        let id = node_id(self.search.nodes.len() + orbits.len())?;
        let gate = Some(&*self.search.m.limits.memory);
        orbits.reserve(
            1,
            |(k, _)| k.hash64(),
            gate,
            || "orbits TLC's liveness step reaches".into(),
        )?;
        orbits.insert_unique(hash, (key, id), |(k, _)| k.hash64());
        Ok(id)
    }
}

/// The refusal of an error TLC raises evaluating `what` on a liveness revisit
fn revisit_error(what: &str, fault: Fault) -> Fault {
    if fault.is_tlc_error() {
        Fault::unsupported(format!(
            "{what} raising on TLC's liveness revisit of an expanded state: {}",
            fault.message()
        ))
    } else {
        fault
    }
}

impl<'p, E: Evidence> live::Regenerate<'p> for Revisit<'_, '_, 'p, E> {
    fn actions(&mut self) -> R<usize> {
        self.search.recovery_actions()
    }

    fn next_states(
        &mut self,
        action: usize,
        s: &[Value],
        level: u64,
    ) -> R<Vec<(List<Value>, Label)>> {
        let (m, prog) = (self.search.m, self.search.prog);
        let _level = m.at_level(level);
        if prog.uses_random_search {
            m.seed_state_rng(s);
        }
        if prog.uses_trace {
            return Err(Fault::unsupported(
                "TLCExt!Trace in Next on TLC's liveness revisit of an expanded state",
            ));
        }
        let mut out = Vec::new();
        let mut emit = |t: Succ<'_>, act: &crate::action::Act, _: &Known| -> R<bool> {
            out.push((t.to_list(), act.label()));
            Ok(true)
        };
        let mut sink = Sink::new(&mut emit);
        m.enter_stage(crate::eval::Stage::Ordered);
        let result = crate::action::action_states(m, s, &mut self.buf, action, &mut sink);
        m.enter_stage(crate::eval::Stage::Search);
        result.map_err(|f| revisit_error("Next", f.fault))?;
        if self.search.graph.is_some()
            && let Some(planned) = m.actions.get().and_then(|a| a.get(action))
        {
            let n = out.len() as u64;
            m.output.regenerated.successors(&planned.act.name, n);
        }
        Ok(out)
    }

    fn repeated(&mut self, state: u32) {
        if let Some(graph) = &self.search.graph {
            graph.again(self.search.m, state);
        }
    }

    fn kept(&mut self, s: &[Value], t: &List<Value>, level: u64) -> R<Option<u32>> {
        let search = self.search;
        let m = search.m;
        m.enter_stage(crate::eval::Stage::Ordered);
        let judged = m.judge(Some(s), St::Full(t), level, &Known::NONE, search.checks);
        m.enter_stage(crate::eval::Stage::Search);
        match judged {
            Ok(InModel::Kept) => {}
            Ok(InModel::Pruned) => return Ok(None),
            Ok(InModel::NotBoolean(_, why)) => {
                return Err(revisit_error("a CONSTRAINT", Fault::eval(why.to_string())));
            }
            Err((_, fault)) => return Err(revisit_error("a CONSTRAINT", fault)),
        }
        match search.kept_id(t, level)? {
            Some(id) => Ok(Some(id)),
            None => self.unkept(t, level).map(Some),
        }
    }
}
