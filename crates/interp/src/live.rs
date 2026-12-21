//! Liveness: the temporal PROPERTIES and the SPECIFICATION's fairness, checked over the state
//! graph the search records, as the compiled pipeline checks them
//!
//! `formula` reads each temporal conjunct through the property front end the generator
//! shares (`warpspec_tableau::frontend`), into checks with a tableau each; `graph` records the graph and evaluates the atoms as the search runs; and
//! `product` searches each check's product with the graph for a fair accepting cycle, in the
//! compiled pipeline's order, so the first check that fails and its lasso are the compiled
//! pipeline's. What either would refuse, or would answer otherwise than TLC, is declined
//!
//! Under a VIEW the graph is one of views, and a counterexample is TLC's replay of it: from
//! each state shown, the first successor Next generates in the next node's view, which need
//! not be the state that view stands for. TLC's replay applies no CONSTRAINT or
//! ACTION_CONSTRAINT, so under one it may step to, and start from, a state they prune. Where
//! that replay can fail, or where TLC's counterexample depends on its fingerprint order, the
//! check is declined as the compiled pipeline refuses it

mod formula;
mod graph;
mod order;
mod product;

pub(crate) use graph::{AtomFault, Expansion, Regenerate, eval_state_raw};

use std::collections::{HashMap, HashSet, VecDeque};

use serde_json::{Value as Json, json};

use crate::action::Label;
use crate::check::Lasso;
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::finalize::{
    self, Finalized, Finalizers, LassoStates, LivenessRecovery, RecoveredWalk, Unreplayed,
    liveness_postconditions,
};
use crate::list::List;
use crate::memory::{BudgetedVec, Gate};
use crate::render::show_state;
use crate::value::Value;
use warpspec_abi::finalization::{self as fin, CheckEnd, LassoClose, SearchCounts};
use warpspec_tableau::Tf;

use formula::Check;
pub(crate) use formula::{Plan, PlanError, ResolvedProps, resolve_props};
pub(crate) use graph::Recorder;
use product::{Stems, view_refusal};

/// TLC's recovery of a counterexample's states under a VIEW, over the states it meets, each
/// numbered once met
pub(crate) trait Replay {
    /// Recover the trace's state in node `to` as TLC does, running Init again where `from`
    /// is None, and otherwise Next from state `from` at depth `level`, the depth of the state
    /// it steps to less one
    fn recover_step(&self, from: Option<&List<Value>>, to: u32, level: u64) -> R<List<Value>>;
    /// Recover the action on the final non-stuttering step after naming the properties, from
    /// the lasso's last state `from` at depth `level`
    fn close_cycle(&self, from: &List<Value>, to: u32, level: u64) -> R<()>;
    /// The number of state `s`, which it is given if it has none yet
    fn number(&self, s: &List<Value>) -> R<u32>;
    /// The state numbered `n`
    fn state(&self, n: u32) -> List<Value>;
    /// The number of the first state Init generates in initial node `node`'s view, as TLC
    /// recovers a counterexample's first state from its fingerprint with no CONSTRAINT: the
    /// state the node stands for unless the CONSTRAINT prunes an earlier one in its view
    fn initial(&self, node: u32) -> R<u32>;
    /// Whether the graph holds a step for every successor Next generates from a state it
    /// expands, as no CONSTRAINT or ACTION_CONSTRAINT prunes one. Without it a successor
    /// pruned ahead of a kept one in its view is the one TLC's replay steps to, so no step's
    /// replay is read off the graph's edges
    fn complete(&self) -> bool;
    /// The first successor of the state numbered `from` that Next generates in node `to`'s
    /// view, with the action that gives it, as TLC recovers a trace's next state from its
    /// fingerprint; None where Next gives none
    fn first_of_view(&self, from: u32, to: u32) -> R<Option<(Label, u32)>>;
}

/// A temporal property's violation the liveness check found over its graph
pub(crate) struct Violation {
    pub(crate) property: String,
    pub(crate) lasso: Lasso,
    pub(crate) states: LassoStates,
    /// The graph's states the lasso walks, stem first, where the graph keeps TLC's schedule
    /// and TLC's recovery of the lasso runs Init and Next again
    walk: Option<Vec<u32>>,
}

impl Violation {
    /// TLC's liveness printer over the lasso: its recovery through `replay` where the graph
    /// `g` keeps TLC's schedule, the ALIAS rows and the POSTCONDITIONs of `finalizers` with
    /// the search's `counts`, all in TLC's order. Nothing is finalized with no `finalizers`
    pub(crate) fn print<'p>(
        &self,
        m: &Machine<'p>,
        g: &Recorder<'p>,
        replay: &dyn Replay,
        finalizers: Option<&Finalizers>,
        counts: SearchCounts,
    ) -> R<Option<Finalized>> {
        let LassoStates {
            states,
            stem,
            close,
        } = &self.states;
        let postconditions = liveness_postconditions(finalizers, CheckEnd::LivenessViolated);
        let lasso = fin::Lasso::new(*stem, states.len(), *close, postconditions)
            .ok_or_else(|| Fault::unsupported("a lasso TLC's liveness printer cannot show"))?;
        let mut walked;
        let recovery: &mut dyn LivenessRecovery = match &self.walk {
            Some(walk) => {
                walked = WalkReplay::lasso(m, g, replay, walk, *stem);
                &mut walked
            }
            None => &mut Unreplayed,
        };
        match finalizers {
            Some(f) => f
                .print_liveness(m, lasso, states, counts, recovery)
                .map(Some),
            None => finalize::recover_liveness(lasso, states, recovery).map(|()| None),
        }
    }
}

/// The recovery TLC's liveness printer runs over the graph's states `walk`: each state again
/// by Init or by Next from the one before it, then, over a lasso, the naming of the property
/// and the closing step
pub(crate) struct WalkReplay<'a, 'p> {
    m: &'a Machine<'p>,
    g: &'a Recorder<'p>,
    replay: &'a dyn Replay,
    walk: &'a [u32],
    /// How many states come before the cycle, none for a safety-temporal violation's trace
    stem: Option<usize>,
    last: Option<List<Value>>,
}

impl<'a, 'p> WalkReplay<'a, 'p> {
    /// Over the lasso `walk`, whose first `stem` states come before the cycle
    fn lasso(
        m: &'a Machine<'p>,
        g: &'a Recorder<'p>,
        replay: &'a dyn Replay,
        walk: &'a [u32],
        stem: usize,
    ) -> Self {
        WalkReplay {
            m,
            g,
            replay,
            walk,
            stem: Some(stem),
            last: None,
        }
    }

    /// Over the finite trace `walk` to a state that violates a safety part of a temporal
    /// property. Naming the property evaluates nothing the check can observe, as the check
    /// refuses a property that reaches a runtime operator there
    pub(crate) fn safety(
        m: &'a Machine<'p>,
        g: &'a Recorder<'p>,
        replay: &'a dyn Replay,
        walk: &'a [u32],
    ) -> Self {
        WalkReplay {
            m,
            g,
            replay,
            walk,
            stem: None,
            last: None,
        }
    }
}

impl LivenessRecovery for WalkReplay<'_, '_> {
    fn recover(&mut self, from: usize, through: usize, walk: &mut RecoveredWalk) -> R<()> {
        for i in from..=through {
            let prev = match (i, &self.last) {
                (0, _) => None,
                (_, Some(prev)) => Some(prev),
                (_, None) => {
                    return Err(Fault::unsupported(
                        "a lasso step recovered before the state it leaves",
                    ));
                }
            };
            let to = *self
                .walk
                .get(i)
                .ok_or_else(|| Fault::unsupported("a lasso recovered past its states"))?;
            // the step into the state at index i runs at the depth of the one it leaves
            let state = self.replay.recover_step(prev, to, i as u64)?;
            walk.recovered(i, state.clone())?;
            self.last = Some(state);
        }
        Ok(())
    }

    fn name(&mut self, safety_prefix: bool) -> R<()> {
        match (self.stem, safety_prefix) {
            (Some(stem), false) => self.g.replay_properties(self.m, self.walk, stem),
            (None, true) => Ok(()),
            (Some(_), true) | (None, false) => Err(Fault::unsupported(
                "naming a property over a trace of another shape",
            )),
        }
    }

    fn close(&mut self, to: usize) -> R<()> {
        let last = self
            .last
            .as_ref()
            .ok_or_else(|| Fault::unsupported("a lasso closed before it was recovered"))?;
        let back = *self
            .walk
            .get(to)
            .ok_or_else(|| Fault::unsupported("a lasso closing past its states"))?;
        self.replay.close_cycle(last, back, self.walk.len() as u64)
    }
}

/// How TLC comes by the states of a counterexample the check reports
#[derive(Clone, Copy)]
pub(crate) enum Recovery<'a> {
    /// They are the run's own, as a simulation's are
    Own,
    /// TLC runs Init, Next and the tableau again, which the check does under this plan
    Rerun(&'a crate::uses::ExecutionPlan),
}

/// The first check that fails over the graph `g` records, with its PROPERTY, its lasso and
/// the lasso's states, or None when every check holds; a graph of views replays its lasso
/// through `replay`. A graph that keeps TLC's schedule leaves the lasso's recovery to
/// [`Violation::print`]
pub(crate) fn check<'p>(
    m: &Machine<'p>,
    g: &Recorder<'p>,
    replay: Option<&dyn Replay>,
    recovery: Recovery<'_>,
) -> R<Option<Violation>> {
    let plan = &g.plan;
    for c in &plan.checks {
        let property = &c.property;
        let Some(out) = product::check(m, g, property, &c.tableau, &plan.fair)? else {
            continue;
        };
        // TLC recovers the lasso by running Init and Next again, repeating what they print and
        // write to its registers, and evaluates the tableau on it. Only a graph that keeps
        // TLC's schedule with a replay runs them again here; a graph of views never does, so
        // the plan must show TLC's walk changes nothing and sees what the search saw
        let walked = !g.view && g.plan.replay.is_some() && replay.is_some();
        if let Recovery::Rerun(exec) = recovery
            && !walked
        {
            exec.unwalked_recovery()
                .map_err(|r| Fault::unsupported(r.to_string()))?;
        }
        let (lasso, states, walk) = match (g.view, replay) {
            (false, _) => {
                let (stem, cycle) = (out.stem, out.cycle);
                let (lasso, states, all) = render(m, g, property, stem, cycle)?;
                (lasso, states, walked.then_some(all))
            }
            // the replay checks are bounded by the states they may meet rather than by the
            // time limit, which would hand a check whose search is done to the compiled
            // pipeline only to make the same checks there after its compile
            (true, Some(rp)) => {
                let (lasso, states) = m.untimed(|| replay_views(m, g, rp, c, out))?;
                (lasso, states, None)
            }
            (true, None) => unreachable!("a graph of views is checked with TLC's replay"),
        };
        m.messages.borrow_mut().warn_stuttering = lasso.cycle == 1
            && !m.prog.has_specification
            && (!plan.fair.is_empty() || warns_on_stutter(&c.formula));
        return Ok(Some(Violation {
            property: property.clone(),
            lasso,
            states,
            walk,
        }));
    }
    Ok(None)
}

/// LiveWorker warns for a nonempty possible error model or a box inside a promise
fn warns_on_stutter(formula: &Tf) -> bool {
    fn visit(f: &Tf, top: bool, promise: bool) -> bool {
        match f {
            f if top && f.is_promise_free_pem() => true,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().any(|x| visit(x, top, promise)),
            Tf::Eventually(x) => visit(x, false, true),
            Tf::Always(x) => promise || visit(x, false, false),
            Tf::Bool(_) | Tf::State(..) | Tf::Step(..) => false,
        }
    }
    visit(formula, true, false)
}

/// The lasso TLC's replay gives for the violation `out` of check `c` over the graph of views
/// `g`, declined where that replay can fail or where it depends on TLC's fingerprint order
fn replay_views(
    m: &Machine<'_>,
    g: &Recorder<'_>,
    rp: &dyn Replay,
    c: &Check,
    out: product::Outcome,
) -> R<(Lasso, LassoStates)> {
    let property = &c.property;
    let r = Replayed {
        g,
        rp,
        property,
        gate: &m.memory,
    };
    let bounds = Bounds::of(g, c, g.plan.fair.len());
    let entries = r.stems(&out.stems, &out.comp_states)?;
    let mut walk = Walk::default();
    walk.component(&r, &out.comp_states, Some(&entries), bounds)?;
    for comp in &out.accepting {
        if *comp != out.comp_states {
            walk.component(&r, comp, None, bounds)?;
        }
    }
    render_views(m, rp, property, out.stem, out.cycle).map_err(|e| {
        view_refusal(format!(
            ": {property} is violated, but TLC's concrete replay fails on its counterexample: {}",
            e.message()
        ))
    })
}

/// How far TLC's replay of a cycle through a component can go from where it enters it
#[derive(Clone, Copy)]
struct Bounds {
    /// Times the cycle may come back to the view it starts at: once for each condition it
    /// must pass, at least once
    returns: usize,
    /// Steps the cycle may take. TLC builds it by a depth-first search that walks a path of
    /// distinct nodes of its graph to each condition it has yet to pass, a node or a step
    /// where an `[]<>` part holds, then a breadth-first search back to the start
    /// (`LiveWorker.printTrace`), so it takes at most a path of distinct nodes for each
    /// condition and one more. Without a tableau TLC's graph has a node per view and each
    /// condition is a fairness constraint or one of the check's acceptance sets; with one,
    /// TLC's tableau is not this check's, and the cycle is bounded by its returns alone
    steps: usize,
}

impl Bounds {
    fn of(g: &Recorder<'_>, c: &Check, fair: usize) -> Self {
        let t = &c.tableau;
        let partial = t.accept.iter().filter(|a| a.len() < t.nodes.len()).count();
        let steps = if c.tableau_free {
            g.states.len().saturating_mul(fair + t.accept.len() + 2)
        } else {
            usize::MAX
        };
        Bounds {
            returns: (fair + partial).max(1),
            steps,
        }
    }
}

/// Concrete (view, state) pairs a replay may explore before the check is declined
const MAX_VIEW_REPLAY_STATES: usize = 65_536;

/// The replays of one check's counterexample under a VIEW
struct Replayed<'a, 'g, 'p> {
    g: &'a Recorder<'p>,
    rp: &'a dyn Replay,
    property: &'g str,
    gate: &'a Gate,
}

impl Replayed<'_, '_, '_> {
    /// The number of the state node `s` stands for
    fn own(&self, s: u32) -> R<u32> {
        self.rp.number(&self.g.states[s as usize])
    }

    /// Under a VIEW, declines a violation when TLC's replay can fail on a shortest stem into
    /// the selected component. TLC's trace recovery takes one such stem, which one depending
    /// on its fingerprint order, and replays it from the initial state of the stem's first
    /// view to the first successor in each next view. So every state a shortest stem's replay
    /// can reach must step to the next view on that stem, and one that enters the component
    /// must step to each view its view steps to inside the component, as the cycle replayed
    /// from it may take any of them. Returns every (view, state) pair reached at the
    /// component's entries, from which [`Walk::component`] goes on
    fn stems(&self, stems: &Stems, comp_states: &[u32]) -> R<Vec<(u32, u32)>> {
        let (g, rp, property) = (self.g, self.rp, self.property);
        let trap = || {
            view_refusal(format!(
                ": {property} is violated, but TLC's concrete replay can fail on a view-colliding step of a shortest stem into its counterexample's component"
            ))
        };
        // the states the replay can be at on each product node, with the node's graph state
        let mut at: HashMap<u32, (u32, Vec<u32>)> = HashMap::new();
        let mut work: Vec<(u32, u32)> = Vec::new();
        let mut explored = 0usize;
        let mut reach = |at: &mut HashMap<u32, (u32, Vec<u32>)>,
                         work: &mut Vec<(u32, u32)>,
                         v: u32,
                         s: u32,
                         c: u32|
         -> R<()> {
            let (_, cs) = at.entry(v).or_insert_with(|| (s, Vec::new()));
            if !cs.contains(&c) {
                explored += 1;
                if explored > MAX_VIEW_REPLAY_STATES {
                    return Err(view_refusal(format!(
                        ": {property} is violated, but shortest-stem concrete replay explores over {MAX_VIEW_REPLAY_STATES} states"
                    )));
                }
                cs.push(c);
                work.push((v, c));
            }
            Ok(())
        };
        for &(v, s) in &stems.roots {
            reach(&mut at, &mut work, v, s, rp.initial(s)?)?;
        }
        while let Some((v, c)) = work.pop() {
            let from = stems.edges.partition_point(|e| e.0 < v);
            for &(_, sv, w, t) in stems.edges[from..].iter().take_while(|e| e.0 == v) {
                // a step to the same view is a stuttering step of the stem, which TLC skips
                let next = if t == sv {
                    c
                } else {
                    rp.first_of_view(c, t)?.ok_or_else(trap)?.1
                };
                reach(&mut at, &mut work, w, t, next)?;
            }
        }
        let in_comp = |t: u32| comp_states.binary_search(&t).is_ok();
        let mut entries: Vec<(u32, u32)> = Vec::new();
        for v in &stems.targets {
            let Some((s, cs)) = at.get(v) else { continue };
            let own = self.own(*s)?;
            for &c in cs {
                if c != own {
                    for e in g.edges(*s) {
                        let t = g.dst[e];
                        if t != *s && in_comp(t) && rp.first_of_view(c, t)?.is_none() {
                            return Err(trap());
                        }
                    }
                }
                if !entries.contains(&(*s, c)) {
                    entries.push((*s, c));
                }
            }
        }
        Ok(entries)
    }
}

/// The replays [`Walk::component`] has explored, across every component and start, which
/// together may meet at most [`MAX_VIEW_REPLAY_STATES`] (view, state) pairs
#[derive(Default)]
struct Walk {
    met: HashSet<(u32, u32)>,
}

impl Walk {
    /// Under a VIEW, declines a violation in an accepting component of two or more views
    /// when TLC's replay of the first successor in each view can fail along a cycle through
    /// the component's view steps (aliased steps one after another and closing steps among
    /// them), starting from `entries` or, without them, from the state each view stands for.
    /// Each cycle is walked within `bounds`: past them TLC's cycle never goes, and a simple
    /// cycle that replays is not unrolled past its closing step. A walk reaches each (view,
    /// state) first in the fewest steps, as it goes breadth first, so a later way to one goes
    /// further only with fewer returns
    fn component(
        &mut self,
        r: &Replayed<'_, '_, '_>,
        comp_states: &[u32],
        entries: Option<&[(u32, u32)]>,
        bounds: Bounds,
    ) -> R<()> {
        let (g, rp, property) = (r.g, r.rp, r.property);
        if comp_states.len() < 2 {
            return Ok(());
        }
        let in_comp = |t: u32| comp_states.binary_search(&t).is_ok();
        let trap = || {
            view_refusal(format!(
                ": {property} is violated in a component where TLC's concrete replay can fail on a view-colliding step"
            ))
        };
        // each view's other views in the component, and whether every edge to one reaches
        // the state it stands for (budgeted through `r.gate`)
        let gate = r.gate;
        let why = || {
            format!(
                "the VIEW liveness replay graph of {} component views",
                comp_states.len()
            )
        };
        let mut adj: BudgetedVec<Vec<(u32, bool)>> =
            BudgetedVec::with_capacity(comp_states.len(), Some(gate), why)?;
        let mut has_alias = false;
        let mut raw: BudgetedVec<(u32, bool)> = BudgetedVec::new();
        for &s in comp_states {
            raw.clear();
            for e in g.edges(s) {
                let dst = g.dst[e];
                if dst != s && in_comp(dst) {
                    raw.push((dst, g.reaches_own(e)), Some(gate), why)?;
                }
            }
            raw.sort_unstable();
            let mut out: BudgetedVec<(u32, bool)> = BudgetedVec::new();
            for &(t, own) in &raw {
                match out.last_mut() {
                    Some((u, all)) if *u == t => *all &= own,
                    _ => out.push((t, own), Some(gate), why)?,
                }
            }
            has_alias |= out.iter().any(|&(_, own)| !own);
            adj.push_within_capacity(out.into_inner());
        }
        // Fast path before numbering component states: a complete graph with no view-colliding
        // edges and no entry seeds needs no replay walk.
        let complete = rp.complete();
        if complete && !has_alias && entries.is_none() {
            return Ok(());
        }
        let mut own: BudgetedVec<u32> =
            BudgetedVec::with_capacity(comp_states.len(), Some(gate), why)?;
        for &s in comp_states {
            own.push_within_capacity(r.own(s)?);
        }
        let mut seeds: BudgetedVec<(u32, u32)> = BudgetedVec::new();
        match entries {
            Some(es) => {
                for &(s, c) in es {
                    if in_comp(s) {
                        seeds.push((s, c), Some(gate), why)?;
                    }
                }
            }
            None => {
                seeds.reserve(comp_states.len(), Some(gate), why)?;
                for (&s, &c) in comp_states.iter().zip(own.iter()) {
                    seeds.push_within_capacity((s, c));
                }
            }
        }
        let place = |s: u32| {
            comp_states
                .binary_search(&s)
                .expect("the walk holds only the component's views")
        };
        // a graph some successors were pruned from says nothing of where a replay steps
        if complete && !has_alias && seeds.iter().all(|&(s, c)| c == own[place(s)]) {
            return Ok(());
        }
        // the fewest returns each (view, state) was reached with: as the walk goes breadth
        // first, a later way to it takes as many steps or more, so it goes further only with
        // fewer returns
        let mut fewest: HashMap<(u32, u32), usize> = HashMap::new();
        let mut queue: VecDeque<(u32, u32, usize, usize)> = VecDeque::new();
        let mut starts: Vec<u32> = seeds.iter().map(|&(s, _)| s).collect();
        starts.sort_unstable();
        starts.dedup();
        for start in starts {
            fewest.clear();
            queue.clear();
            // every seed at one start is walked at once, as a cycle counts its returns to
            // the start alone
            for &(s, c0) in seeds.iter().filter(|&&(s, _)| s == start) {
                self.meet(s, c0, property)?;
                if fewest.insert((s, c0), 0).is_none() {
                    queue.push_back((s, c0, 0, 0));
                }
            }
            while let Some((s, c, returns, steps)) = queue.pop_front() {
                let idx = place(s);
                let is_own = complete && c == own[idx];
                for &(t, all_own) in &adj[idx] {
                    let next = if is_own && all_own {
                        own[place(t)]
                    } else {
                        rp.first_of_view(c, t)?.ok_or_else(trap)?.1
                    };
                    let next_returns = returns + usize::from(t == start);
                    if next_returns >= bounds.returns || steps + 1 >= bounds.steps {
                        continue;
                    }
                    let best = fewest.entry((t, next)).or_insert(usize::MAX);
                    if next_returns < *best {
                        *best = next_returns;
                        self.meet(t, next, property)?;
                        queue.push_back((t, next, next_returns, steps + 1));
                    }
                }
            }
        }
        Ok(())
    }

    /// Counts state `c` at view `t` among the pairs met, refusing past the bound
    fn meet(&mut self, t: u32, c: u32, property: &str) -> R<()> {
        if self.met.insert((t, c)) && self.met.len() > MAX_VIEW_REPLAY_STATES {
            return Err(view_refusal(format!(
                ": {property} is violated in a component whose concrete replay explores over {MAX_VIEW_REPLAY_STATES} aliased states"
            )));
        }
        Ok(())
    }
}

/// The operator an action names: `Send` for the call `Send(p1, 0)`
fn op_name(action: &str) -> &str {
    action.split_once('(').map_or(action, |(op, _)| op)
}

/// The lasso through `stem` into `cycle` as TLC prints it and as the runner's JSON:
/// `{"stem": [state], "cycle": [state], "back_to": {"state", "action"}}`. Stuttering steps
/// (a state repeated) are dropped, as a temporal property cannot tell a behavior from one
/// with stuttering steps added or removed, so a cycle of one state stutters there forever.
/// Also the graph's states the lasso walks, stem first
fn render<'p>(
    m: &Machine<'p>,
    g: &Recorder<'p>,
    property: &str,
    mut stem: Vec<u32>,
    mut cycle: Vec<u32>,
) -> R<(Lasso, LassoStates, Vec<u32>)> {
    normalize_walk(&mut stem, &mut cycle);
    let all: Vec<u32> = stem.iter().chain(&cycle).copied().collect();
    let (lasso, states) = render_walk(m, property, &g.states, &all, stem.len(), |s, t| {
        g.edge_between(s, t).and_then(|e| g.labels[e].as_ref())
    })?;
    Ok((lasso, states, all))
}

pub(crate) fn normalize_walk(stem: &mut Vec<u32>, cycle: &mut Vec<u32>) {
    cycle.dedup();
    while cycle.len() > 1 && cycle[0] == cycle[cycle.len() - 1] {
        cycle.pop();
    }
    stem.dedup();
    if stem.last() == cycle.first() {
        stem.pop();
    }
}

/// Render a checked behavior using only its indexed states and action labels
pub(crate) fn render_walk<'a>(
    m: &Machine<'_>,
    property: &str,
    states: &[List<Value>],
    all: &[u32],
    stem: usize,
    lookup: impl Fn(u32, u32) -> Option<&'a Label>,
) -> R<(Lasso, LassoStates)> {
    let cycle = all.len() - stem;
    let label = |s, t| lookup(s, t).ok_or_else(|| Fault::unsupported("missing lasso action"));
    let mut text = format!(
        "Error: Temporal property {property} was violated.\n\nError: The following behavior constitutes a counter-example:\n\n"
    );
    let (mut stem_json, mut cycle_json) = (Vec::new(), Vec::new());
    for (i, &s) in all.iter().enumerate() {
        let l = (i > 0).then(|| label(all[i - 1], s)).transpose()?;
        let action = l.map_or("Initial predicate", |l| &*l.name);
        text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action)));
        let (shown, vars, tla) = show_state(m.prog, states[s as usize].iter().map(Some))?;
        text.push_str(&shown);
        text.push_str("\n\n");
        let mut step = json!({"state": i + 1, "vars": vars, "tla": tla, "action": action});
        if let Some(call) = l.and_then(|l| l.call()) {
            step["call"] = json!(call);
        }
        if i < stem {
            stem_json.push(step);
        } else {
            cycle_json.push(step);
        }
    }
    let behavior = lasso_behavior(
        all.iter().map(|&s| states[s as usize].clone()).collect(),
        stem,
        cycle,
    );
    let (first, last) = (stem + 1, all.len());
    let back_to = if cycle == 1 {
        // a one-state cycle repeats that state, which TLC prints as stuttering even when an
        // action of Next leaves it unchanged
        text.push_str(&format!("State {}: Stuttering\n", last + 1));
        json!({"state": last, "action": "Stuttering"})
    } else {
        let l = label(all[last - 1], all[stem])?;
        text.push_str(&format!(
            "Back to state {first}: <{}>\n\n",
            op_name(&l.name)
        ));
        let mut back = json!({"state": first, "action": &*l.name});
        if let Some(call) = l.call() {
            back["call"] = json!(call);
        }
        back
    };
    Ok((
        Lasso {
            stem: stem as u64,
            cycle: cycle as u64,
            text: text.trim_end().to_string(),
            json: json!({"stem": Json::Array(stem_json), "cycle": Json::Array(cycle_json), "back_to": back_to}),
        },
        behavior,
    ))
}

/// The lasso through `stem` into `cycle`, graph states of a graph of views, as TLC recovers
/// and prints it: its first state Init's first in the first stem view, each later one the first
/// successor of the state shown before it in the next view, and the cycle closing on the
/// first successor in its first state's view. Stuttering steps are dropped as [`render`]
/// drops them. Fails where a state shown has no successor in the next view
fn render_views(
    m: &Machine<'_>,
    rp: &dyn Replay,
    property: &str,
    mut stem: Vec<u32>,
    mut cycle: Vec<u32>,
) -> R<(Lasso, LassoStates)> {
    cycle.dedup();
    while cycle.len() > 1 && cycle[0] == cycle[cycle.len() - 1] {
        cycle.pop();
    }
    stem.dedup();
    if stem.last() == cycle.first() {
        stem.pop();
    }
    let all: Vec<u32> = stem.iter().chain(&cycle).copied().collect();
    let none = |i: usize, to: usize| {
        Fault::unsupported(format!(
            "no successor of lasso state {i} is in the view of state {to}"
        ))
    };
    let mut numbers: Vec<u32> = Vec::with_capacity(all.len());
    let mut shown: Vec<(List<Value>, Option<Label>)> = Vec::with_capacity(all.len());
    for (i, &s) in all.iter().enumerate() {
        if i == 0 {
            let n = rp.initial(s)?;
            numbers.push(n);
            shown.push((rp.state(n), None));
            continue;
        }
        let (label, t) = rp
            .first_of_view(numbers[i - 1], s)?
            .ok_or_else(|| none(i, i + 1))?;
        numbers.push(t);
        shown.push((rp.state(t), Some(label)));
    }
    let mut text = format!(
        "Error: Temporal property {property} was violated.\n\nError: The following behavior constitutes a counter-example:\n\n"
    );
    let (mut stem_json, mut cycle_json) = (Vec::new(), Vec::new());
    for (i, (st, l)) in shown.iter().enumerate() {
        let action = l.as_ref().map_or("Initial predicate", |l| &*l.name);
        text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action)));
        let (shown_text, vars, tla) = show_state(m.prog, st.iter().map(Some))?;
        text.push_str(&shown_text);
        text.push_str("\n\n");
        let mut step = json!({"state": i + 1, "vars": vars, "tla": tla, "action": action});
        if let Some(call) = l.as_ref().and_then(Label::call) {
            step["call"] = json!(call);
        }
        if i < stem.len() {
            stem_json.push(step);
        } else {
            cycle_json.push(step);
        }
    }
    let behavior = lasso_behavior(
        shown.iter().map(|(s, _)| s.clone()).collect(),
        stem.len(),
        cycle.len(),
    );
    let (first, last) = (stem.len() + 1, all.len());
    let back_to = if cycle.len() == 1 {
        // a one-state cycle repeats that state, which TLC prints as stuttering even when an
        // action of Next leaves it unchanged
        text.push_str(&format!("State {}: Stuttering\n", last + 1));
        json!({"state": last, "action": "Stuttering"})
    } else {
        let (l, _) = rp
            .first_of_view(numbers[last - 1], cycle[0])?
            .ok_or_else(|| none(last, first))?;
        text.push_str(&format!(
            "Back to state {first}: <{}>\n\n",
            op_name(&l.name)
        ));
        let mut back = json!({"state": first, "action": &*l.name});
        if let Some(call) = l.call() {
            back["call"] = json!(call);
        }
        back
    };
    Ok((
        Lasso {
            stem: stem.len() as u64,
            cycle: cycle.len() as u64,
            text: text.trim_end().to_string(),
            json: json!({"stem": Json::Array(stem_json), "cycle": Json::Array(cycle_json), "back_to": back_to}),
        },
        behavior,
    ))
}

/// The states of a lasso of `stem` states into a cycle of `cycle`, its last state stepping
/// back to the cycle's first, or to itself in a one-state cycle TLC shows as stuttering
fn lasso_behavior(states: Vec<List<Value>>, stem: usize, cycle: usize) -> LassoStates {
    let close = if cycle == 1 {
        LassoClose::Stutter
    } else {
        LassoClose::BackTo(stem)
    };
    LassoStates {
        states,
        stem,
        close,
    }
}
