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
//! replay of the selected counterexample can fail, the check is declined

mod ahead;
mod formula;
mod graph;
mod labels;
mod numbered;
mod order;
mod product;
mod shift;

pub(crate) use ahead::{ReadAhead, ReadPlan, Reader, StepRow};
#[cfg(test)]
pub(crate) use graph::eval_state_raw;
pub(crate) use graph::{AtomFault, Expansion, Regenerate};

use serde_json::{Value as Json, json};

use crate::action::Label;
use crate::check::{Lasso, PrintPhase, Violated};
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::finalize::{
    self, Finalized, Finalizers, LassoStates, LivenessRecovery, RecoveredWalk, TraceSteps,
    Unreplayed, liveness_postconditions,
};
use crate::list::List;
use crate::render::show_state;
use crate::value::Value;
use warpspec_abi::check_order::CycleSearch;
use warpspec_abi::finalization::{self as fin, CheckEnd, LassoClose, SearchCounts};

pub(crate) use formula::{Atom, Plan, PlanError};
pub(crate) use graph::{Nodes, Recorder, settled};
pub(crate) use numbered::{NumberedWalk, Regenerated, RowEnd};
pub(crate) use shift::Growth;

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

/// Records the PROPERTIES `named` for the violation found by the check of `property`, and
/// gives the one name its report carries
pub(crate) fn record_named(m: &Machine<'_>, property: &str, named: Option<Violated>) -> String {
    let primary = match &named {
        Some(named) => named.primary(property),
        None => property.to_owned(),
    };
    m.output.messages.borrow_mut().violated = named.map(Box::new);
    primary
}

/// [`record_named`] for the violation `lasso` shows, whose header names them too
pub(crate) fn name_lasso(
    m: &Machine<'_>,
    property: &str,
    lasso: &mut Lasso,
    named: Option<Violated>,
) -> String {
    if let Some(named) = &named
        && let Some((_, rest)) = lasso.text.split_once('\n')
    {
        lasso.text = format!("Error: {}\n{rest}", Violated::message(&named.names));
    }
    record_named(m, property, named)
}

impl Violation {
    /// Whether [`Self::print`] runs Init and Next again as TLC's recovery does
    pub(crate) fn replays(&self) -> bool {
        self.walk.is_some()
    }

    /// TLC's liveness printer over the lasso: its recovery through `replay` where the graph
    /// `g` keeps TLC's schedule, the ALIAS rows and the POSTCONDITIONs of `finalizers` with
    /// the search's `counts`, all in TLC's order. Nothing is finalized with no `finalizers`
    pub(crate) fn print<'p>(
        &mut self,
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
            actions,
            ..
        } = &self.states;
        let postconditions = liveness_postconditions(finalizers, CheckEnd::LivenessViolated);
        let lasso = fin::Lasso::new(*stem, states.len(), *close, postconditions)
            .ok_or_else(|| Fault::unsupported("a lasso TLC's liveness printer cannot show"))?;
        let closing = self.states.closing();
        let steps = TraceSteps {
            actions,
            reported: true,
            close: Some(&closing),
        };
        let mut walked = (self.walk.as_ref()).map(|w| WalkReplay::lasso(m, g, replay, w, *stem));
        let recovery: &mut dyn LivenessRecovery = match &mut walked {
            Some(walked) => walked,
            None => &mut Unreplayed,
        };
        let finalized = match finalizers {
            Some(f) => f
                .print_liveness(m, lasso, (states, steps), counts, recovery)
                .map(Some),
            None => m
                .output
                .prints
                .within(PrintPhase::Recovery, || {
                    finalize::recover_liveness(lasso, states, recovery)
                })
                .map(|()| None),
        }?;
        if let Some(walked) = walked {
            self.property = name_lasso(m, &self.property, &mut self.lasso, walked.named);
        }
        Ok(finalized)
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
    named: Option<Violated>,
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
            named: None,
        }
    }

    /// Over the finite trace `walk` to a state that violates a safety part of a temporal
    /// property. Naming the property evaluates nothing the check can observe, as the check
    /// refuses a property that reaches a runtime operator there, so its caller names it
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
            named: None,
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
            (Some(stem), false) => {
                self.named = self.g.replay_properties(self.m, self.walk, stem)?;
                Ok(())
            }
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

/// [`check`] over the graph a finished breadth-first search recorded, or None where the run
/// searches for no cycle. The search itself evaluated every predicate and checked every step
pub(crate) fn check_finished<'p>(
    m: &Machine<'p>,
    g: &Recorder<'p>,
    replay: Option<&dyn Replay>,
    exec: &crate::uses::ExecutionPlan,
) -> R<Option<Violation>> {
    match m.prog.cycle_search {
        CycleSearch::Run => check(m, g, replay, Recovery::Rerun(exec)),
        // the search passed the safety parts on the states it kept for the merged ones
        CycleSearch::Skip if g.view() && g.plan.has_safety_part() => agrees(g).map(|()| None),
        CycleSearch::Skip => Ok(None),
    }
}

/// Requires the merged states of a graph that passes to agree on the temporal predicates
fn agrees(g: &Recorder<'_>) -> R<()> {
    let pass = g.agreement.require_pass();
    pass.map_err(|why| product::view_refusal(format!(": {why}")))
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
        let walked = !g.view() && g.plan.replay.is_some() && replay.is_some();
        if let Recovery::Rerun(exec) = recovery
            && !walked
        {
            exec.unwalked_recovery()
                .map_err(|r| Fault::unsupported(r.to_string()))?;
        }
        let (mut lasso, states, walk) = match (g.view(), replay) {
            (false, _) => {
                let (stem, cycle) = (out.stem, out.cycle);
                let (lasso, states, all) = render(m, g, property, stem, cycle)?;
                (lasso, states, walked.then_some(all))
            }
            // the replay checks are bounded by the states they may meet rather than by the
            // time limit, which would hand a check whose search is done to the compiled
            // pipeline only to make the same checks there after its compile
            (true, Some(rp)) => {
                let (lasso, states) =
                    m.untimed(|| render_views(m, g, rp, property, out.stem, out.cycle))?;
                (lasso, states, None)
            }
            (true, None) => unreachable!("a graph of views is checked with TLC's replay"),
        };
        m.output.messages.borrow_mut().warn_stuttering =
            lasso.cycle == 1 && !m.prog.has_specification && c.warns_on_stutter;
        let property = match (&walk, recovery) {
            (None, Recovery::Rerun(_)) => {
                let named = plan.attribute_if_known(m, &states.states, states.stem)?;
                name_lasso(m, property, &mut lasso, named)
            }
            (Some(_), _) | (None, Recovery::Own) => property.clone(),
        };
        return Ok(Some(Violation {
            property,
            lasso,
            states,
            walk,
        }));
    }
    agrees(g)?;
    Ok(None)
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
    let back = cycle[0];
    normalize_walk(&mut stem, &mut cycle, back);
    let all: Vec<u32> = stem.iter().chain(&cycle).copied().collect();
    let label = |s, t| g.edge_between(s, t).and_then(|e| g.labels.get(e));
    let (lasso, states) = render_walk(m, property, &g.states, &all, stem.len(), back, label)?;
    Ok((lasso, states, all))
}

pub(crate) use warpspec_tableau::product::normalize_walk;

/// Render a checked behavior using only its indexed states and action labels. Its last step
/// reaches `back`, the state the cycle starts at or, under a VIEW, one the cycle goes on from
/// alike
pub(crate) fn render_walk<'a>(
    m: &Machine<'_>,
    property: &str,
    states: &[List<Value>],
    all: &[u32],
    stem: usize,
    back: u32,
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
        let (shown, vars, tla) =
            show_state(m.prog, m.budget(), states[s as usize].iter().map(Some))?;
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
    let (first, last) = (stem + 1, all.len());
    let back = (cycle != 1)
        .then(|| label(all[last - 1], back))
        .transpose()?;
    let behavior = lasso_behavior(
        all.iter().map(|&s| states[s as usize].clone()).collect(),
        all.windows(2)
            .map(|w| lookup(w[0], w[1]).cloned())
            .collect(),
        back.cloned(),
        stem,
        cycle,
    );
    let back_to = if let Some(l) = back {
        text.push_str(&format!(
            "Back to state {first}: <{}>\n\n",
            op_name(&l.name)
        ));
        let mut back = json!({"state": first, "action": &*l.name});
        if let Some(call) = l.call() {
            back["call"] = json!(call);
        }
        back
    } else {
        // a one-state cycle repeats that state, which TLC prints as stuttering even when an
        // action of Next leaves it unchanged
        text.push_str(&format!("State {}: Stuttering\n", last + 1));
        json!({"state": last, "action": "Stuttering"})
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

/// The refusal of a cycle of views whose trips met no state every later trip goes alike from
pub(crate) fn never_closed() -> Fault {
    product::view_refusal(": no concrete cycle closed in 64 trips")
}

/// Replay the selected view walk until a concrete cycle closes, or until a trip ends in a state
/// from which it can go on for ever ([`shift`])
fn render_views<'p>(
    m: &Machine<'p>,
    g: &Recorder<'p>,
    rp: &dyn Replay,
    property: &str,
    mut stem: Vec<u32>,
    mut cycle: Vec<u32>,
) -> R<(Lasso, LassoStates)> {
    let back = cycle[0];
    normalize_walk(&mut stem, &mut cycle, back);
    let initial = rp.initial(stem.first().copied().unwrap_or(cycle[0]))?;
    let growth = Growth::new(m, &g.plan);
    let witness = warpspec_tableau::product::replay_view(
        &stem,
        &cycle,
        initial,
        |&s, &t| s == t || growth.repeats(&rp.state(s), &rp.state(t)),
        |&s, to| {
            rp.first_of_view(s, to)?.ok_or_else(|| {
                product::view_refusal(": replay has no concrete successor in the next view")
            })
        },
        |from, to, &s, &t| g.check_view_step(m, from, to, &rp.state(s), &rp.state(t)),
        never_closed,
    )
    .map_err(|walk| walk.why)?;
    let shown: Vec<_> = witness
        .path
        .into_iter()
        .map(|(n, label)| (rp.state(n), label))
        .collect();
    let stem_len = witness.first;
    let cycle_len = shown.len() - stem_len;
    let mut text = format!(
        "Error: Temporal property {property} was violated.\n\nError: The following behavior constitutes a counter-example:\n\n"
    );
    let (mut stem_json, mut cycle_json) = (Vec::new(), Vec::new());
    for (i, (st, l)) in shown.iter().enumerate() {
        let action = l.as_ref().map_or("Initial predicate", |l| &*l.name);
        text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action)));
        let (shown_text, vars, tla) = show_state(m.prog, m.budget(), st.iter().map(Some))?;
        text.push_str(&shown_text);
        text.push_str("\n\n");
        let mut step = json!({"state": i + 1, "vars": vars, "tla": tla, "action": action});
        if let Some(call) = l.as_ref().and_then(Label::call) {
            step["call"] = json!(call);
        }
        if i < stem_len {
            stem_json.push(step);
        } else {
            cycle_json.push(step);
        }
    }
    let behavior = lasso_behavior(
        shown.iter().map(|(s, _)| s.clone()).collect(),
        shown.iter().skip(1).map(|(_, l)| l.clone()).collect(),
        witness.back.clone(),
        stem_len,
        cycle_len,
    );
    let (first, last) = (stem_len + 1, shown.len());
    let back_to = if let Some(l) = witness.back {
        text.push_str(&format!(
            "Back to state {first}: <{}>\n\n",
            op_name(&l.name)
        ));
        let mut back = json!({"state": first, "action": &*l.name});
        if let Some(call) = l.call() {
            back["call"] = json!(call);
        }
        back
    } else {
        text.push_str(&format!("State {}: Stuttering\n", last + 1));
        json!({"state": last, "action": "Stuttering"})
    };
    Ok((
        Lasso {
            stem: stem_len as u64,
            cycle: cycle_len as u64,
            text: text.trim_end().to_string(),
            json: json!({"stem": Json::Array(stem_json), "cycle": Json::Array(cycle_json), "back_to": back_to}),
        },
        behavior,
    ))
}

/// The states of a lasso of `stem` states into a cycle of `cycle`, its last state stepping
/// back to the cycle's first, or to itself in a one-state cycle TLC shows as stuttering
fn lasso_behavior(
    states: Vec<List<Value>>,
    actions: Vec<Option<Label>>,
    back: Option<Label>,
    stem: usize,
    cycle: usize,
) -> LassoStates {
    let close = if cycle == 1 {
        LassoClose::Stutter
    } else {
        LassoClose::BackTo(stem)
    };
    LassoStates {
        states,
        stem,
        close,
        actions,
        back,
    }
}
