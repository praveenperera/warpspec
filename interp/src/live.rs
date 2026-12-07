//! Liveness: the temporal PROPERTIES and the SPECIFICATION's fairness, checked over the state
//! graph the search records, as the compiled pipeline checks them
//!
//! `formula` reads each temporal conjunct as the generator reads it, into checks with a
//! tableau each; `graph` records the graph and evaluates the atoms as the search runs; and
//! `product` searches each check's product with the graph for a fair accepting cycle, in the
//! compiled pipeline's order, so the first check that fails and its lasso are the compiled
//! pipeline's. What either would refuse, or would answer otherwise than TLC, is declined

mod formula;
mod graph;
mod product;

use serde_json::{Value as Json, json};

use crate::check::{Lasso, show_state};
use crate::error::R;
use crate::eval::Machine;

pub(crate) use formula::Plan;
pub(crate) use graph::Recorder;

/// The first check that fails over the graph `g` records, with its PROPERTY and lasso, or
/// None when every check holds
pub(crate) fn check(m: &Machine<'_>, g: &Recorder<'_>) -> R<Option<(String, Lasso)>> {
    let plan = &g.plan;
    for (property, t) in &plan.checks {
        if let Some((stem, cycle)) = product::check(m, g, t, &plan.fair)? {
            let lasso = render(m, g, property, stem, cycle);
            return Ok(Some((property.clone(), lasso)));
        }
    }
    Ok(None)
}

/// The operator an action names: `Send` for the call `Send(p1, 0)`
fn op_name(action: &str) -> &str {
    action.split_once('(').map_or(action, |(op, _)| op)
}

/// The lasso through `stem` into `cycle` as TLC prints it and as the runner's JSON:
/// `{"stem": [state], "cycle": [state], "back_to": {"state", "action"}}`. Stuttering steps
/// (a state repeated) are dropped, as a temporal property cannot tell a behavior from one
/// with stuttering steps added or removed, so a cycle of one state stutters there forever
fn render(
    m: &Machine<'_>,
    g: &Recorder<'_>,
    property: &str,
    mut stem: Vec<u32>,
    mut cycle: Vec<u32>,
) -> Lasso {
    cycle.dedup();
    while cycle.len() > 1 && cycle[0] == cycle[cycle.len() - 1] {
        cycle.pop();
    }
    stem.dedup();
    if stem.last() == cycle.first() {
        stem.pop();
    }
    let label = |s: u32, t: u32| {
        g.edge_between(s, t)
            .and_then(|e| g.labels[e].as_ref())
            .expect("each step of a lasso is an edge Next generated")
    };
    let mut text = format!(
        "Error: Temporal property {property} was violated.\n\nError: The following behavior constitutes a counter-example:\n\n"
    );
    let all: Vec<u32> = stem.iter().chain(&cycle).copied().collect();
    let (mut stem_json, mut cycle_json) = (Vec::new(), Vec::new());
    for (i, &s) in all.iter().enumerate() {
        let l = (i > 0).then(|| label(all[i - 1], s));
        let action = l.map_or("Initial predicate", |l| &*l.name);
        text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action)));
        let (shown, vars, tla) = show_state(m.prog, g.states[s as usize].iter().map(Some));
        text.push_str(&shown);
        text.push_str("\n\n");
        let mut step = json!({"state": i + 1, "vars": vars, "tla": tla, "action": action});
        if let Some(call) = l.and_then(|l| l.call()) {
            step["call"] = json!(call);
        }
        if i < stem.len() {
            stem_json.push(step);
        } else {
            cycle_json.push(step);
        }
    }
    let (first, last) = (stem.len() + 1, all.len());
    let back_to = if cycle.len() == 1 {
        // a one-state cycle repeats that state, which TLC prints as stuttering even when an
        // action of Next leaves it unchanged
        text.push_str(&format!("State {}: Stuttering\n", last + 1));
        json!({"state": last, "action": "Stuttering"})
    } else {
        let l = label(all[last - 1], cycle[0]);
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
    Lasso {
        stem: stem.len() as u64,
        cycle: cycle.len() as u64,
        text: text.trim_end().to_string(),
        json: json!({"stem": Json::Array(stem_json), "cycle": Json::Array(cycle_json), "back_to": back_to}),
    }
}
