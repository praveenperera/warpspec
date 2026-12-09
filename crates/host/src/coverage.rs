//! Per-action coverage, as TLC's `-coverage` reports it: how many states each action
//! generated and how many of those were new distinct states
//!
//! TLC lists one line per action definition, so the slots of `PassToken(1)` and
//! `PassToken(2)` count together as `PassToken`. Two limits follow from what a generated
//! model reports: TLC lists each disjunct of an action's body apart, by source location,
//! where this sums them under the action's name, and TLC counts a successor the
//! CONSTRAINT prunes under the action that generated it, where `trace::successors` never
//! shows such a successor, so they are counted once for the whole run instead. An action
//! the generator finds can never be taken has no slot, so it has no row here; the CLI lists
//! it at 0:0 from the generator's list of Next's actions, as TLC does

use serde_json::{Value, json};

use crate::generated::Spec;

/// One row of the coverage table
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionCount {
    pub action: &'static str,
    /// Successors the action generated that the CONSTRAINT kept, each as many times as TLC
    /// generates it
    pub generated: u64,
    /// Of those, the ones that were new distinct states when the search met them
    pub distinct: u64,
}

/// The counts of one run, kept per slot while it runs and summed per action at the end
pub struct Coverage {
    /// The action of each slot, an index into `actions`
    action_of: Vec<usize>,
    actions: Vec<&'static str>,
    init: ActionCount,
    /// (generated, distinct) per action
    counts: Vec<(u64, u64)>,
    /// Successors Next generated that the CONSTRAINT pruned, which no action is credited with
    pruned: u64,
}

/// The action an instance's slot belongs to: `PassToken(1)` is `PassToken`
fn base(name: &'static str) -> &'static str {
    name.split_once('(').map_or(name, |(b, _)| b)
}

impl Coverage {
    pub fn new<P: Spec>() -> Self {
        let mut actions: Vec<&'static str> = Vec::new();
        let action_of = P::meta()
            .slot_names
            .iter()
            .map(|n| {
                let b = base(n);
                actions.iter().position(|a| *a == b).unwrap_or_else(|| {
                    actions.push(b);
                    actions.len() - 1
                })
            })
            .collect();
        let counts = vec![(0, 0); actions.len()];
        Self {
            action_of,
            actions,
            init: ActionCount {
                action: "Init",
                generated: 0,
                distinct: 0,
            },
            counts,
            pruned: 0,
        }
    }

    /// Init generated `generated` states, `distinct` of them new
    pub fn init(&mut self, generated: u64, distinct: u64) {
        self.init.generated += generated;
        self.init.distinct += distinct;
    }

    /// Slot `slot` generated one successor `mult` times; `new` when it was a new state
    pub fn step(&mut self, slot: u32, mult: u32, new: bool) {
        let c = &mut self.counts[self.action_of[slot as usize]];
        c.0 += u64::from(mult);
        c.1 += u64::from(new);
    }

    /// Next generated `n` successors the CONSTRAINT pruned
    pub fn pruned(&mut self, n: u64) {
        self.pruned += n;
    }

    /// Init, then every action in the order Next first names it, those that generated
    /// nothing included
    pub fn rows(&self) -> Vec<ActionCount> {
        let mut rows = vec![self.init.clone()];
        rows.extend(self.actions.iter().zip(&self.counts).map(
            |(&action, &(generated, distinct))| ActionCount {
                action,
                generated,
                distinct,
            },
        ));
        rows
    }

    /// The runner's `coverage` object
    pub fn json(&self) -> Value {
        let actions: Vec<Value> = self
            .rows()
            .iter()
            .map(|r| json!({"action": r.action, "distinct": r.distinct, "generated": r.generated}))
            .collect();
        json!({"actions": actions, "constraint_pruned": self.pruned})
    }
}
