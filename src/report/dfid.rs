//! Report the depth bound separately from the deepest state reached
use super::{Output, answer::Resolved};
use serde_json::{Value, json};
use std::num::NonZeroU32;
use warpspec_abi::check_order::CheckMode;
use warpspec_abi::trace_recovery::EvalErrorSite;
use warpspec_interp::{LiveEffects, ReadyRun, Stats};

#[derive(Clone, Copy)]
pub(crate) struct Dfid {
    bound: NonZeroU32,
    deadlock: bool,
    init_only: bool,
}

impl Output {
    pub(super) fn check_mode(&self) -> CheckMode {
        if self.continued.is_some() {
            CheckMode::Continue
        } else if self.dfid.is_some() {
            CheckMode::Dfid
        } else {
            CheckMode::Bfs
        }
    }
}

impl Dfid {
    pub(crate) fn new(bound: NonZeroU32, ready: &ReadyRun<'_, LiveEffects>) -> Self {
        Self {
            bound,
            deadlock: ready.checks_deadlock(),
            init_only: !ready.has_actions(),
        }
    }

    // TLC returns immediately with no actions. Otherwise even an empty initial
    // queue enters level two, and success is announced on the following iteration
    pub(super) fn tlc_completed(self, stats: &Stats) -> bool {
        self.init_only || self.another_iteration(stats.depth.max(1))
    }

    // expanding a parent at depth d takes iteration d + 1
    fn another_iteration(self, parent_depth: u64) -> bool {
        parent_depth.saturating_add(1) < u64::from(self.bound.get())
    }

    // the next iteration diagnoses the failing parent, not the deepest state discovered
    pub(super) fn can_diagnose(self, site: EvalErrorSite, trace_states: u64) -> bool {
        let parent = match site {
            EvalErrorSite::InitialState => return true,
            EvalErrorSite::SuccessorUnassigned(_) => return false,
            EvalErrorSite::Expansion(..) => trace_states,
            EvalErrorSite::SuccessorConstraint(_) | EvalErrorSite::SuccessorCheck(_) => {
                trace_states.saturating_sub(1)
            }
        };
        self.another_iteration(parent)
    }

    // only the iteration after the last discovery proves exhaustion
    fn complete(self, stats: &Stats) -> bool {
        stats.depth < u64::from(self.bound.get())
    }

    pub(super) fn json(self, resolved: &Resolved<'_>, stats: &Stats) -> Value {
        json!({"max_depth":self.bound, "complete":resolved.code == 0 && self.complete(stats), "deadlock":self.deadlock})
    }

    pub(super) fn totals(self, resolved: &Resolved<'_>, stats: &Stats) {
        let passed = resolved.code == 0;
        let complete = passed && self.complete(stats);
        if complete {
            println!("Model checking completed. No error has been found.");
        } else if passed {
            let bound = self.bound.get();
            let caveat = if self.deadlock {
                format!(" (a deadlock only in their first {})", bound - 1)
            } else {
                String::new()
            };
            println!(
                "No error has been found in behaviors of up to {bound} states{caveat}; deeper states were not explored."
            );
        }
        println!(
            "{} states generated, {} distinct states found.",
            stats.generated, stats.distinct
        );
        if complete {
            println!(
                "The depth of the complete state graph search is {}.",
                stats.depth
            );
        }
    }
}
