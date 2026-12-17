//! What an evaluation is part of, which decides what TLC's run-state operators read: `Trace`,
//! `CounterExample` and `ToTrace` answer from the context their phase owner set, and refuse
//! where that phase gives them nothing to read, rather than invent a value
//!
//! The search and trace recovery keep their own state on the machine (levels, the search's
//! trace prefix, its seen states), so they run in [`Context::Running`]. Each other variant is
//! made only by its owner in [`crate::finalize`], for one evaluation at a time

use crate::value::Value;

/// The dynamic context of the evaluation in progress, apart from its lexical bindings
pub(crate) enum Context {
    /// Startup, Init, the search and trace recovery
    Running,
    /// The ALIAS on a state of a trace TLC prints
    DisplayAlias(Frame),
    /// The ALIAS on a state of the counterexample a POSTCONDITION reads, which TLC evaluates in
    /// a pass of its own once the trace is printed
    WitnessAlias(Frame),
    /// A POSTCONDITION once the search is done
    Postcondition(Final),
}

/// The state an ALIAS is evaluated on, within the trace TLC shows
pub(crate) struct Frame {
    /// The trace's records up to that state, that state's last, which `Trace` reads
    pub(crate) prefix: Vec<Value>,
    /// The state's level, which `TLCGet("level")` reads
    pub(crate) level: u64,
    /// The level of the state TLC pairs it with as its successor, which `TLCGet("level")'`
    /// reads: the next state's, the state's own at a trace's end, or the level of the state
    /// a lasso goes back to
    pub(crate) successor_level: u64,
}

/// What a POSTCONDITION reads of the finished search
#[derive(Clone)]
pub(crate) struct Final {
    pub(crate) counterexample: Counterexample,
    pub(crate) totals: Totals,
}

/// The search's totals as TLC's `TLCGet` reads them once it is done
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Totals {
    pub(crate) generated: u64,
    pub(crate) distinct: u64,
    pub(crate) queue: u64,
    pub(crate) diameter: u64,
}

impl Final {
    /// The total `TLCGet(key)` reads, none for a key that names no total
    pub(crate) fn total(&self, key: &str) -> Option<u64> {
        match key {
            "generated" => Some(self.totals.generated),
            "distinct" => Some(self.totals.distinct),
            "queue" => Some(self.totals.queue),
            "diameter" => Some(self.totals.diameter),
            _ => None,
        }
    }
}

/// What TLC's `CounterExample` holds for a POSTCONDITION
#[derive(Clone)]
pub(crate) enum Counterexample {
    /// The search found no failure, so TLC's counterexample is empty
    Empty,
    /// The states of the trace to the failure, as TLC's counterexample records them: through
    /// the ALIAS where TLC applies it
    States(Vec<Value>),
}
