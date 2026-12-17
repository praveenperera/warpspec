//! What an evaluation is part of, which decides what TLC's run-state operators read: `Trace`,
//! `CounterExample` and `ToTrace` answer from the context their phase owner set, and refuse
//! where that phase gives them nothing to read, rather than invent a value
//!
//! The search and trace recovery keep their own state on the machine (levels, the search's
//! trace prefix, its seen states), so they run in [`Context::Running`]. Each other variant is
//! made only by [`crate::finalize`], from a request of the schedule
//! [`warpspec_abi::finalization`] owns, for one evaluation at a time

use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use std::rc::Rc;

use warpspec_abi::finalization::{Slots, Totals, TotalsUnavailable};

use crate::action::Label;
use crate::error::{Fault, R};
use crate::eval::Register;
use crate::value::Value;

/// The dynamic context of the evaluation in progress, apart from its lexical bindings
pub(crate) enum Context {
    /// Startup, Init, the search and trace recovery
    Running,
    /// The ALIAS on a state of a trace TLC prints, or of the counterexample its worker builds
    Alias(Frame),
    /// A POSTCONDITION once the search is done
    Postcondition(Final),
}

/// What `Trace` reads in an ALIAS
pub(crate) enum TraceBinding {
    /// The records TLC's printer binds (`Tool.evalAlias` with a trace)
    Supplied(Vec<Value>),
    /// The records TLC's own lookup finds for the state (`TLCExt.getTrace`), or why that
    /// lookup is not TLC's to reproduce
    Lookup(Result<Vec<Value>, &'static str>),
}

/// The state an ALIAS is evaluated on, within the trace TLC shows. Its level and its
/// successor's are the machine's own levels while the ALIAS runs, so ENABLED and action
/// composition override them there as they do in the search
pub(crate) struct Frame {
    /// What `Trace` reads
    pub(crate) trace: TraceBinding,
    /// Whether TLC's own lookup for `Trace` raised, an error TLC's ALIAS evaluation catches
    pub(crate) lookup_raised: Cell<bool>,
}

/// What a POSTCONDITION reads of the finished search
#[derive(Clone)]
pub(crate) struct Final {
    pub(crate) counterexample: Counterexample,
    pub(crate) totals: Totals,
    /// Which of TLC's per-worker register copies a `TLCSet` in the POSTCONDITION writes,
    /// as the thread that runs it decides
    pub(crate) slots: Slots,
    /// The named registers a POSTCONDITION wrote on only the copy of the worker that
    /// failed, shared by every POSTCONDITION of the schedule
    pub(crate) caller_only: Rc<RefCell<HashSet<Register>>>,
}

impl Final {
    /// The context of a POSTCONDITION run by the thread that `slots` names
    pub(crate) fn new(counterexample: Counterexample, totals: Totals, slots: Slots) -> Self {
        Self {
            counterexample,
            totals,
            slots,
            caller_only: Rc::default(),
        }
    }

    /// The total `TLCGet(key)` reads: none for a key that names no total, `Err` where the
    /// search has no totals TLC would read
    pub(crate) fn total(&self, key: &str) -> Option<Result<u64, TotalsUnavailable>> {
        let read = |f: fn(&warpspec_abi::finalization::ExactTotals) -> u64| {
            Some(self.totals.exact().map(f))
        };
        match key {
            "generated" => read(|t| t.generated()),
            "distinct" => read(|t| t.distinct()),
            "queue" => read(|t| t.queue()),
            "diameter" => read(|t| t.diameter()),
            _ => None,
        }
    }
}

/// The states of a finite counterexample, each step's action and whether TLC's printer
/// reported the trace, which TLC's `CounterExample` records
#[derive(Clone)]
pub(crate) struct Behavior {
    states: Vec<Value>,
    steps: Vec<Option<Label>>,
    reported: bool,
}

impl Behavior {
    /// The behavior through `states`, through the worker's ALIAS where TLC applies it, whose
    /// step into each state after the first `steps` names, `reported` where the worker that
    /// reads it is the one that reported the failure (TLC's `console`)
    pub(crate) fn new(states: Vec<Value>, steps: Vec<Option<Label>>, reported: bool) -> R<Self> {
        if states.is_empty() || steps.len() + 1 != states.len() {
            return Err(Fault::unsupported(format!(
                "a counterexample of {} states with {} steps",
                states.len(),
                steps.len()
            )));
        }
        Ok(Self {
            states,
            steps,
            reported,
        })
    }

    /// Its states, the first first
    pub(crate) fn states(&self) -> &[Value] {
        &self.states
    }

    /// The action into each state after the first, where the search knows it
    pub(crate) fn steps(&self) -> &[Option<Label>] {
        &self.steps
    }

    /// Whether the worker that reads it reported the failure itself
    pub(crate) fn reported(&self) -> bool {
        self.reported
    }
}

/// What TLC's `CounterExample` holds for a POSTCONDITION
#[derive(Clone)]
pub(crate) enum Counterexample {
    /// The search found no failure, so TLC's counterexample is empty
    Empty,
    /// The trace to the failure, as TLC's counterexample records it
    States(Behavior),
    /// A temporal property's lasso, whose action records the interpreter does not keep
    Lasso,
    /// The worker's ALIAS raised on a state, where TLC keeps an `_ALIASEvalError` record
    /// the interpreter does not build
    Unreadable,
}
