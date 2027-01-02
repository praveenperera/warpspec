//! What an evaluation is part of, which decides what TLC's run-state operators read: `Trace`,
//! `CounterExample` and `ToTrace` answer from the context their phase owner set, and refuse
//! where that phase gives them nothing to read, rather than invent a value
//!
//! The search and trace recovery keep their own state on the machine (levels, the search's
//! trace prefix, its seen states), so they run in [`Context::Running`], and in
//! [`Context::Label`] the ALIAS that labels a state's node in a DOT graph. Each other variant
//! is made only by [`crate::finalize`], from a request of the schedule
//! [`warpspec_abi::finalization`] owns, for one evaluation at a time

use std::cell::Cell;

use warpspec_abi::finalization::{Slots, Stat, Totals, TotalsUnavailable};

use crate::action::Label;
use crate::error::{Fault, R};
use crate::finalize::ClosingStep;
use crate::value::Value;

/// Which finalizer phase is running, for diagnostics and worker-slot ownership
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FinalizerRole {
    Alias,
    Postcondition,
}

impl FinalizerRole {
    /// How a refusal message names this finalizer phase
    pub(crate) const fn label(self) -> &'static str {
        match self {
            Self::Alias => "an ALIAS",
            Self::Postcondition => "a POSTCONDITION",
        }
    }

    /// How a worker-slot refusal names the finalizer that wrote a register
    pub(crate) const fn writer(self) -> &'static str {
        match self {
            Self::Alias => "the ALIAS",
            Self::Postcondition => "the POSTCONDITION",
        }
    }
}

/// The dynamic context of the evaluation in progress, apart from its lexical bindings
pub(crate) enum Context {
    /// Startup, Init, the search and trace recovery
    Running,
    /// The ALIAS on a state the search just kept, whose node in a DOT graph it labels
    Label(NodeLabel),
    /// The ALIAS on a state of a trace TLC prints, or of the counterexample its worker builds
    Alias(Frame),
    /// A POSTCONDITION once the search is done
    Postcondition(Final),
}

impl Context {
    /// Whether this is part of startup, Init, the search or trace recovery, whose registers,
    /// counters and levels are the machine's own
    pub(crate) const fn in_search(&self) -> bool {
        match self {
            Self::Running | Self::Label(_) => true,
            Self::Alias(_) | Self::Postcondition(_) => false,
        }
    }

    /// Which of TLC's per-worker register copies a finalizer's `TLCSet` writes, with its role
    pub(crate) const fn finalizer_slots(&self) -> Option<(Slots, FinalizerRole)> {
        match self {
            Self::Running | Self::Label(_) => None,
            Self::Alias(frame) => Some((frame.slots, FinalizerRole::Alias)),
            Self::Postcondition(last) => Some((last.slots, FinalizerRole::Postcondition)),
        }
    }

    /// The finished search's totals and the finalizer's role; none outside a finalizer
    pub(crate) const fn finalizer_totals(&self) -> Option<(Totals, FinalizerRole)> {
        match self {
            Self::Running | Self::Label(_) => None,
            Self::Alias(frame) => Some((frame.totals, FinalizerRole::Alias)),
            Self::Postcondition(last) => Some((last.totals, FinalizerRole::Postcondition)),
        }
    }

    /// The total `TLCGet(key)` reads inside a finalizer, with the finalizer's role; none
    /// outside a finalizer or for a key that names no direct `TLCGet` counter
    pub(crate) fn finalizer_total(
        &self,
        key: &str,
    ) -> Option<(Result<u64, TotalsUnavailable>, FinalizerRole)> {
        let (totals, role) = self.finalizer_totals()?;
        total_for(totals, key).map(|t| (t, role))
    }
}

/// The total `TLCGet(key)` reads from `totals`: none for a key that names no direct `TLCGet`
/// counter, `Err` where the search has no totals TLC would read
fn total_for(totals: Totals, key: &str) -> Option<Result<u64, TotalsUnavailable>> {
    Stat::of_key(key).map(|stat| totals.stat(stat))
}

/// What the ALIAS that labels a node reads of the search beside the state and the registers
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct NodeLabel {
    /// The state's level, 1 for an initial state
    pub(crate) level: u64,
    /// The running search's counters, none where a compiled search has ended already
    pub(crate) counts: Option<RunningCounts>,
}

/// What TLC's `TLCGet` counts where it writes the node of a state it just met: the state is
/// generated already, but neither on the queue nor in the trace whose depth is the diameter
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RunningCounts {
    pub(crate) generated: u64,
    pub(crate) queue: u64,
    pub(crate) diameter: u64,
}

impl RunningCounts {
    /// The counter `TLCGet(key)` reads, none for a key that names no other of them
    pub(crate) fn of_key(&self, key: &str) -> Option<u64> {
        match key {
            "generated" => Some(self.generated),
            "queue" => Some(self.queue),
            "diameter" => Some(self.diameter),
            _ => None,
        }
    }
}

/// What `Trace` reads in an ALIAS
pub(crate) enum TraceBinding {
    /// The records TLC's printer binds (`Tool.evalAlias` with a trace)
    Supplied(Vec<Value>),
    /// The records TLC's own lookup finds for the state (`TLCExt.getTrace`), or why that
    /// lookup is not TLC's to reproduce
    Lookup(Result<Vec<Value>, &'static str>),
    /// No records: TLC's liveness checker binds none on a safety-temporal violation's trace,
    /// where its own lookup reads past the states it holds
    Unbound,
}

/// The state an ALIAS is evaluated on, within the trace TLC shows. Its level and its
/// successor's are the machine's own levels while the ALIAS runs, so ENABLED and action
/// composition override them there as they do in the search
pub(crate) struct Frame {
    /// What `Trace` reads
    pub(crate) trace: TraceBinding,
    /// Whether TLC's own lookup for `Trace` raised, an error TLC's ALIAS evaluation catches
    pub(crate) lookup_raised: Cell<bool>,
    /// The finished search's totals as the thread running this ALIAS sees them
    pub(crate) totals: Totals,
    /// Which of TLC's per-worker register copies a `TLCSet` in this ALIAS writes
    pub(crate) slots: Slots,
}

/// What a POSTCONDITION reads of the finished search
#[derive(Clone)]
pub(crate) struct Final {
    pub(crate) counterexample: Counterexample,
    pub(crate) totals: Totals,
    /// Which of TLC's per-worker register copies a `TLCSet` in the POSTCONDITION writes,
    /// as the thread that runs it decides
    pub(crate) slots: Slots,
}

impl Final {
    /// The context of a POSTCONDITION run by the thread that `slots` names
    pub(crate) fn new(counterexample: Counterexample, totals: Totals, slots: Slots) -> Self {
        Self {
            counterexample,
            totals,
            slots,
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
    close: Option<ClosingStep>,
}

impl Behavior {
    /// The behavior through `states`, through the worker's ALIAS where TLC applies it, whose
    /// step into each state after the first `steps` names, `reported` where the worker that
    /// reads it is the one that reported the failure (TLC's `console`)
    pub(crate) fn new(states: Vec<Value>, steps: Vec<Option<Label>>, reported: bool) -> R<Self> {
        if states.is_empty() || steps.len() + 1 != states.len() {
            return Err(Fault::Internal(format!(
                "a counterexample of {} states with {} steps",
                states.len(),
                steps.len()
            )));
        }
        Ok(Self {
            states,
            steps,
            reported,
            close: None,
        })
    }

    /// The same behavior going on as `close` says, where it is a lasso
    pub(crate) fn closing(self, close: Option<ClosingStep>) -> Self {
        Self { close, ..self }
    }

    /// How a lasso goes on from its last state
    pub(crate) fn close(&self) -> Option<&ClosingStep> {
        self.close.as_ref()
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
    /// A safety-temporal violation's trace, which TLC's liveness checker records under the
    /// ALIAS with action records the interpreter does not keep
    SafetyPrefix,
    /// The worker's ALIAS raised on a state, where TLC keeps an `_ALIASEvalError` record
    /// the interpreter does not build
    Unreadable,
}
