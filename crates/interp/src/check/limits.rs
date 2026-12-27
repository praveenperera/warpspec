//! What a search may use, and what it reports while it runs

use std::time::Duration;

use crate::memory::MemoryLimit;
use crate::value::Cancel;

/// When the interpreter gives a search up for the compiled pipeline
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Limits {
    /// The most distinct states it keeps
    pub max_distinct: Option<u64>,
    /// The longest it searches
    pub max_elapsed: Option<Duration>,
    /// What gives it up from another thread
    pub cancel: Option<Cancel>,
    /// The memory it may hold, past which it stops with [`Stop::Memory`]
    pub memory: MemoryLimit,
}

impl Limits {
    /// Why a search that ran out of time stopped: given up, or past its time limit
    pub(crate) fn passed(&self) -> String {
        if self.cancel.as_ref().is_some_and(Cancel::cancelled) {
            "given up by its caller".to_string()
        } else {
            format!(
                "longer than {} ms",
                self.max_elapsed.unwrap_or_default().as_millis()
            )
        }
    }
}

/// Observations from the coordinator, excluding uncommitted worker results and replays
pub struct Progress {
    /// Current level, zero while computing initial states. Under iterative deepening, the
    /// length in states of the behaviors an iteration that starts explores
    pub depth: u64,
    /// All states generated, including repeats
    pub generated: u64,
    /// States retained
    pub distinct: u64,
    /// States left to expand
    pub queue: u64,
    /// Workers used for this level
    pub workers: u32,
}
