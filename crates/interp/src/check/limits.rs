//! What a search may use, and what it reports while it runs

use std::num::NonZeroU64;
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
    /// What the options let it keep, past which it stops with [`Stop::Full`] or
    /// [`Stop::Memory`]
    pub room: Room,
}

/// The states and bytes the options let a search keep
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Room {
    pub slots: Option<Slots>,
    /// The most distinct states, as a compact set has entries
    pub compact: Option<NonZeroU64>,
    /// The most states found on one level, Init's included
    pub frontier: Option<NonZeroU64>,
    /// The resident memory the process may add from the moment the search begins
    pub growth: Option<u64>,
}

/// The distinct states `--slots` admits, and what it counts them over
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slots {
    /// The whole search
    Search(NonZeroU64),
    /// Those found on one level
    Level(NonZeroU64),
    /// Those found from one state
    Expansion(NonZeroU64),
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
