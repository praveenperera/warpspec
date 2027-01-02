//! Search accounting before model replay. No snapshot here grants finalizer access.
//!
//! Only original search work counts. TLC can reset the Init count while retaining
//! fingerprints, add discoveries from a temporary worker without counting its
//! generations, or charge diagnostic vectors to DFID. Those mixtures describe no
//! single search. A completed batch counts once, even if a check stops in its prefix.
use core::num::NonZeroU64;
#[cfg(feature = "wire")]
use serde::{Deserialize, Serialize};

/// Point at which the engine measured work
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "wire",
    derive(Serialize, Deserialize),
    serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )
)]
pub enum Progress {
    /// No work
    BeforeInit,
    /// Streaming Init
    InitPrefix(InitPrefix),
    /// Whole Init
    InitBatch(InitBatch),
    /// Start of a level
    BfsFrontier(BfsFrontier),
    /// Depth-limited progress
    DfidIteration(DfidIteration),
    /// After a dequeue
    WorkerStop(WorkerStop),
    /// No measurement
    Unavailable,
}
/// When Init stopped enumerating
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "wire",
    derive(Serialize, Deserialize),
    serde(
        deny_unknown_fields,
        tag = "kind",
        content = "data",
        rename_all = "snake_case"
    )
)]
pub enum InitTail {
    /// No unchecked states
    Immediate,
    /// Completed vector suffix
    Batch { remaining: u64 },
}

/// Streamed Init emissions up to the first fatal error
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "wire",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct InitPrefix {
    /// Number emitted
    pub emitted: u64,
    /// New fingerprints
    pub inserted: u64,
}

/// A vector credited in full before checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "wire",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct InitBatch {
    /// Vector length
    pub size: u64,
    /// New fingerprints
    pub inserted: u64,
}

/// A registered worker snapshot, never a finalizer input
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "wire",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct WorkerStop {
    /// Initial occurrences
    pub initial: u64,
    /// Registered generations
    pub generated: u64,
    /// Inserted fingerprints
    pub distinct: u64,
    /// Pending states
    pub queue: u64,
    /// Registered search depth
    pub diameter: u64,
}

/// A nonempty, untouched level
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "wire",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct BfsFrontier {
    /// Initial occurrences
    pub initial: u64,
    /// Generations through the previous level
    pub generated: u64,
    /// Discoveries including this level
    pub distinct: u64,
    /// States at this level
    pub width: NonZeroU64,
    /// One-based parent depth
    pub level: NonZeroU64,
}

/// Fingerprint and queue changes during an expansion
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExpansionDelta {
    /// Complete or incomplete emissions credited to this worker
    pub generated: u64,
    /// Fingerprints added
    pub inserted: u64,
    /// New states that passed all terminal checks
    pub enqueued: u64,
}

/// DFID exposes only these two statistics
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[cfg_attr(
    feature = "wire",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct DfidCounts {
    /// Sum of completed vectors
    pub generated: u64,
    /// Shared fingerprint set size
    pub distinct: u64,
}

/// Progress in one depth-limited pass
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "wire",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct DfidIteration {
    /// Current depth limit
    pub iteration: NonZeroU64,
    /// Requested maximum
    pub bound: NonZeroU64,
    /// Shared counters
    pub counts: DfidCounts,
}

/// Unverified closing arithmetic, not a proof of the model or the execution schedule
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClosingTotals {
    /// No exhaustive statistics
    Unavailable,
    /// Worker and queue at the search exit
    Bfs(WorkerStop),
    /// DFID counters at the search exit
    Dfid(DfidCounts),
}

impl InitPrefix {
    /// Counts the streamed Init prefix
    pub fn close(self) -> Option<WorkerStop> {
        if self.inserted > self.emitted {
            return None;
        }
        Some(WorkerStop {
            initial: self.emitted,
            generated: self.emitted,
            distinct: self.inserted,
            queue: self.inserted,
            // TLC reports depth 0 when Init generated no states, and depth 1 once any state
            // has been generated (even when every candidate is pruned)
            diameter: u64::from(self.emitted > 0),
        })
    }
}
impl InitBatch {
    /// Counts the initial vector and its checked discoveries
    pub fn close(self) -> Option<DfidCounts> {
        if self.inserted > self.size {
            return None;
        }
        Some(DfidCounts {
            generated: self.size,
            distinct: self.inserted,
        })
    }
}
impl WorkerStop {
    /// Whether the distinct roots and later discoveries fit the reported generations and depth
    fn fits_roots(self, roots: u64) -> bool {
        roots <= self.initial
            && roots <= self.distinct
            && (roots != 0 || self.distinct == 0)
            && self.distinct - roots <= self.generated.saturating_sub(self.initial)
            && self.diameter.saturating_sub(1) <= self.distinct - roots
    }

    /// A drained queue with known root count and worker deadlock policy
    pub fn finished_with_roots(self, roots: u64, deadlock: bool) -> bool {
        self.finished()
            && self.fits_roots(roots)
            && (self.diameter != 1 || self.distinct == roots)
            && (!deadlock || self.generated - self.initial >= self.distinct)
    }

    /// Whether this can be an exhausted search before any replay
    pub fn finished(self) -> bool {
        self.queue == 0
            && self.initial <= self.generated
            && self.distinct <= self.generated
            && (self.distinct == 0 || self.initial > 0)
            && if self.generated == 0 {
                self.diameter == 0 && self.initial == 0 && self.distinct == 0
            } else if self.diameter == 1 {
                self.distinct <= self.initial
                    && (self.distinct > 0 || self.generated == self.initial)
            } else {
                self.diameter >= 2
                    && self.diameter <= self.distinct
                    && self.generated - self.initial >= self.diameter - 1
            }
    }
}
impl BfsFrontier {
    /// With deadlock checks, every parent before this level generated a successor
    pub fn reachable_with_deadlock(self, deadlock: bool) -> bool {
        self.reachable()
            && (!deadlock || self.generated - self.initial >= self.distinct - self.width.get())
    }

    /// Whether `roots` distinct initial states can lead to this frontier
    pub fn fits_roots(self, roots: u64) -> bool {
        let expanded = self.distinct.saturating_sub(self.width.get());
        (1..=self.initial).contains(&roots)
            && match self.level.get() {
                1 => self.distinct == roots,
                2 => expanded == roots,
                _ => expanded > roots,
            }
    }

    /// At least one parent per prior level has already left the queue
    pub fn reachable(self) -> bool {
        let prior = self.level.get() - 1;
        let width = self.width.get();
        self.initial > 0
            && self.initial <= self.generated
            && self.distinct <= self.generated
            && if prior == 0 {
                self.generated == self.initial && self.distinct == width
            } else {
                self.distinct.saturating_sub(width) >= prior
                    && (prior != 1 || self.distinct - width <= self.initial)
                    && self.generated - self.initial >= width
                    && self.generated - self.initial - width >= prior - 1
            }
    }

    /// Applies all deltas since level start, including the current parent's dequeue
    pub fn at_stop(self, dequeued: u64, delta: ExpansionDelta) -> Option<WorkerStop> {
        if !self.reachable()
            || dequeued == 0
            || delta.inserted > delta.generated
            || delta.enqueued > delta.inserted
            || delta.inserted - delta.enqueued > 1
        {
            return None;
        }
        Some(WorkerStop {
            initial: self.initial,
            generated: self.generated.checked_add(delta.generated)?,
            distinct: self.distinct.checked_add(delta.inserted)?,
            queue: self
                .width
                .get()
                .checked_sub(dequeued)?
                .checked_add(delta.enqueued)?,
            diameter: self
                .level
                .get()
                .checked_add(u64::from(delta.inserted > 0))?,
        })
    }
}
impl DfidCounts {
    /// Credits one generated search vector
    pub fn credit(self, vector: u64, inserted: u64) -> Option<Self> {
        if inserted > vector {
            return None;
        }
        Some(Self {
            generated: self.generated.checked_add(vector)?,
            distinct: self.distinct.checked_add(inserted)?,
        })
    }
}

/// The initial states of a simulation, counted before any behavior starts
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "wire",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct WalkRoots {
    /// Raw Init vector length
    pub generated: u64,
    /// The ones the constraints keep, from which each behavior draws its first state
    pub kept: u64,
}

impl WalkRoots {
    /// An Init of `n` states, none pruned
    pub const fn all(n: u64) -> Self {
        Self {
            generated: n,
            kept: n,
        }
    }
}

/// Walk statistics do not imply a minimum number of steps per walk
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "wire",
    derive(Serialize, Deserialize),
    serde(deny_unknown_fields)
)]
pub struct WalkStats {
    /// Init's states before any behavior starts
    pub initial: WalkRoots,
    /// Init plus complete successor emissions, including pruned states
    pub generated: u64,
    /// Number finished before the current exit
    pub completed_walks: u64,
    /// Largest step count among completed behaviors, or zero if none completed
    pub max_depth_reached: u64,
    /// Sum of step counts of completed behaviors only
    pub total_depth: u64,
}

impl WalkStats {
    /// Complete emissions across all executed walks
    pub fn successors(self) -> Option<u64> {
        self.generated.checked_sub(self.initial.generated)
    }
}

/// A serial BFS cursor; dequeue order is discovery order
#[derive(Clone, Copy, Debug)]
pub struct BreadthFirst {
    start: BfsFrontier,
    dequeued: u64,
    change: ExpansionDelta,
}
impl BreadthFirst {
    /// Opens the first nonempty frontier
    pub fn begin(init: InitPrefix) -> Option<Self> {
        init.close()?;
        Some(Self {
            start: BfsFrontier {
                initial: init.emitted,
                generated: init.emitted,
                distinct: init.inserted,
                width: NonZeroU64::new(init.inserted)?,
                level: NonZeroU64::MIN,
            },
            dequeued: 0,
            change: ExpansionDelta::default(),
        })
    }
    /// The cursor before the dequeue of discovery `parent`, a state of `level` past every
    /// dequeue so far, with `generated` generations and `distinct` discoveries by then. None
    /// where no search that made this one's dequeues gets there
    pub fn resume(
        &self,
        level: BfsFrontier,
        parent: u64,
        generated: u64,
        distinct: u64,
    ) -> Option<Self> {
        let first = level.distinct.checked_sub(level.width.get())?;
        let dequeued = parent.checked_sub(first)?;
        let inserted = distinct.checked_sub(level.distinct)?;
        let change = ExpansionDelta {
            generated: generated.checked_sub(level.generated)?,
            inserted,
            enqueued: inserted,
        };
        let here = self.start.distinct.checked_sub(self.start.width.get())? + self.dequeued;
        let same = level.level == self.start.level;
        let onward = level.level >= self.start.level
            && level.initial == self.start.initial
            && if same {
                level == self.start
            } else {
                // this level's successors are all discovered before the next one starts
                level.generated >= self.start.generated.checked_add(self.change.generated)?
                    && first >= self.start.distinct
                    && level.distinct >= self.start.distinct.checked_add(self.change.inserted)?
            };
        let counted = generated >= self.start.generated.checked_add(self.change.generated)?
            && distinct >= self.start.distinct.checked_add(self.change.inserted)?;
        let started = dequeued > 0 || change == ExpansionDelta::default();
        (onward
            && counted
            && started
            && parent >= here
            && dequeued < level.width.get()
            && change.inserted <= change.generated)
            .then_some(Self {
                start: level,
                dequeued,
                change,
            })
    }
    /// Width of the level containing the last dequeue
    pub fn width(&self) -> u64 {
        self.start.width.get()
    }

    /// Credits one parent and advances to a new frontier only after draining this one
    pub fn expand(&mut self, delta: ExpansionDelta) -> Option<WorkerStop> {
        if self.change.enqueued != self.change.inserted
            || delta.enqueued > delta.inserted
            || delta.inserted > delta.generated
        {
            return None;
        }
        if self.dequeued == self.start.width.get() {
            let previous = self.start.at_stop(self.dequeued, self.change)?;
            self.start = BfsFrontier {
                initial: previous.initial,
                generated: previous.generated,
                distinct: previous.distinct,
                width: NonZeroU64::new(previous.queue)?,
                level: NonZeroU64::new(previous.diameter)?,
            };
            self.dequeued = 0;
            self.change = ExpansionDelta::default();
        }
        self.dequeued += 1;
        self.change.generated = self.change.generated.checked_add(delta.generated)?;
        self.change.inserted = self.change.inserted.checked_add(delta.inserted)?;
        self.change.enqueued = self.change.enqueued.checked_add(delta.enqueued)?;
        self.start.at_stop(self.dequeued, self.change)
    }
}

/// Last local operation before the worker snapshot
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VisitEnd {
    /// Every new state was queued
    Settled,
    /// The last fingerprint was inserted but its check stopped the worker
    Inserted,
    /// The last generated state left a variable unassigned or raised in a constraint, so it
    /// counts as generated and was never admitted
    Incomplete,
}
impl ExpansionDelta {
    /// Credits the checked prefix and any vector suffix not visited by DFID
    pub fn from_visit(complete: u64, unchecked: u64, inserted: u64, end: VisitEnd) -> Option<Self> {
        if inserted > complete {
            return None;
        }
        let (incomplete, unqueued) = match end {
            VisitEnd::Settled => (0, 0),
            VisitEnd::Inserted => (0, 1),
            VisitEnd::Incomplete => (1, 0),
        };
        Some(Self {
            generated: complete.checked_add(incomplete)?.checked_add(unchecked)?,
            inserted,
            enqueued: inserted.checked_sub(unqueued)?,
        })
    }
}

impl WorkerStop {
    /// Necessary bounds at a registered worker stop, before diagnostics
    pub fn reachable(self) -> bool {
        self.queue < self.distinct
            && (Self { queue: 0, ..self }).finished()
            && self.distinct - self.queue >= self.diameter.saturating_sub(1)
    }
}

/// Which occurrence stopped an Init enumeration
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitEnd {
    /// The generator raised
    Generation,
    /// Assignment failed before the state was checked
    Incomplete,
    /// A check failed on the last complete state
    Check,
}

impl InitTail {
    /// Credits the first and only enumeration
    pub fn close(
        self,
        mode: crate::check_order::CheckMode,
        checked: u64,
        inserted: u64,
        end: InitEnd,
    ) -> Option<ClosingTotals> {
        use crate::check_order::CheckMode;
        if inserted > checked {
            return None;
        }
        let emitted = checked.checked_add(u64::from(end == InitEnd::Incomplete))?;
        match (mode, self) {
            (CheckMode::Dfid, Self::Batch { remaining }) => {
                // DFID checks only a fully constructed vector
                if end == InitEnd::Generation && (checked != 0 || remaining != 0) {
                    return None;
                }
                InitBatch {
                    size: emitted.checked_add(remaining)?,
                    inserted,
                }
                .close()
                .map(ClosingTotals::Dfid)
            }
            (CheckMode::Bfs | CheckMode::Continue, Self::Immediate) => {
                InitPrefix { emitted, inserted }
                    .close()
                    .map(ClosingTotals::Bfs)
            }
            (CheckMode::Bfs | CheckMode::Continue, Self::Batch { .. })
            | (CheckMode::Dfid, Self::Immediate)
            | (CheckMode::Simulate | CheckMode::Generate | CheckMode::Conform, _) => None,
        }
    }
}
