//! What a search on a GPU reports, whether it kept its visited set in the fingerprint table,
//! in the compact set or in the compact set with a spill tier behind it.

use serde_json::Value;
use warpspec_abi::search_counts::WorkerStop;
use warpspec_lir::meta::{InitEmission, ModelMeta, Stop};

use crate::abi::SPEC_ERRS;
use crate::error::{CapacityKind, Inconsistency, SearchError};
use crate::{LevelStop, Totals};

/// A search that ran on a GPU, its stop words undecoded
#[derive(Clone, Debug)]
pub struct Searched {
    pub ended: Ended,
    pub seeds: Seeds,
    /// The GPU's name
    pub device: String,
    /// Seconds loading the kernels and allocating
    pub setup_s: f64,
    /// Seconds searching
    pub seconds: f64,
    /// The search's own report: buffer sizes, levels, compact set and spill tier
    pub extra: Value,
}

/// How a search left off
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ended {
    /// The queue drained
    Drained(Totals),
    /// The search stopped inside a level. `partial` reaches partway into it, or is None where
    /// the engine counts only the levels it finished
    Stopped { stop: Stop, partial: Option<Totals> },
}

/// What [`Totals::init`] counts of the kept initial states
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seeds {
    /// Each one, repeats included
    Listed,
    /// Each distinct one
    Distinct,
}

/// How a search ended, read once from its outcome so that no caller decodes stop bits or reads
/// partial counts as totals
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SearchEnd {
    /// The queue drained with no error: the search's closing totals, Init's generated states
    /// included, and the states its seed level held
    Finished { totals: WorkerStop, seeded: u64 },
    /// Init generated no state, so the search checked nothing
    EmptyInit,
    /// A buffer filled, which left states of the level unchecked
    Capacity {
        kind: CapacityKind,
        /// Whether a check had failed in the same level, which only an ordered walk can confirm
        failed: bool,
        partial: Option<Totals>,
    },
    /// A check failed in the level the search stopped in, and only an ordered walk names the
    /// failure TLC meets first
    Failed { stop: Stop, partial: Option<Totals> },
}

impl Searched {
    /// The totals of a search that drained its queue
    pub fn drained(&self) -> Option<&Totals> {
        match &self.ended {
            Ended::Drained(totals) => Some(totals),
            Ended::Stopped { .. } => None,
        }
    }

    /// Why the search stopped early, if it did
    pub fn stop(&self) -> Option<Stop> {
        match self.ended {
            Ended::Drained(_) => None,
            Ended::Stopped { stop, .. } => Some(stop),
        }
    }
}

impl Ended {
    /// The end of a search that keeps its counts beside an optional stop
    pub(crate) fn counted(totals: Totals, stop: Option<Stop>) -> Self {
        match stop {
            None => Self::Drained(totals),
            Some(stop) => Self::Stopped {
                stop,
                partial: Some(totals),
            },
        }
    }

    /// How the search ended, against the Init evidence of `meta`, the model it ran
    pub fn read(&self, meta: &ModelMeta) -> Result<SearchEnd, SearchError> {
        let emission = meta.init_emission()?;
        let t = match *self {
            Self::Drained(totals) => totals,
            Self::Stopped { stop, partial } => {
                return Ok(
                    match LevelStop::try_from(stop).map_err(SearchError::Inconsistent)? {
                        LevelStop::Capacity(kind) => SearchEnd::Capacity {
                            kind,
                            failed: stop.err & SPEC_ERRS != 0,
                            partial,
                        },
                        LevelStop::Replay(stop) => SearchEnd::Failed { stop, partial },
                    },
                );
            }
        };
        match emission {
            InitEmission::Empty if t.gen_all != 0 || t.distinct != 0 => {
                Err(SearchError::Inconsistent(Inconsistency::EmptyInitCounted {
                    generated: t.gen_all,
                    distinct: t.distinct,
                }))
            }
            InitEmission::Empty => Ok(SearchEnd::EmptyInit),
            InitEmission::Emitted { generated } => Ok(SearchEnd::Finished {
                totals: WorkerStop {
                    initial: generated.get(),
                    generated: t.gen_all,
                    distinct: t.distinct,
                    queue: 0,
                    // TLC reports depth 1 once Init generated any state, even when CONSTRAINT
                    // pruned every candidate so no BFS level ran
                    diameter: if t.distinct == 0 && t.depth == 0 && t.gen_all == generated.get() {
                        1
                    } else {
                        t.depth
                    },
                },
                seeded: t.init,
            }),
        }
    }
}
