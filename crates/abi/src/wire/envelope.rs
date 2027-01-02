//! What a host writes around its claim, borrowed from the finished search
//!
//! The reader decodes its own strict form of this record. The claim stays text inside it so
//! duplicate keys cannot disappear before [`ExitClaim::decode`] sees them
//!
//! [`ExitClaim::decode`]: super::claim::ExitClaim::decode
use super::{
    CheckpointReport, LivenessStats, ProposedEffects, VisitedIndex,
    claim::{Check, Path},
};
use crate::search_counts::WalkStats;
use serde::{Deserialize, Serialize};

/// One complete host message
#[derive(Serialize)]
pub struct Envelope<'a> {
    pub version: u64,
    pub index: Option<VisitedIndex>,
    pub liveness: Option<&'a LivenessStats>,
    pub claim: &'a str,
    pub registers: Registers<'a>,
    pub seen_states: SeenStates<'a>,
    pub arena: Option<&'a [u8]>,
    /// The bytes of a [`GraphLog`](super::graph::GraphLog)
    pub graph: Option<&'a [u8]>,
    pub checkpoint: Option<&'a CheckpointReport>,
    pub walk_handoff: Option<&'a WalkHandoff>,
    /// The behaviors random walks completed, in order, where the request keeps them
    pub behaviors: &'a [Path],
}

/// What the search proposes it printed and left in TLC's registers
#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Registers<'a> {
    Unchanged {},
    Recorded(&'a ProposedEffects),
    Unavailable {},
}

/// Discoveries of the finished search, or why it lists none
#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SeenStates<'a> {
    Recorded { states: &'a [std::vec::Vec<u64>] },
    Verify {},
    NotTracked {},
    Unavailable {},
}

/// The behavior of a random walk that compiled code leaves to the interpreter, which walks it
/// and, where it passes, those after it
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WalkHandoff {
    pub behavior: u64,
    /// The totals of the behaviors before it, all of which passed
    pub before: WalkStats,
    pub found: WalkFound,
}

/// What compiled code found in the behavior it hands over
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(
    deny_unknown_fields,
    tag = "kind",
    content = "data",
    rename_all = "snake_case"
)]
pub enum WalkFound {
    /// Nothing it can settle
    Undecided,
    /// An initial state fails this initial-state conjunct of a PROPERTY
    InitialProperty(Check),
    /// This invariant raised once the run had generated that many states
    InvariantRaised { which: Check, generated: u64 },
    /// A step fails this `[][A]_v` conjunct of a PROPERTY
    ActionProperty(Check),
    /// The finished behavior violates this temporal check
    TemporalProperty(Check),
}
