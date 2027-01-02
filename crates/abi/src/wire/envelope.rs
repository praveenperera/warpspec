//! What a host writes around its claim, borrowed from the finished search
//!
//! The reader decodes its own strict form of this record. The claim stays text inside it so
//! duplicate keys cannot disappear before [`ExitClaim::decode`] sees them
//!
//! [`ExitClaim::decode`]: super::claim::ExitClaim::decode
use super::{CheckpointReport, LivenessStats, ProposedEffects, VisitedIndex, claim::Check};
use serde::Serialize;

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
    pub checkpoint: Option<&'a CheckpointReport>,
    pub walk_fault: Option<WalkFault<'a>>,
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

/// An invariant that raised during a compiled walk
#[derive(Serialize)]
pub struct WalkFault<'a> {
    pub which: &'a Check,
    pub behavior: u64,
    pub generated: u64,
}
