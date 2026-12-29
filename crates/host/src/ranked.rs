//! Safety-only breadth-first search with one exact deduplication table per depth.
//! The search expands canonical keys, but the disk log follows concrete edges.

mod layer;
mod parent_stream;

pub use parent_stream::{ParentStream, StreamError};

/// Pure, deterministic model operations in discovery order. A missing rank
/// denotes arithmetic overflow. The initial constraint has no parent.
pub trait Graph<const W: usize> {
    fn roots(&self) -> impl Iterator<Item = [u64; W]>;
    fn successors(&self, parent: &[u64; W]) -> impl Iterator<Item = [u64; W]>;
    fn rank(&self, state: &[u64; W]) -> Option<i64>;

    fn keep(&self, _parent: Option<&[u64; W]>, _state: &[u64; W]) -> bool {
        true
    }

    fn invariant(&self, _state: &[u64; W]) -> bool {
        true
    }
}

/// An idempotent quotient preserving transitions, constraints and failures.
pub trait Symmetry<const W: usize> {
    fn canonical(&self, raw: &[u64; W]) -> [u64; W];

    /// Apply the inverse of the permutation taking `parent` to its
    /// representative to a raw successor of that representative.
    fn lift(&self, parent: &[u64; W], successor: &[u64; W]) -> [u64; W];
}

#[derive(Clone, Copy)]
pub enum SearchPlan<'a, const W: usize> {
    Exact,
    Symmetry(&'a dyn Symmetry<W>),
}

#[derive(Debug, PartialEq, Eq)]
pub enum RankedFault {
    MixedInitialRank,
    RankMismatch,
    SymmetryRankMismatch,
    RankOverflow,
    CountOverflow,
    InvalidWitness,
    ParentStream(StreamError),
}

impl From<StreamError> for RankedFault {
    fn from(error: StreamError) -> Self {
        Self::ParentStream(error)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict<const W: usize> {
    Safe,
    Violation(Vec<[u64; W]>),
}

#[derive(Debug, PartialEq, Eq)]
pub enum RankedOutcome<const W: usize> {
    Complete {
        verdict: Verdict<W>,
        generated: u64,
        distinct: u64,
        /// Number of edges to the deepest admission or first failure.
        depth: u32,
    },
    Stopped(RankedFault),
}
