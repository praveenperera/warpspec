//! Shortest counterexample traces for generated models
//!
//! The checking runs record nothing a trace needs, so they stay as fast as before. When a
//! run stops on a failed invariant, a deadlock or an overflow computing a successor,
//! `reconstruct` explores the model again on the CPU through `warpspec_trace`'s shared
//! breadth-first search, the one every backend's trace goes through, only to the depth where
//! it stopped; this module only feeds it what Next emits ([`expand::HostExpand`]). The first state
//! that fails the way the run reported then leads back to an initial state through its
//! parents, which is a shortest path, and each step's action is the slot `trace::successors`
//! names for it, under the registers the search expanded its state with. A failure on a
//! state CONSTRAINT or ACTION_CONSTRAINT prunes ends the path in that state, which the search
//! never keeps: the slot's own values for it, or Init's for a pruned initial state
//!
//! The run stops at the first depth where any state fails, so no state fails the same way at
//! a shallower depth, and the breadth-first search meets the reported failure at that depth
//! first. Within a depth the path ends at the first failing state in level order, which does
//! not depend on the thread count

use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};
use crate::generated::ExpandFrom;

mod effects;
mod expand;
mod overflow;
mod reconstruct;
mod recovery;
mod render;
mod value;
mod walk;

pub use overflow::{behavior_fault, raised_before_any_successor};
pub use reconstruct::*;
pub(crate) use recovery::*;
pub use render::*;
pub use value::{Builder, Kind, Val};
pub use walk::*;

#[cfg(all(test, warpspec_repo_models))]
pub(crate) mod tests;

/// The fingerprints are hashes already, so a set uses them as they are: a 64-bit key is its
/// own hash, and a 128-bit key's is its low word turned half way round beside its high word,
/// two independent hashes whose every bit the table's index and tag bits see
#[derive(Default)]
pub(crate) struct FpHasher(u64);

impl Hasher for FpHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, _: &[u8]) {
        unreachable!("only fingerprint keys, whole u64 words, are hashed");
    }

    #[inline(always)]
    fn write_u64(&mut self, x: u64) {
        self.0 = self.0.rotate_left(32) ^ x;
    }
}

/// A set of fingerprint keys of one width ([`crate::generated::Spec::Fp`])
pub(crate) type FpSet<K> = HashSet<K, BuildHasherDefault<FpHasher>>;

/// A map from fingerprint keys of one width
pub(crate) type FpMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<FpHasher>>;

/// What stopped the run, which the trace leads to
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// A state (kept or pruned, in TLC emission order) whose `invariants_hold` code is this
    /// nonzero code
    Invariant(u32),
    /// A kept state whose `invariants_hold` code is this nonzero code
    KeptInvariant(u32),
    /// A pruned successor whose `invariants_hold` code is this nonzero code
    PrunedInvariant(u32),
    /// A state Next generates no successor from
    Deadlock,
    /// A state one of whose successors holds a value outside the state encoding
    Overflow,
    /// A PROPERTY conjunct that is no temporal formula, false on a behavior a simulation
    /// walked: a state predicate on its initial state, or a `[][A]_v` conjunct on its last
    /// step. Only rendered, never searched for
    Property(PropertyKind, &'static str),
    /// The named liveness atom, whose evaluation raised an error as TLC's search expanded
    /// the path's last state. Only rendered, never searched for
    Atom(&'static str),
}

impl Target {
    /// For an invariant target in a run with `checks`: `(code, allow_kept, allow_pruned)`
    fn inv_filter(self, checks: PrunedChecks) -> Option<(u32, bool, bool)> {
        let checked = checks == PrunedChecks::Checked;
        match self {
            Self::Invariant(c) => Some((c, true, checked)),
            Self::KeptInvariant(c) => Some((c, true, false)),
            Self::PrunedInvariant(c) => Some((c, false, checked)),
            Self::Deadlock | Self::Overflow | Self::Property(..) | Self::Atom(_) => None,
        }
    }
}

/// A PROPERTY conjunct a behavior violates outside the temporal checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropertyKind {
    /// A state predicate, false on the behavior's initial state
    Initial,
    /// A `[][A]_v` conjunct, false on the behavior's last step
    Action,
}

impl PropertyKind {
    /// The `kind` the run's JSON gives the violation, as the liveness pass names it
    pub fn name(self) -> &'static str {
        match self {
            PropertyKind::Initial => "initial",
            PropertyKind::Action => "action",
        }
    }
}

/// A pruned state a path ends in, which no level holds
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrunedEnd {
    /// The successor slot `slot` builds from the path's last state with its cursor at `it`
    Successor { slot: u32, it: Vec<u64>, reads: crate::rt::ExpansionReads },
    /// The initial state at this index of `SpecMeta::init_pruned`
    Init(usize),
}

impl PrunedEnd {
    pub(crate) fn successor(slot: u32, it: &[u64]) -> Self {
        Self::Successor { slot, it: it.to_vec(), reads: crate::rt::ExpansionReads::current() }
    }
}

/// A shortest path from an initial state to a state that fails as `target` says
#[derive(Debug)]
pub struct Path<St> {
    /// The failing expansion reads the search registers, not those left by TLC recovery
    pub(crate) expansion: ExpandFrom,
    pub target: Target,
    pub states: Vec<St>,
    /// The slot that takes `states[i]` to `states[i + 1]`
    pub slots: Vec<u32>,
    /// Where the last state sits in its level, in the breadth-first search's order; None for
    /// a path the depth-first search took from its stack
    pub end: Option<usize>,
    /// The pruned state that fails, after `states`, when no kept state does
    pub pruned: Option<PrunedEnd>,
    /// How TLC recovers `states[i + 1]` from `states[i]` by its fingerprint, for each step
    pub recover: Vec<Recover>,
}

/// What TLC meets recovering a trace state from the one before it by fingerprint
/// (`Tool.getState(fp, s)`): it generates the successors of each action in turn, without
/// CONSTRAINT or ACTION_CONSTRAINT, and fingerprints each until one matches
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Recover {
    /// Upper bound on the largest action TLC reaches, including any pruned successors
    pub generated: u64,
    /// Whether TLC surely finds the step's state as the search did: under VIEW or SYMMETRY
    /// no pruned successor, whose fingerprint the search never took, comes before the one
    /// that matches, where TLC may fail evaluating its VIEW or recover that pruned state
    /// instead
    pub found: bool,
    /// Whether a successor of any action failed to build
    pub failed: bool,
}

impl<St> Path<St> {
    /// The states the trace shows, the pruned one it ends in included
    pub(crate) fn len(&self) -> usize {
        self.states.len() + usize::from(self.pruned.is_some())
    }

    /// The steps TLC's breadth-first search recovers by fingerprint as it prints the trace
    /// (`TLCTrace.printTrace`): each to the state whose expansion stopped it. The step to a
    /// failing successor after it TLC finds by the successor itself
    pub(crate) fn fingerprint_steps(&self) -> &[Recover] {
        match (&self.pruned, self.target) {
            // an atom's error, as a deadlock, is raised expanding the last state, which TLC
            // recovers by its fingerprint too
            (Some(_), _) | (None, Target::Deadlock | Target::Overflow | Target::Atom(_)) => {
                &self.recover
            }
            (None, Target::Invariant(_) | Target::KeptInvariant(_) | Target::PrunedInvariant(_) | Target::Property(..)) => {
                &self.recover[..self.recover.len().saturating_sub(1)]
            }
        }
    }
}

/// Whether the run a trace explains checked the states CONSTRAINT or ACTION_CONSTRAINT prunes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrunedChecks {
    /// It checked them as TLC does, so its failure may be on one
    Checked,
    /// It never did, so its failure is on a kept state, even where a pruned one fails first
    Unchecked,
}
