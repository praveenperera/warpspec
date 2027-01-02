//! A concurrent, hash-consed arena of TLA+ values with TLC's semantics
//!
//! Values whose shape is not fixed when a model is generated, such as `Seq(Seq(Node))`, a
//! set of sequences or a function whose domain changes, are interned in an
//! [`InternArena`] as canonical [`ArenaVal`]s and named by a 32-bit [`Handle`]. Two equal
//! TLA+ values always get the same handle: sets are sorted in TLC's order and
//! deduplicated, a function on `1..n` is a sequence (so tuples and sequences are one
//! value), and a function on a nonempty set of strings is a record. A state can then hold
//! handles in fixed-width `u64` words, and comparing or fingerprinting the words compares
//! the values exactly
//!
//! The arena is sharded by content hash; resolving a handle reads without locking, and
//! interning locks only the shard the value hashes to. Handles are never freed while the
//! arena lives. A handle's shard depends only on the value, and its index on the order
//! values reached that shard, so ids may differ between runs with several threads while
//! the values they name, and the distinct, generated and depth counts of a search over
//! them, do not. [`InternArena::content_hash`] gives an id that agrees across runs,
//! [`InternArena::rt_fmt_tlc`] prints a value as TLC does, and
//! [`InternArena::export_arena`] and [`InternArena::import_arena`] checkpoint an arena
//! under the same handles
//!
//! The arena stores the canonical values of `warpspec-value`, which owns TLC's order,
//! equality, printing and operators for both its owned trees and this arena. The operators
//! (`rt_*`) follow TLC's evaluation, errors included ([`RtError`]). [`gm`] is the runtime that
//! models `warpspec-gen` generates call for state variables holding interned values, and
//! [`compiled::CompiledArena`] the arena every compiled backend's arena calls reach
//!
//! A compiled model's constants come from a [`SeedImage`], which every run of the model can
//! share. A run leases it as a [`Model`], which owns the run's arena and checks a checkpoint
//! against the image before it is published or restored

#![warn(
    clippy::fn_params_excessive_bools,
    clippy::struct_excessive_bools,
    clippy::match_bool
)]

mod arena;
mod canon;
pub mod compiled;
mod error;
pub mod gm;
mod seed;
mod snapshot;
mod symmetry;
mod table;
mod value;

pub use arena::{ArenaConfig, Bound, InternArena, NameOrder, Occupancy};
pub use error::{Rt, RtError, Unanswered};
pub use seed::{CheckpointError, Leases, Model, RunOccupancy, SeedImage, SeedMismatch};
pub use snapshot::{Name, RestoreError, Snapshot, SnapshotError};
pub use symmetry::{Perm, Permuter};
pub use value::{ArenaVal, DynVal, Handle, ModelId, StrId};
pub use warpspec_value::canon::{Decline, Held, OpFault, ResourceStop};
pub use warpspec_value::{MAX_SUBSET_BASE, is_name, str_lit, write_str_lit};
