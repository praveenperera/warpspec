//! Counterexample traces for any warpspec backend, with no code compiled per spec
//!
//! - [`int_error`]: the operation TLC's integer overflow message names
//! - [`layout`]: the self-describing state layout the generator writes beside a lowered
//!   model, which decodes a state's words into TLA+ values
//! - [`value`]: those values, printed as TLC prints them and as the runner's JSON
//! - [`row`]: the replay boundary for display events, physical builds and backend counts
//! - [`search`]: the shortest-trace search, over any backend's successor function
//!   ([`search::Expand`]), and the actions along a path a random walk found ([`label`])
//! - [`reconstruct_graph`]: every checked occurrence of a search no check stops
//! - [`reconstruct_ordered`]: the first serial failure with the full checked history
//!   and raw build coordinates. Display-only expansions cannot supply this evidence
//! - [`twopass`]: the host side of a GPU expansion in a count pass and an emit pass
//! - [`render`]: a found path as TLC's counterexample text and the runner's trace JSON
//! - [`lasso`]: a liveness counterexample as TLC's text and the runner's JSON, each step's
//!   action found through the same successor function
//!
//! The output matches the CPU runner's (host/src/trace.rs), which compiles the same decoders
//! into each generated model

#![warn(clippy::fn_params_excessive_bools, clippy::match_bool)]

pub mod int_error;
pub mod lasso;
pub mod layout;
pub mod render;
pub mod row;
pub mod search;
pub mod twopass;
pub mod value;

pub use lasso::{Lasso, render_initial, render_lasso};
pub use layout::Layout;
pub use render::{
    FAULT_ASSERT, FAULT_EVAL, FAULT_KIND, FAULT_MODULE, FAULT_UNDEFINED, FAULT_UNKNOWN, Failure,
    InvKind, Raised, Rendered, render,
};
pub use search::{
    Admission, BeforeInsertion, Build, Candidate, DEFAULT_LIMIT, Edge, End, Expand, Expansion,
    FirstInvariant, Goal, Initial, Keep, Last, Missed, OrderedEnd, OrderedGraph, OrderedPath, Path,
    PrunedEnd, PrunedKid, Reached, Row, Seen, States, Target, label, pruned_init, reconstruct,
    reconstruct_first_invariant, reconstruct_goals, reconstruct_graph, reconstruct_ordered,
    trapped,
};
pub use value::Val;

/// The version of what the generator writes for a later run to read from the cache: a model's
/// source and action walk, overflow sites, liveness order, state layout and LIR. Bump it with any
/// change that a reader would take for something else
pub const GENERATOR_CONTRACT: u32 = 18;

/// Derived compile-time hash combining [`GENERATOR_CONTRACT`] with `warpspec-abi`'s
/// [`warpspec_abi::ABI_SCHEMA_HASH`], so any ABI wire change automatically invalidates cached
/// generator outputs without manual version bumps
pub const GENERATOR_CONTRACT_HASH: u64 =
    warpspec_abi::derive_contract_hash(GENERATOR_CONTRACT, b"warpspec-gen");
