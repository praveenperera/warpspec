//! Counterexample traces for any warpspec backend, with no code compiled per spec
//!
//! - [`layout`]: the self-describing state layout the generator writes beside a lowered
//!   model, which decodes a state's words into TLA+ values
//! - [`value`]: those values, printed as TLC prints them and as the runner's JSON
//! - [`search`]: the shortest-trace search, over any backend's successor function
//!   ([`search::Expand`]), and the actions along a path a random walk found ([`label`])
//! - [`init_order`]: the first of Init's states to fail in Init's order, where TLC stops
//! - [`twopass`]: the host side of a GPU expansion in a count pass and an emit pass
//! - [`render`]: a found path as TLC's counterexample text and the runner's trace JSON
//! - [`lasso`]: a liveness counterexample as TLC's text and the runner's JSON, each step's
//!   action found through the same successor function
//!
//! The output matches the CPU runner's (host/src/trace.rs), which compiles the same decoders
//! into each generated model

pub mod init_order;
pub mod lasso;
pub mod layout;
pub mod render;
pub mod search;
pub mod twopass;
pub mod value;

pub use init_order::{InitFailure, PrunedPlaces, Unordered, first_init_failure};
pub use lasso::{Lasso, render_action, render_lasso};
pub use layout::Layout;
pub use render::{FAULT_ASSERT, FAULT_EVAL, Failure, InvKind, Rendered, render};
pub use search::{
    DEFAULT_LIMIT, End, Expand, Expansion, InitError, Path, PrunedEnd, PrunedKid, States, Target,
    first_initial_failure, label, pruned_init, reconstruct,
};
pub use value::Val;

/// The version of what `tla-gpu-gen` writes for warpspec to read: the generated model's
/// source and overflow sites, the layout beside a lowering and the LIR. Given `--contract`,
/// the generator prints it first (`contract: N`), and warpspec refuses a generator that
/// prints another or none, which would write what warpspec misreads, such as a first state word
/// that is no overflow site. Bump it with any change that either side reads differently
pub const GENERATOR_CONTRACT: u32 = 3;
