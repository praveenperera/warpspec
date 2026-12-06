//! Counterexample traces for any warpspec backend, with no code compiled per spec
//!
//! - [`layout`]: the self-describing state layout the generator writes beside a lowered
//!   model, which decodes a state's words into TLA+ values
//! - [`value`]: those values, printed as TLC prints them and as the runner's JSON
//! - [`search`]: the shortest-trace search, over any backend's successor function
//!   ([`search::Expand`]), and the actions along a path a random walk found ([`label`])
//! - [`twopass`]: the host side of a GPU expansion in a count pass and an emit pass
//! - [`render`]: a found path as TLC's counterexample text and the runner's trace JSON
//! - [`lasso`]: a liveness counterexample as TLC's text and the runner's JSON, each step's
//!   action found through the same successor function
//!
//! The output matches the CPU runner's (host/src/trace.rs), which compiles the same decoders
//! into each generated model

pub mod lasso;
pub mod layout;
pub mod render;
pub mod search;
pub mod twopass;
pub mod value;

pub use lasso::{Lasso, render_action, render_initial, render_lasso};
pub use layout::Layout;
pub use render::{FAULT_ASSERT, FAULT_EVAL, Failure, InvKind, Rendered, render};
pub use search::{
    DEFAULT_LIMIT, End, Expand, Expansion, FirstInvariant, Path, PrunedEnd, PrunedKid, States,
    Target, label, pruned_init, reconstruct, reconstruct_first_invariant,
};
pub use value::Val;

/// The version of what `tla-gpu-gen` writes for warpspec to read: the generated model's
/// source and overflow sites, the layout beside a lowering and the LIR. Given `--contract`,
/// the generator prints it first (`contract: N`), and warpspec refuses a generator that
/// prints another or none, which would write what warpspec misreads, such as a first state word
/// that is no overflow site. Bump it with any change that either side reads differently
///
/// - 2: liveness tables list `TABLEAU_ATOMS` and models emit `live::tableau` for VIEW liveness
/// - 3: each initial state's place in Init's order (`init_at`), which a model without it
///   lists kept states first, so a search reports a later state's failure before an earlier
///   pruned one's; `--emitted-init`, which keeps every state Init emits for simulation; and
///   the typed tableau error a PROPERTY's startup check reports (`TableauError`)
/// - 4: exit 77 for PROPERTYs TLC refuses as a tautology, exit 255 for a PROPERTY whose
///   tableau TLC fails to build, and the cfg predicates the generator checks, such as a cfg
///   name written in a body, which a generator of contract 3 passes where TLC fails it
pub const GENERATOR_CONTRACT: u32 = 4;
