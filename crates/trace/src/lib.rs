//! Counterexample traces for any warpspec backend, with no code compiled per spec
//!
//! - [`gen_meta`]: what a `warpspec-gen` run tells warpspec, as typed JSON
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

pub mod gen_meta;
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
    Properties, PrunedEnd, PrunedKid, Reached, Row, Seen, States, Target, label, next_states,
    pruned_init, reconstruct, reconstruct_checked, reconstruct_first_invariant, reconstruct_goals,
    reconstruct_graph, reconstruct_ordered, trapped,
};
pub use value::Val;

/// The version of what `warpspec-gen` writes for warpspec to read: the generated model's
/// source and action walk, overflow sites, liveness order, the layout beside a lowering, the
/// LIR and the `--meta-out` record ([`gen_meta::GenMeta`]), which names it first. warpspec
/// refuses a generator whose record names another or that writes none, which would write what
/// warpspec misreads, such as a first state word that is no overflow site. Bump it with any
/// change that either side reads differently. It moves apart from the model ABI
/// (`warpspec_abi.h`), whose older versions a `--lib` model may still be built against
///
/// - 2: liveness tables list `TABLEAU_ATOMS` and models emit `live::tableau` for VIEW liveness
/// - 3: each initial state's place in Init's order (`init_at`), which a model without it
///   lists kept states first, so a search reports a later state's failure before an earlier
///   pruned one's; `--emitted-init`, which keeps every state Init emits for simulation; and
///   the typed tableau error a PROPERTY's startup check reports (`TableauError`)
/// - 4: exit 77 for PROPERTYs TLC refuses as a tautology, exit 255 for a PROPERTY whose
///   tableau TLC fails to build, and the cfg predicates the generator checks, such as a cfg
///   name written in a body, which a generator of contract 3 passes where TLC fails it
/// - 5: the action walk of a composition (`\cdot`), the `no-next-action` line for a
///   SPECIFICATION with no `[][Next]_v`, TLC's liveness solutions in evaluation order
///   (`LIVE_SOLUTIONS`), `live::init` and `live::atom_fault`
/// - 6: `INV_ONE_CODE`, which tells whether a level's lowest invariant code is the first
///   failure TLC meets, and `GENERATED_SITE` for an error a successor's `CONSTRAINT`,
///   `ACTION_CONSTRAINT` or fingerprint raises, which TLC counts as generated
/// - 7: fault codes flagged with the CONSTRAINT or action-constraint stage that raised them
///   (`FAULT_PRUNING`), the trace module's `pruned_var` and the cursor `overflows` reports,
///   `_POSSIBLE` predicates and their witness log, the flags `--postcondition`,
///   `--parse-module`, `--eval-postcondition`, `--picked-seed`, `--fp`, `--simulate-num`,
///   `--simulate-depth`, `--workers` and `--no-deadlock`, and `--seed` given only when the
///   command line gave one
/// - 8: the flag `--max-set-size`, and the refusals and startup outcomes the generator shares
///   with tier 0 (a `TLCEval` or `ToString` of a set past TLC's `-maxSetSize` whose listing
///   depends on how TLC built it, `x' \subseteq S` before `x'` is assigned, a SPECIFICATION
///   `LET` whose body is a numeral or string), which a generator of contract 7 neither reads
///   nor makes
/// - 9: the typed `--meta-out` record in place of the `contract:`, `no-next-action` and
///   failure lines on stderr, `FAULT_MODULE` for an error a standard module's operator raises,
///   `INIT_CONSTRAINT_ERROR` for an initial state's CONSTRAINT that raises, and the startup
///   I/O record a postcondition or `--explain-error` replays
/// - 10: the `fingerprint` site kind for a state TLC cannot fingerprint, which a site of kind
///   `value` stood for before, and `SubSeq` outside its sequence raised as the Sequences
///   module's error rather than at a `value` site
/// - 11: typed `GenFailure::Temporal` (`TemporalFailure` enum instead of formatted error text),
///   typed `GenMeta.hint` (`GenHint`), and `GenMeta.abi_hash` (`warpspec_abi::ABI_SCHEMA_HASH`)
/// - 12: `GenMeta.stored_sets`, how TLC holds the sets each state variable stores, which
///   `--explain-error` and `--eval-alias` read a printed state through
/// - 13: distinguish runtime effects from ordinary successor and invariant overflows
/// - 14: typed integer failures in Init, distinct from errors wrapped in a composite value
/// - 15: action IDs per slot and the startup failure `GenFailure::ActionSplit`
/// - 16: stable native import IDs and import table identity
/// - 17: runtime hooks, worker count and per-invariant entry point in the model record
/// - 18: distinguish initial state encoding failures from unsupported models
pub const GENERATOR_CONTRACT: u32 = 18;

/// Derived compile-time hash combining [`GENERATOR_CONTRACT`] with `warpspec-abi`'s
/// [`warpspec_abi::ABI_SCHEMA_HASH`], so any ABI wire change automatically invalidates cached
/// generator outputs without manual version bumps
pub const GENERATOR_CONTRACT_HASH: u64 =
    warpspec_abi::derive_contract_hash(GENERATOR_CONTRACT, b"warpspec-gen");
