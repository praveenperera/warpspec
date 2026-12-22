//! TLC's runtime object model for TLA+ values, the reference the interpreter evaluates over
//!
//! Everything here depends on how TLC's Java heap holds a value, not only on the value: the
//! Java class a receiver dispatches on, insertion orders TLC normalizes only when it must,
//! lazy sets and functions it lists or builds only when asked, and the comparisons each of
//! those performs. The canonical core (`warpspec-value`) holds none of that history; this
//! crate's [`Value::to_canon`] is the one boundary from here into it.
//!
//! - [`val`]: `Value` (compact 2-word enum with thin-pointer shared [`list::List`] backing, TLC
//!   `UniqueString` [`Atom`]s, lazy sets, intervals, records, tuples, functions, and budgeted
//!   evaluation limits), TLC ordering (`cmp`), equality (`eq`), membership (`member`), subset
//!   (`subseteq`), cardinality (`tlc_size`), finiteness, and formatting (`write_tla`,
//!   `to_json`)
//! - [`canon`]: [`Value::to_canon`], which reads an immutable value into a checked canonical
//!   value or says why it cannot ([`warpspec_value::canon::AdmissionError`])
//! - [`bags`] and [`stdlib`] evaluate pure operators with callbacks for TLA+ arguments
//! - [`formats`] converts JSON, CSV and SVG values and evaluates ChiSquare
//! - [`tlc_ext`] computes TLC fingerprints and transforms numbered states
//! - [`Value::runtime_class`] and [`Value::snapshot`] expose TLC class and iteration order
//! - [`cbor`]: CommunityModules CBOR encoding, decoding and comparison order
//! - [`obligation`]: proof obligations a value carries (`Carried`, `ObligationSet`,
//!   `Obligation`) until evidence checked on the value (`Evidence`, `Facts`) discharges them
//! - [`list`]: thin-pointer reference-counted immutable slice with cached structural hash and
//!   model-value flag
//! - [`memory`]: memory admission gate (`Gate`, `MemoryLimit`) and budgeted heap containers
//!   (`BudgetedVec`, `BudgetedString`)

pub mod bags;
pub mod canon;
pub mod cbor;
mod diagnostic;
pub mod draw;
pub mod file;
pub mod formats;
pub mod function;
pub mod list;
pub mod memory;
pub mod obligation;
pub mod order;
pub use order::fingerprinted;
mod runtime;
pub mod stdlib;
pub mod tlc_ext;
pub mod val;

pub use function::{
    DomainOrder, FcnDomain, FcnKind, FcnSpec, LINEAR_SEARCH_THRESHOLD, LookupStrategy, SelectMiss,
    layout_sort_stops, tlc_order,
};
pub use list::{List, Part, Prehashed, hash_part_hashes, hash_parts, mix};
pub use memory::{
    ADMIT_FROM, BudgetedDeque, BudgetedString, BudgetedVec, Gate, Held, MemoryLimit, held,
};
pub use obligation::{Carried, Evidence, Facts, Obligation, ObligationSet, Site, Unmet};
pub use runtime::{Normalization, RuntimeClass, SetSource, flat_comparable, module_argument};
pub use val::{
    Budget, Cancel, Cutoff, Dom, Items, Kind, Lazy, LazyEval, LazyFilterId, LazyFunId, LazySet,
    Listed, Origin, RecordForm, TICKS_PER_CLOCK, TICKS_PER_MEMORY, Value, Walk, check_diagnostic,
    cmp, definitely_non_enumerable, eq, failed_filter_error, finite, finite_val, fun_sorted,
    holds_unlisted_union, holds_unsorted, is_empty_reducible, is_reducible, is_set_enum,
    is_unlisted, lazy_len, materialize, member, model_type, same, set_enum_items, set_len,
    sort_dedup_with, storage_sort_stops, strictly_sorted, subset_at, subseteq, tlc_enumerable,
    tlc_is_empty, tlc_prints, tlc_size, to_set_enum, try_sort_by, union_finite, union_walk_refused,
    unprintable_initial, unsorted_enum, unsorted_error, walkable,
};
pub use warpspec_sema::{Atom, Interner};
