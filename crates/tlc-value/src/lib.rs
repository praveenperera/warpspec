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
//! - [`obligation`]: deferred obligations a lazy value carries (`Carried`, `ObligationSet`,
//!   `Obligation`, `Site`, `Unmet`) until forced
//! - [`list`]: thin-pointer reference-counted immutable slice with cached structural hash and
//!   model-value flag
//! - [`memory`]: memory admission gate (`Gate`, `MemoryLimit`) and budgeted heap containers
//!   (`BudgetedVec`, `BudgetedDeque`)

#![warn(clippy::fn_params_excessive_bools, clippy::struct_excessive_bools)]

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
pub use diagnostic::cast_message;
pub use order::fingerprinted;
mod runtime;
pub mod stdlib;
pub mod tlc_ext;
pub mod val;
mod vect;

pub use function::{
    DomainOrder, FcnDomain, FcnKind, FcnSpec, KeyRefusal, KeyWalk, LINEAR_SEARCH_THRESHOLD,
    LookupStrategy, SelectMiss,
};
pub use list::{List, Part, Prehashed, hash_part_hashes, hash_parts, mix};
pub use memory::{ADMIT_FROM, BudgetedDeque, BudgetedVec, Gate, Held, MemoryLimit, held};
pub use obligation::{Carried, Obligation, ObligationSet, Site, Unmet};
pub use runtime::{Normalization, RuntimeClass, SetSource, module_argument};
pub use val::{
    Budget, Cancel, Cutoff, Dom, FilterFailure, IntervalNarrow, Items, Kind, Lazy, LazyEval,
    LazyFilterId, LazyFunId, LazySet, Listed, Origin, RecordForm, SetCount, TICKS_PER_CLOCK,
    TICKS_PER_MEMORY, Value, Walk, always_one_object, any_lazy_filter, check_diagnostic,
    check_interval_size, cmp, contains_failed_filter, definitely_non_enumerable, eq,
    failed_filter_error, filter_failure, finite, finite_val, fun_sorted, holds_unsized,
    holds_unsorted, is_empty_reducible, is_reducible, is_set_enum, is_unlisted, is_user_value,
    lazy_count, lazy_len, listing_size, materialize, may_print_described, member, model_type,
    narrow_interval_pair, same, search_set, set_count, set_enum_items, set_len, shares,
    sort_dedup_with, still_holds, strictly_sorted, subset_at, subseteq, tlc_enumerable,
    tlc_is_empty, tlc_prints, tlc_size, to_set_enum, try_sort_by, union_finite, union_walk_refused,
    unprintable, unsorted_enum, unsorted_error, walkable,
};
pub use warpspec_sema::{Atom, Interner};
