//! Canonical TLC TLA+ value core shared across `warpspec-interp` and `warpspec-gen`.
//!
//! - [`bags`] and [`stdlib`] evaluate pure operators with callbacks for TLA+ arguments
//! - [`formats`] converts JSON, CSV and SVG values and evaluates ChiSquare
//! - [`tlc_ext`] computes TLC fingerprints and transforms numbered states
//! - [`Value::runtime_class`] and [`Value::snapshot`] expose TLC class and iteration order
//! - [`cbor`]: CommunityModules CBOR encoding, decoding and comparison order
//! - [`val`]: canonical `Value` representation (compact 2-word enum with thin-pointer shared
//!   [`list::List`] backing, TLC `UniqueString` [`Atom`]s, lazy sets, intervals, records,
//!   tuples, functions, and budgeted evaluation limits), TLC ordering (`cmp`), equality (`eq`),
//!   membership (`member`), subset (`subseteq`), cardinality (`tlc_size`), finiteness, and
//!   formatting (`write_tla`, `to_json`).
//! - [`kind`]: TLC value-kind clash table (`Top`, `Clash`, `clash`), set representation lattice
//!   (`SetRep`), and canonical enumeration limits.
//! - [`error`]: evaluation fault taxonomy (`Fault`), its typed TLC exception classes
//!   (`FaultClass`, `TlcException`), the TLC-error / refusal partition (`DeferredFault`,
//!   `Refusal`), and the transitional string markers (`EVAL_ERROR`, `MODULE_MARK`) with a
//!   lossless bridge (`Fault::from_marked`, `Fault::into_marked`).
//! - [`obligation`]: proof obligations a value carries (`Carried`, `ObligationSet`,
//!   `Obligation`) until evidence checked on the value (`Evidence`, `Facts`) discharges them.
//! - [`list`]: thin-pointer reference-counted immutable slice with cached structural hash and
//!   model-value flag.
//! - [`memory`]: memory admission gate (`Gate`, `MemoryLimit`) and budgeted heap containers
//!   (`BudgetedVec`, `BudgetedString`).

pub mod bags;
pub mod cbor;
mod diagnostic;
pub mod draw;
pub mod error;
pub mod file;
pub mod formats;
pub mod function;
pub mod integer;
pub mod kind;
pub mod list;
pub mod memory;
pub mod obligation;
mod runtime;
pub mod stdlib;
pub mod tlc_ext;
pub mod val;

pub use error::{
    ArithmeticFault, DeferredFault, EVAL_ERROR, EvalErrorKind, Fault, FaultClass, MODULE_MARK,
    MessageProvenance, R, Refusal, TlcException, eval_error, eval_message, module_error,
    undefined_identifier, unmarked,
};
pub use function::{
    DomainOrder, FcnDomain, FcnKind, FcnSpec, LINEAR_SEARCH_THRESHOLD, LookupStrategy,
    layout_sort_stops, tlc_order,
};
pub use kind::{
    Clash, DEFAULT_MAX_SET_SIZE, HasSetRep, LIST_LIMIT, LISTED_SUBSET_BASE, MAX_LISTED,
    MAX_SUBSET_BASE, SetRep, Top, clash,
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
    cmp, definitely_non_enumerable, eq, failed_filter_error, fingerprinted, finite, finite_val,
    fun_sorted, holds_multi_field_record, holds_unlisted_union, holds_unsorted, is_empty_reducible,
    is_reducible, is_set_enum, is_unlisted, lazy_len, materialize, member, model_type, same,
    set_enum_items, set_len, sort_dedup_with, storage_sort_stops, strictly_sorted, subset_at,
    subseteq, tlc_enumerable, tlc_is_empty, tlc_size, try_sort_by, union_finite,
    union_walk_refused, unprintable_initial, unsorted_enum, unsorted_error, walkable,
    write_str_lit,
};
pub use warpspec_sema::{Atom, Interner};
