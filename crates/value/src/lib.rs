//! Canonical TLC TLA+ value core shared across `warpspec-interp`, `warpspec-gen` and
//! `warpspec-intern`, the single owner of TLC's value semantics.
//!
//! The canonical core, which has no dependencies and is all `warpspec-intern` (and so every
//! runner) builds against:
//!
//! - [`canon`]: canonical values ([`canon::Node`]) in any [`canon::Store`], with TLC's order,
//!   equality, printing and operators written once over every store
//! - [`error`]: evaluation fault taxonomy (`Fault`), its typed TLC exception classes
//!   (`FaultClass`, `TlcException`), and the split of a failure by who owns the answer
//!   (`Failure`): a TLC error (`TlcError`), a refusal (`Refusal`) or a stop (`ResourceStop`),
//!   so code that catches TLC's errors cannot take a refusal or a stop for one
//!   (`Failure::catch`), with the transitional string markers (`EVAL_ERROR`, `MODULE_MARK`)
//! - [`integer`]: TLC's checked integer arithmetic
//! - [`kind`]: TLC value-kind clash table (`Top`, `Clash`, `clash`), set representation lattice
//!   (`SetRep`), and canonical enumeration limits
//! - [`text`]: record field names and string literals as TLC prints them
//!
//! TLC's full runtime object model, under the default `object-model` feature:
//!
//! - [`val`]: `Value` (compact 2-word enum with thin-pointer shared [`list::List`] backing, TLC
//!   `UniqueString` [`Atom`]s, lazy sets, intervals, records, tuples, functions, and budgeted
//!   evaluation limits), TLC ordering (`cmp`), equality (`eq`), membership (`member`), subset
//!   (`subseteq`), cardinality (`tlc_size`), finiteness, and formatting (`write_tla`,
//!   `to_json`); [`Value::to_canon`] is the one boundary from it into canonical values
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

mod bmp;
pub mod canon;
pub mod error;
pub mod integer;
pub mod kind;
pub mod text;

#[cfg(feature = "object-model")]
pub mod bags;
#[cfg(feature = "object-model")]
pub mod cbor;
#[cfg(feature = "object-model")]
mod diagnostic;
#[cfg(feature = "object-model")]
pub mod draw;
#[cfg(feature = "object-model")]
pub mod file;
#[cfg(feature = "object-model")]
pub mod formats;
#[cfg(feature = "object-model")]
pub mod function;
#[cfg(feature = "object-model")]
pub mod list;
#[cfg(feature = "object-model")]
pub mod memory;
#[cfg(feature = "object-model")]
pub mod obligation;
#[cfg(feature = "object-model")]
mod runtime;
#[cfg(feature = "object-model")]
pub mod stdlib;
#[cfg(feature = "object-model")]
pub mod tlc_ext;
#[cfg(feature = "object-model")]
pub mod val;

pub use error::{
    ArithmeticFault, EVAL_ERROR, EvalErrorKind, Failure, Fault, FaultClass, MODULE_MARK,
    MessageProvenance, NoAnswer, R, Refusal, ResourceStop, TlcError, TlcException, eval_error,
    eval_message, module_error, undefined_identifier, unmarked,
};
pub use kind::{
    Clash, DEFAULT_MAX_SET_SIZE, HasSetRep, LIST_LIMIT, LISTED_SUBSET_BASE, MAX_LISTED,
    MAX_SUBSET_BASE, SetRep, Top, clash,
};
pub use text::{is_name, str_lit, write_str_lit};

#[cfg(feature = "object-model")]
pub use canon::{CanonError, CanonValue, IdentitySensitive};
#[cfg(feature = "object-model")]
pub use function::{
    DomainOrder, FcnDomain, FcnKind, FcnSpec, LINEAR_SEARCH_THRESHOLD, LookupStrategy,
    layout_sort_stops, tlc_order,
};
#[cfg(feature = "object-model")]
pub use list::{List, Part, Prehashed, hash_part_hashes, hash_parts, mix};
#[cfg(feature = "object-model")]
pub use memory::{
    ADMIT_FROM, BudgetedDeque, BudgetedString, BudgetedVec, Gate, Held, MemoryLimit, held,
};
#[cfg(feature = "object-model")]
pub use obligation::{Carried, Evidence, Facts, Obligation, ObligationSet, Site, Unmet};
#[cfg(feature = "object-model")]
pub use runtime::{Normalization, RuntimeClass, SetSource, flat_comparable, module_argument};
#[cfg(feature = "object-model")]
pub use val::{
    Budget, Cancel, Cutoff, Dom, Items, Kind, Lazy, LazyEval, LazyFilterId, LazyFunId, LazySet,
    Listed, Origin, RecordForm, TICKS_PER_CLOCK, TICKS_PER_MEMORY, Value, Walk, check_diagnostic,
    cmp, definitely_non_enumerable, eq, failed_filter_error, fingerprinted, finite, finite_val,
    fun_sorted, holds_multi_field_record, holds_unlisted_union, holds_unsorted, is_empty_reducible,
    is_reducible, is_set_enum, is_unlisted, lazy_len, materialize, member, model_type, same,
    set_enum_items, set_len, sort_dedup_with, storage_sort_stops, strictly_sorted, subset_at,
    subseteq, tlc_enumerable, tlc_is_empty, tlc_size, try_sort_by, union_finite,
    union_walk_refused, unprintable_initial, unsorted_enum, unsorted_error, walkable,
};
#[cfg(feature = "object-model")]
pub use warpspec_sema::{Atom, Interner};
