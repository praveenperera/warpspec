//! Canonical TLC TLA+ value core shared across `warpspec-interp` and `warpspec-gen`.
//!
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

pub mod cbor;
pub mod draw;
pub mod error;
pub mod integer;
pub mod kind;
pub mod list;
pub mod memory;
pub mod obligation;
pub mod val;

pub use error::{
    ArithmeticFault, DeferredFault, EVAL_ERROR, EvalErrorKind, Fault, FaultClass, MODULE_MARK, R,
    Refusal, TlcException, eval_error, eval_message, module_error, undefined_identifier, unmarked,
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
pub use val::{
    Budget, Cancel, Cutoff, Dom, Items, Kind, Lazy, LazyEval, LazyFilterId, LazyFunId, LazySet,
    Listed, Origin, TICKS_PER_CLOCK, TICKS_PER_MEMORY, Value, Walk, cmp, definitely_non_enumerable,
    eq, failed_filter_error, fingerprinted, finite, finite_val, formatting_raises_core, fun_sorted,
    holds_multi_field_record, holds_unlisted_union, holds_unsorted, is_empty_reducible,
    is_reducible, is_set_enum, is_unlisted, lazy_len, materialize, member, model_type, same,
    set_enum_items, set_len, sort_dedup_with, strictly_sorted, subset_at, subseteq, tlc_enumerable,
    tlc_is_empty, tlc_size, try_sort_by, union_finite, union_walk_refused, unprintable_initial,
    unsorted_enum, unsorted_error, walkable, write_str_lit,
};
pub use warpspec_sema::{Atom, Interner};

/// A field whose record and string-domain function have the same TLC text
pub fn external_field(name: &str) -> R<&str> {
    if warpspec_intern::is_name(name) {
        Ok(name)
    } else {
        Err(Fault::unsupported(format!(
            "an external record field {name:?} that TLC prints differently from a function key"
        )))
    }
}
