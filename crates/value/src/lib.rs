//! Canonical TLA+ values: the one value core that the compiler, the interned arena of
//! `warpspec-intern` (and so every runner) and the boundary from TLC's object model share
//!
//! A canonical value is an immutable mathematical value in one normalized form, built only
//! through checked constructors, so a value proves its own representation valid and a
//! comparison proves its operands interchangeable. This crate has no dependencies.
//!
//! - [`canon`]: canonical values in any [`canon::Store`], their sorts ([`canon::Sort`]), the
//!   checked collections every compound value is built from ([`canon::CheckedSet`],
//!   [`canon::CheckedGraph`], [`canon::CheckedFields`]), comparison of proven-comparable
//!   operands ([`canon::ComparablePair`]), TLC's operators and printing, and owned values
//!   ([`canon::CanonValue`]) over an immutable table of ranked names ([`canon::NameTable`])
//! - [`error`]: evaluation fault taxonomy (`Fault`), its typed TLC exception classes
//!   (`FaultClass`, `TlcException`), and the split of a failure by who owns the answer
//!   (`Failure`): a TLC error (`TlcError`), a refusal (`Refusal`) or a stop (`ResourceStop`),
//!   so code that catches TLC's errors cannot take a refusal or a stop for one
//!   (`Failure::catch`)
//! - [`integer`]: TLC's checked integer arithmetic
//! - [`kind`]: TLC value-kind clash table (`Top`, `Clash`, `clash`), set representation lattice
//!   (`SetRep`), and canonical enumeration limits
//! - [`operation`]: what TLC's function and set classes do with a lookup, `DOMAIN`, `EXCEPT` or a
//!   walk, which a canonical value does not show
//! - [`text`]: record field names and string literals as TLC prints them

#![warn(clippy::fn_params_excessive_bools, clippy::struct_excessive_bools)]

mod bmp;
pub mod canon;
pub mod entries;
pub mod error;
pub mod integer;
pub mod kind;
pub mod operation;
pub mod text;

pub use error::{
    ArithmeticFault, Failure, Fault, FaultClass, MessageProvenance, NoAnswer, R, Refusal,
    ResourceStop, TlcError, TlcException, too_many_elements, undefined_identifier,
};
pub use kind::{
    Clash, DEFAULT_MAX_SET_SIZE, HasSetRep, LIST_LIMIT, LISTED_SUBSET_BASE, MAX_LISTED,
    MAX_SUBSET_BASE, SetRep, Top, VALUE_VEC_INITIAL, clash, value_vec_limit,
};
pub use text::{is_name, str_lit, write_str_lit};
