//! Typed IR construction API for building [`crate::ir::Module`] directly without formatting
//! or re-parsing Rust source text.
//!
//! Callers construct constants, static tables, functions, typed expressions, structured
//! control flow, liveness modules, and [`crate::meta::ModelMeta`] through two complementary
//! layers:
//!
//! - **Compile-time typed handles** ([`TypedVal<T>`], [`TypedLocal<T>`], [`TypedPlace<T>`])
//!   for scalar primitives (`bool`, `i8`..`i128`, `u8`..`u128`, `()`), where Rust's type
//!   checker rejects mismatched widths, signedness, or non-boolean conditions at compile time.
//! - **Dynamic-shape typed handles** ([`StagedVal`], [`StagedLocal`], [`StagedPlace`],
//!   [`StagedArg`]) for values whose array length, tuple arity, or integer width is chosen at
//!   generation time (such as `[u64; W]` states, sparse sets, and packed records), validated
//!   against [`Ty`](crate::ir::Ty) on every construction step.
//!
//! Every packed ABI constant and bit-field helper reads its layout from `warpspec_abi`, and
//! every builder index check saturates or returns [`BuildError`] instead of silently wrapping.
//!
//! Every expression family a lowering needs has a direct primitive, so no value's type ever
//! comes from surrounding Rust text:
//!
//! - Value-producing control flow: [`BlockBuilder::switch_val`] (a `match` as a value, any
//!   [`Ty`](crate::ir::Ty) including wide arrays and tuples), [`BlockBuilder::if_val`] (only the branch taken
//!   runs), [`BlockBuilder::block_val`] and [`BlockBuilder::loop_val`].
//! - Effect-only control flow: [`BlockBuilder::switch_unit`] (arms that fall through),
//!   [`BlockBuilder::guard`] and [`BlockBuilder::unwrap_ok`] (fault and disabled-action
//!   propagation) and [`BlockBuilder::for_range_val`].
//! - Pattern tests: [`BlockBuilder::matches`] (`matches!` patterns with ranges) as a `Bool`.
//!
//! A value block leaves only through its own label: C-family backends build it as a lambda,
//! so a `return`, `break` or `continue` inside it cannot reach the function or loop around
//! it, and the builder refuses one. A fault raised inside a value expression therefore
//! leaves the block with a value through the label [`BlockBuilder::expr_block`] or
//! [`ValueSwitchBuilder::label`] hands out, for the statements after it to test, or the
//! faulting part is built as statements before the expression.
//! - Evaluate-once temporaries ([`BlockBuilder::once`]) for helpers that read an operand more
//!   than once, and reads through a place ([`StagedPlace::get`]). A helper that binds an
//!   operand which may call or fault does so inside a value block at the operand's own
//!   position, so the operand still runs only where it is evaluated (behind a short-circuit
//!   or in the branch a select takes) and after the operands left of it.
//! - [`words`]: the generator's wide carriers (`u64`, `u128`, `[u64; n]`) with their bitwise,
//!   shift, field, mask and conversion operations.
//! - [`state`]: packed state leaves of a `[u64; W]` state of any width, read, written in
//!   place and packed from scratch.
//!
//! [`StagedVal`] and [`StagedPlace`] refuse literal indices past an array, literal zero
//! divisors and literal shifts outside the operand's width as they are built. [`TypedVal`]
//! arithmetic does not look at its operands' values.

mod block;
mod enclosing;
mod error;
mod flow;
mod function;
mod metadata;
mod module;
mod names;
mod owner;
mod staged;
mod switch;
mod typed;

pub mod abi;
pub mod state;
pub mod words;

pub use block::{BlockBuilder, LabelHandle};
pub use error::{BuildError, BuildResult};
pub use function::FnBuilder;
pub use metadata::const_val_matches_ty;
pub use module::{LiveBuilder, ModuleBuilder};
pub use names::{INVALID_VISIT, invariant_entry};
pub use staged::{ConstRef, StagedArg, StagedLocal, StagedPlace, StagedVal};
pub use switch::{CasePat, SwitchBuilder, UnitSwitchBuilder, ValueSwitchBuilder};
pub use typed::{IntType, IrType, SignedInt, TypedLocal, TypedPlace, TypedVal};

pub(crate) use flow::{block_diverges, func_has_sink_pruned, reachable_stmts};
pub(crate) use metadata::{declares_runner, runner_metadata, validate_meta_consts};
pub(crate) use names::{
    is_non_live_model_hook, is_reserved_meta_item, is_rust_keyword, is_valid_ident,
};

#[cfg(kani)]
mod growth_proofs;
