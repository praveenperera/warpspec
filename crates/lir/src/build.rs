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
//!   against [`Ty`] on every construction step.
//!
//! Every packed ABI constant and bit-field helper reads its layout from `warpspec_abi`, and
//! every builder index check saturates or returns [`BuildError`] instead of silently wrapping.
//!
//! Every expression family a lowering needs has a direct primitive, so no value's type ever
//! comes from surrounding Rust text:
//!
//! - Value-producing control flow: [`BlockBuilder::switch_val`] (a `match` as a value, any
//!   [`Ty`] including wide arrays and tuples), [`BlockBuilder::if_val`] (only the branch taken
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

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;
use std::marker::PhantomData;
use std::ops::Bound;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::budget::{BudgetExceeded, NodeBudget};
use crate::ir::{
    ArenaFn, Arg, Arm, BinOp, Block, Const, ConstVal, Expr, ExprKind, Func, HostFn, Int, Intern,
    Intrinsic, Label, Live, Liveness, Local, LocalDecl, Meta, Module, Param, Pass, Place,
    PrunedTrace, SinkCall, Stmt, Table, Ty, UnOp,
};
use crate::meta::{self, ModelMeta};

pub mod state;
pub mod words;

/// Error returned when constructing malformed or ill-typed IR through the builder API.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// The model exhausted its expansion budget
    Budget(BudgetExceeded),
    InvalidIdent(String),
    DuplicateConst(String),
    DuplicateFunc(String),
    UnknownConst(String),
    UnknownFunc(String),
    UndefinedFunc(String),
    SignatureMismatch {
        func: String,
        detail: String,
    },
    TypeMismatch {
        context: &'static str,
        expected: String,
        found: Ty,
    },
    ArityMismatch {
        context: String,
        expected: usize,
        found: usize,
    },
    IntOutOfRange {
        ty: Int,
        value: i128,
    },
    InvalidConstVal {
        name: String,
        ty: Ty,
    },
    FieldOutOfBounds {
        index: u32,
        len: usize,
    },
    WriteThroughSharedRef {
        local: String,
    },
    MissingSink {
        context: String,
    },
    InvalidPass {
        func: String,
        param: usize,
        detail: &'static str,
    },
    InvalidSwitch(String),
    InvalidLabel(Label),
    ForeignLocal(String),
    ForeignConst(String),
    OutOfScopeLocal(String),
    ControlFlowCrossing(&'static str),
    MissingReturn {
        func: String,
        ret: Ty,
    },
    CapacityOverflow(&'static str),
    InvalidLiveness(String),
    /// A staged expression outside the builder's supported vocabulary
    UnsupportedExpression(String),
    InvalidMeta(String),
    /// A literal index past the end of a fixed-length array
    IndexOutOfBounds {
        index: u64,
        len: u64,
    },
    /// A literal zero divisor, which the IR leaves undefined
    DivisionByZero(&'static str),
    /// A literal shift amount outside `0..bits`, which the IR would silently mask
    ShiftOutOfRange {
        amount: i128,
        bits: u32,
    },
    /// A packed leaf or wide carrier whose bits do not fit where they are placed
    InvalidLayout(String),
    /// A finished module the verifier refuses
    Unverified(crate::verify::VerifyError),
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Budget(e) => write!(f, "model expansion needs {} nodes", e.size),
            Self::InvalidIdent(name) => write!(f, "invalid IR identifier `{name}`"),
            Self::DuplicateConst(name) => write!(f, "duplicate constant `{name}`"),
            Self::DuplicateFunc(name) => write!(f, "duplicate function `{name}`"),
            Self::UnknownConst(name) => write!(f, "unknown constant `{name}`"),
            Self::UnknownFunc(name) => write!(f, "unknown function `{name}`"),
            Self::UndefinedFunc(name) => {
                write!(f, "declared function `{name}` was never defined")
            }
            Self::SignatureMismatch { func, detail } => {
                write!(f, "signature mismatch for `{func}`: {detail}")
            }
            Self::TypeMismatch {
                context,
                expected,
                found,
            } => write!(f, "{context}: expected {expected}, found {found:?}"),
            Self::ArityMismatch {
                context,
                expected,
                found,
            } => write!(
                f,
                "{context}: expected {expected} argument(s), found {found}"
            ),
            Self::IntOutOfRange { ty, value } => {
                write!(f, "integer literal {value} is out of range for {ty:?}")
            }
            Self::InvalidConstVal { name, ty } => {
                write!(f, "constant `{name}` value does not match type {ty:?}")
            }
            Self::FieldOutOfBounds { index, len } => {
                write!(f, "tuple field {index} out of bounds for arity {len}")
            }
            Self::WriteThroughSharedRef { local } => {
                write!(f, "cannot mutate through shared reference `{local}`")
            }
            Self::MissingSink { context } => {
                write!(f, "{context}: enclosing function has no sink")
            }
            Self::InvalidPass {
                func,
                param,
                detail,
            } => write!(f, "call to `{func}` parameter {param}: {detail}"),
            Self::InvalidSwitch(msg) => write!(f, "invalid switch: {msg}"),
            Self::InvalidLabel(l) => write!(f, "invalid label {}", l.0),
            Self::ForeignLocal(name) => {
                write!(f, "local handle `{name}` belongs to a different function")
            }
            Self::ForeignConst(name) => {
                write!(f, "constant handle `{name}` belongs to a different module")
            }
            Self::OutOfScopeLocal(name) => {
                write!(f, "local handle `{name}` is out of lexical scope")
            }
            Self::ControlFlowCrossing(msg) => write!(f, "invalid control flow: {msg}"),
            Self::MissingReturn { func, ret } => write!(
                f,
                "function `{func}` with return type `{ret:?}` may fall through without returning"
            ),
            Self::CapacityOverflow(what) => write!(f, "IR builder capacity overflow: {what}"),
            Self::InvalidLiveness(msg) => write!(f, "invalid liveness tables: {msg}"),
            Self::UnsupportedExpression(msg) => write!(f, "unsupported staged scalar: {msg}"),
            Self::InvalidMeta(msg) => write!(f, "inconsistent module metadata: {msg}"),
            Self::Unverified(e) => write!(f, "a module the verifier refuses: {e}"),
            Self::IndexOutOfBounds { index, len } => {
                write!(f, "index {index} out of bounds for array of length {len}")
            }
            Self::DivisionByZero(context) => write!(f, "{context}: literal zero divisor"),
            Self::ShiftOutOfRange { amount, bits } => {
                write!(
                    f,
                    "shift amount {amount} out of range for a {bits}-bit operand"
                )
            }
            Self::InvalidLayout(msg) => write!(f, "invalid packed layout: {msg}"),
        }
    }
}

impl std::error::Error for BuildError {}

/// Result type returned by checked IR builder operations.
pub type BuildResult<T> = Result<T, BuildError>;

/// Whether `name` is a Rust strict or reserved keyword (through Edition 2024).
pub(crate) fn is_rust_keyword(name: &str) -> bool {
    matches!(
        name,
        "as" | "async"
            | "await"
            | "break"
            | "const"
            | "continue"
            | "crate"
            | "dyn"
            | "else"
            | "enum"
            | "extern"
            | "false"
            | "fn"
            | "for"
            | "gen"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mod"
            | "move"
            | "mut"
            | "pub"
            | "ref"
            | "return"
            | "self"
            | "Self"
            | "static"
            | "struct"
            | "super"
            | "trait"
            | "true"
            | "type"
            | "unsafe"
            | "use"
            | "where"
            | "while"
            | "abstract"
            | "become"
            | "box"
            | "do"
            | "final"
            | "macro"
            | "override"
            | "priv"
            | "try"
            | "typeof"
            | "unsized"
            | "virtual"
            | "yield"
            | "_"
    )
}

/// Whether `name` is a valid ASCII Rust identifier and not a Rust keyword.
pub(crate) fn is_valid_ident(name: &str) -> bool {
    let mut bytes = name.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    if !bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return false;
    }
    !is_rust_keyword(name)
}

/// Whether `name` is a reserved top-level model metadata item (`State`, `Sink`, `INIT`,
/// `INVARIANT_NAMES`, etc.) that a function name may not collide with.
pub(crate) fn is_reserved_meta_item(name: &str) -> bool {
    matches!(
        name,
        "W" | "State"
            | "Sink"
            | "INIT"
            | "INIT_GENERATED"
            | "CHECK_DEADLOCK"
            | "INVARIANT_NAMES"
            | "INV_EVAL_ERROR"
            | "INV_OVERFLOW"
            | "VIEW"
            | "INIT_ERROR"
            | "INV_ONE_CODE"
            | "DENSE_KEY_BITS"
            | "INIT_EVAL_ERROR"
            | "INIT_GENERATION"
            | "INIT_CONSTRAINT_ERROR"
            | "INIT_PRUNED"
            | "INIT_AT"
            | "HAS_PRUNED_CHECKS"
            | "PRUNED_PROPERTY"
            | "PRUNED_TRUNCATED"
            | "RT_ONE_WORKER"
            | "RT_PRINTS"
            | "load"
            | "store"
            | "slot_of"
            | "successors_inline"
    )
}

/// Whether `name` is a safety, traced, runtime, or symmetry model hook that must never be
/// defined inside `mod live` / `Live::funcs` (since backends like Cranelift look up optional
/// model hooks across `Module::func`).
pub(crate) fn is_non_live_model_hook(name: &str) -> bool {
    matches!(
        name,
        "successors"
            | "invariants_hold"
            | "invariant_failed"
            | "fingerprint"
            | "enabled"
            | "build"
            | "cursor_done"
            | "fault"
            | "pruned"
            | "pruned_var"
            | "init_pruned_var"
            | "rt_start"
            | "canon"
    ) || name
        .strip_prefix("pruned_")
        .is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
}

/// Validates that `live_state` and `live_step` exist inside `live.funcs` with the expected
/// liveness runner signatures.
fn validate_live_hooks(live: &Live, words: u64) -> BuildResult<()> {
    let words_ty = |n: u64| Ty::Array(Box::new(Ty::Int(Int::U64)), n);
    let state_ty = (words > 0).then(|| words_ty(words));
    let check_hook = |name: &str, expected_params: Vec<(Pass, Option<Ty>)>| -> BuildResult<()> {
        let Some(f) = live.funcs.iter().find(|f| f.name == name) else {
            return Err(BuildError::InvalidLiveness(format!(
                "lowered liveness module is missing `{name}`"
            )));
        };
        if f.sink || f.ret != Ty::Int(Int::U32) || f.params.len() != expected_params.len() {
            return Err(BuildError::InvalidLiveness(format!(
                "`{name}` does not match the liveness runner signature"
            )));
        }
        for (p, (want_pass, want_ty)) in f.params.iter().zip(expected_params) {
            let Some(decl) = f.locals.get(p.local.0 as usize) else {
                return Err(BuildError::InvalidLiveness(format!(
                    "`{name}` parameter local {} is out of range",
                    p.local.0
                )));
            };
            let actual_ty = &decl.ty;
            if p.pass != want_pass {
                return Err(BuildError::InvalidLiveness(format!(
                    "`{name}` parameter pass mode does not match the liveness runner signature"
                )));
            }
            match want_ty {
                Some(wt) if actual_ty != &wt => {
                    return Err(BuildError::InvalidLiveness(format!(
                        "`{name}` parameter type {actual_ty:?} does not match expected {wt:?}"
                    )));
                }
                None if !matches!(actual_ty.array(), Some((Ty::Int(Int::U64), _))) => {
                    return Err(BuildError::InvalidLiveness(format!(
                        "`{name}` state parameter must be `[u64; W]`, found {actual_ty:?}"
                    )));
                }
                _ => {}
            }
        }
        Ok(())
    };
    for f in &live.funcs {
        if is_non_live_model_hook(&f.name) {
            return Err(BuildError::InvalidLiveness(format!(
                "liveness function `{}` may not use a safety/model hook name",
                f.name
            )));
        }
    }
    check_hook(
        "live_state",
        vec![
            (Pass::Ref, state_ty.clone()),
            (Pass::Value, Some(Ty::Bool)),
            (Pass::RefMut, Some(words_ty(live.state_words()))),
        ],
    )?;
    check_hook(
        "live_step",
        vec![
            (Pass::Ref, state_ty.clone()),
            (Pass::Ref, state_ty),
            (Pass::Value, Some(Ty::Bool)),
            (Pass::RefMut, Some(words_ty(live.step_words()))),
        ],
    )?;
    Ok(())
}

/// Validates that `val` matches `ty` recursively, including integer ranges and aggregate shapes.
pub fn const_val_matches_ty(val: &ConstVal, ty: &Ty) -> bool {
    match (val, ty) {
        (ConstVal::Int(v), Ty::Int(i)) => i.wrap(*v) == *v,
        (ConstVal::Bool(_), Ty::Bool) => true,
        (ConstVal::Array(vs), Ty::Array(elem, n)) => {
            vs.len() as u64 == *n && vs.iter().all(|v| const_val_matches_ty(v, elem))
        }
        (ConstVal::Tuple(vs), Ty::Tuple(ts)) => {
            vs.len() == ts.len() && vs.iter().zip(ts).all(|(v, t)| const_val_matches_ty(v, t))
        }
        _ => false,
    }
}

/// Validates that any explicit module constant mirroring a [`Meta`] field agrees with `meta`.
///
/// Returns `Err((const_name, const_ty))` on the first mismatch.
pub(crate) fn validate_meta_consts(consts: &[Const], meta: &Meta) -> Result<(), (String, Ty)> {
    for c in consts {
        let mismatch = match (c.name.as_str(), &c.value) {
            ("W", ConstVal::Int(v)) if meta.words > 0 => {
                c.ty != Ty::Int(Int::U64) || *v != i128::from(meta.words)
            }
            ("W", _) if meta.words > 0 => true,
            ("INIT_GENERATED", ConstVal::Int(v)) => {
                c.ty != Ty::Int(Int::U64) || *v != i128::from(meta.init_generated)
            }
            ("INIT_GENERATED", _) => true,
            // `INIT`, `INIT_PRUNED`, `INIT_AT`, `INVARIANT_NAMES`, `INIT_EVAL_ERROR`, and
            // `INIT_CONSTRAINT_ERROR` are owned by `Meta`, not `Module::consts` (and are not
            // registered as addressable constants).
            (
                "INIT"
                | "INIT_PRUNED"
                | "INIT_AT"
                | "INVARIANT_NAMES"
                | "INIT_EVAL_ERROR"
                | "INIT_GENERATION"
                | "INIT_CONSTRAINT_ERROR",
                _,
            ) => true,
            ("CHECK_DEADLOCK", ConstVal::Bool(b)) => *b != meta.check_deadlock,
            ("CHECK_DEADLOCK", _) => true,
            ("INV_EVAL_ERROR", ConstVal::Int(v)) => {
                c.ty != Ty::Int(Int::U32) || *v != i128::from(meta.inv_eval_error)
            }
            ("INV_EVAL_ERROR", _) => true,
            ("INV_OVERFLOW", ConstVal::Int(v)) => {
                c.ty != Ty::Int(Int::U32) || *v != i128::from(meta.inv_overflow)
            }
            ("INV_OVERFLOW", _) => true,
            ("VIEW", ConstVal::Bool(b)) => *b != meta.view,
            ("VIEW", _) => true,
            ("INIT_ERROR", ConstVal::Bool(b)) => *b != meta.view_init_error(),
            ("INIT_ERROR", _) => true,
            ("INV_ONE_CODE", ConstVal::Bool(b)) => *b != meta.inv_one_code,
            ("INV_ONE_CODE", _) => true,
            ("DENSE_KEY_BITS", ConstVal::Int(v)) => {
                c.ty != Ty::Int(Int::U32) || *v != i128::from(meta.dense_key_bits)
            }
            ("DENSE_KEY_BITS", _) => true,
            ("HAS_PRUNED_CHECKS", ConstVal::Bool(b)) => *b != meta.pruned_checks,
            ("HAS_PRUNED_CHECKS", _) => true,
            ("PRUNED_PROPERTY", ConstVal::Int(v)) if meta.pruned_lowered => {
                c.ty != Ty::Int(Int::U32) || *v != i128::from(meta.pruned_property)
            }
            ("PRUNED_PROPERTY", _) if meta.pruned_lowered => true,
            ("PRUNED_TRUNCATED", ConstVal::Int(v)) if meta.pruned_lowered => {
                c.ty != Ty::Int(Int::U32) || *v != i128::from(meta.pruned_truncated)
            }
            ("PRUNED_TRUNCATED", _) if meta.pruned_lowered => true,
            ("RT_ONE_WORKER", ConstVal::Bool(b)) => *b != meta.one_worker,
            ("RT_ONE_WORKER", _) => true,
            ("RT_PRINTS", ConstVal::Bool(b)) => *b != meta.prints,
            ("RT_PRINTS", _) => true,
            _ => false,
        };
        if mismatch {
            return Err((c.name.clone(), c.ty.clone()));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Compile-time scalar type markers
// ---------------------------------------------------------------------------

mod sealed {
    pub trait Sealed {}
    impl Sealed for bool {}
    impl Sealed for i8 {}
    impl Sealed for i16 {}
    impl Sealed for i32 {}
    impl Sealed for i64 {}
    impl Sealed for i128 {}
    impl Sealed for u8 {}
    impl Sealed for u16 {}
    impl Sealed for u32 {}
    impl Sealed for u64 {}
    impl Sealed for u128 {}
    impl Sealed for () {}
}

/// Rust primitive type with a static [`Ty`] mapping for compile-time typed IR handles.
pub trait IrType: sealed::Sealed + Copy + 'static {
    fn ir_ty() -> Ty;
    fn into_lit_kind(self) -> ExprKind;
}

/// Rust integer primitive type with a static [`Int`] mapping.
pub trait IntType: IrType {
    const INT: Int;
    fn into_ir_bits(self) -> i128;
}

/// Signed Rust integer primitive type (supports [`TypedVal::abs`]).
pub trait SignedInt: IntType {}

impl IrType for bool {
    fn ir_ty() -> Ty {
        Ty::Bool
    }
    fn into_lit_kind(self) -> ExprKind {
        ExprKind::Bool(self)
    }
}

impl IrType for () {
    fn ir_ty() -> Ty {
        Ty::Unit
    }
    fn into_lit_kind(self) -> ExprKind {
        ExprKind::Tuple(Vec::new())
    }
}

macro_rules! impl_int_type {
    ($rust_ty:ty, $ir_int:expr) => {
        impl IrType for $rust_ty {
            fn ir_ty() -> Ty {
                Ty::Int($ir_int)
            }
            fn into_lit_kind(self) -> ExprKind {
                ExprKind::Int($ir_int.wrap(self as i128))
            }
        }
        impl IntType for $rust_ty {
            const INT: Int = $ir_int;
            fn into_ir_bits(self) -> i128 {
                self as i128
            }
        }
    };
}

impl_int_type!(i8, Int::I8);
impl_int_type!(i16, Int::I16);
impl_int_type!(i32, Int::I32);
impl_int_type!(i64, Int::I64);
impl_int_type!(i128, Int::I128);
impl_int_type!(u8, Int::U8);
impl_int_type!(u16, Int::U16);
impl_int_type!(u32, Int::U32);
impl_int_type!(u64, Int::U64);
impl_int_type!(u128, Int::U128);

impl SignedInt for i8 {}
impl SignedInt for i16 {}
impl SignedInt for i32 {}
impl SignedInt for i64 {}
impl SignedInt for i128 {}

/// Ownership tag for a single ID domain (function-local or module-constant).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IdOwner {
    None,
    Id(u64),
    Conflict,
}

impl IdOwner {
    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, x) | (x, Self::None) => x,
            (Self::Id(a), Self::Id(b)) if a == b => Self::Id(a),
            _ => Self::Conflict,
        }
    }
}

/// Tracks which [`FnBuilder`] owns embedded locals and which [`ModuleBuilder`] owns embedded
/// `ConstRef` handles in an expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ValOwner {
    fn_id: IdOwner,
    mod_id: IdOwner,
}

impl ValOwner {
    const NONE: Self = Self {
        fn_id: IdOwner::None,
        mod_id: IdOwner::None,
    };
    const CONFLICT: Self = Self {
        fn_id: IdOwner::Conflict,
        mod_id: IdOwner::None,
    };

    const fn for_fn(id: u64) -> Self {
        Self {
            fn_id: IdOwner::Id(id),
            mod_id: IdOwner::None,
        }
    }

    const fn for_mod(id: u64) -> Self {
        Self {
            fn_id: IdOwner::None,
            mod_id: IdOwner::Id(id),
        }
    }

    fn merge(self, other: Self) -> Self {
        Self {
            fn_id: self.fn_id.merge(other.fn_id),
            mod_id: self.mod_id.merge(other.mod_id),
        }
    }
}

static NEXT_FN_ID: AtomicU64 = AtomicU64::new(1);
static NEXT_MOD_ID: AtomicU64 = AtomicU64::new(1);

fn alloc_fn_id() -> BuildResult<u64> {
    let id = NEXT_FN_ID.fetch_add(1, Ordering::Relaxed);
    if id == 0 || id == u64::MAX {
        return Err(BuildError::CapacityOverflow(
            "function builder IDs exhausted",
        ));
    }
    Ok(id)
}

fn alloc_mod_id() -> u64 {
    NEXT_MOD_ID.fetch_add(1, Ordering::Relaxed)
}

/// A compile-time typed expression handle wrapping an [`Expr`] guaranteed to have type `T`.
#[derive(Clone, Debug, PartialEq)]
pub struct TypedVal<T: IrType> {
    expr: Expr,
    owner: ValOwner,
    _marker: PhantomData<T>,
}

impl<T: IrType> TypedVal<T> {
    /// Constructs a compile-time typed literal (`bool`, integer, or `()`).
    pub fn lit(v: T) -> Self {
        Self::new_unchecked(v.into_lit_kind(), ValOwner::NONE)
    }

    fn new_unchecked(kind: ExprKind, owner: ValOwner) -> Self {
        Self {
            expr: Expr {
                kind,
                ty: T::ir_ty(),
            },
            owner,
            _marker: PhantomData,
        }
    }

    /// Narrows a dynamically typed [`StagedVal`] to `TypedVal<T>`, checking its [`Ty`].
    pub fn from_val(val: StagedVal) -> BuildResult<Self> {
        let expected = T::ir_ty();
        if val.expr.ty != expected {
            return Err(BuildError::TypeMismatch {
                context: "TypedVal::from_val",
                expected: format!("{expected:?}"),
                found: val.expr.ty,
            });
        }
        Ok(Self {
            expr: val.expr,
            owner: val.owner,
            _marker: PhantomData,
        })
    }

    /// Converts into a dynamically typed [`StagedVal`].
    pub fn into_val(self) -> StagedVal {
        StagedVal {
            expr: self.expr,
            owner: self.owner,
        }
    }

    /// Extracts the underlying [`Expr`].
    pub fn into_expr(self) -> Expr {
        self.expr
    }

    /// Borrows the underlying [`Expr`].
    pub fn as_expr(&self) -> &Expr {
        &self.expr
    }

    pub fn eq(self, rhs: Self) -> TypedVal<bool> {
        TypedVal::new_unchecked(
            ExprKind::Binary(BinOp::Eq, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn ne(self, rhs: Self) -> TypedVal<bool> {
        TypedVal::new_unchecked(
            ExprKind::Binary(BinOp::Ne, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn lt(self, rhs: Self) -> TypedVal<bool> {
        TypedVal::new_unchecked(
            ExprKind::Binary(BinOp::Lt, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn le(self, rhs: Self) -> TypedVal<bool> {
        TypedVal::new_unchecked(
            ExprKind::Binary(BinOp::Le, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn gt(self, rhs: Self) -> TypedVal<bool> {
        TypedVal::new_unchecked(
            ExprKind::Binary(BinOp::Gt, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn ge(self, rhs: Self) -> TypedVal<bool> {
        TypedVal::new_unchecked(
            ExprKind::Binary(BinOp::Ge, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }
}

impl TypedVal<()> {
    pub fn unit() -> Self {
        Self::new_unchecked(ExprKind::Tuple(Vec::new()), ValOwner::NONE)
    }
}

impl TypedVal<bool> {
    pub fn logical_not(self) -> Self {
        Self::new_unchecked(ExprKind::Unary(UnOp::Not, Box::new(self.expr)), self.owner)
    }

    pub fn and(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::And, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn or(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::Or, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn bit_and(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::BitAnd, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn bit_or(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::BitOr, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn bit_xor(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::BitXor, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    /// Casts `bool` to an integer (`0` or `1`).
    pub fn cast<U: IntType>(self) -> TypedVal<U> {
        TypedVal::new_unchecked(ExprKind::Cast(Box::new(self.expr)), self.owner)
    }

    /// Conditional selection (`if self { then_val } else { else_val }`), short-circuiting.
    pub fn select<U: IrType>(self, then_val: TypedVal<U>, else_val: TypedVal<U>) -> TypedVal<U> {
        TypedVal::new_unchecked(
            ExprKind::Select(
                Box::new(self.expr),
                Box::new(then_val.expr),
                Box::new(else_val.expr),
            ),
            self.owner.merge(then_val.owner).merge(else_val.owner),
        )
    }

    /// Conditional selection over dynamically typed [`StagedVal`]s of identical type.
    pub fn select_val(self, then_val: StagedVal, else_val: StagedVal) -> BuildResult<StagedVal> {
        StagedVal::select(self.into_val(), then_val, else_val)
    }
}

impl std::ops::Not for TypedVal<bool> {
    type Output = Self;
    fn not(self) -> Self {
        self.logical_not()
    }
}

impl std::ops::BitAnd for TypedVal<bool> {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self {
        self.bit_and(rhs)
    }
}

impl std::ops::BitOr for TypedVal<bool> {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self {
        self.bit_or(rhs)
    }
}

impl std::ops::BitXor for TypedVal<bool> {
    type Output = Self;
    fn bitxor(self, rhs: Self) -> Self {
        self.bit_xor(rhs)
    }
}

impl<T: IntType> TypedVal<T> {
    pub fn wrapping_add(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::Add, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn wrapping_sub(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::Sub, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn wrapping_mul(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::Mul, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn div_trunc(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::Div, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn rem_trunc(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::Rem, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn bit_and(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::BitAnd, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn bit_or(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::BitOr, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn bit_xor(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::BitXor, Box::new(self.expr), Box::new(rhs.expr)),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn bit_not(self) -> Self {
        Self::new_unchecked(
            ExprKind::Unary(UnOp::BitNot, Box::new(self.expr)),
            self.owner,
        )
    }

    pub fn wrapping_neg(self) -> Self {
        Self::new_unchecked(ExprKind::Unary(UnOp::Neg, Box::new(self.expr)), self.owner)
    }

    pub fn shift_left<U: IntType>(self, amount: TypedVal<U>) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::Shl, Box::new(self.expr), Box::new(amount.expr)),
            self.owner.merge(amount.owner),
        )
    }

    pub fn shift_right<U: IntType>(self, amount: TypedVal<U>) -> Self {
        Self::new_unchecked(
            ExprKind::Binary(BinOp::Shr, Box::new(self.expr), Box::new(amount.expr)),
            self.owner.merge(amount.owner),
        )
    }

    pub fn wrapping_shl(self, amount: TypedVal<u32>) -> Self {
        Self::new_unchecked(
            ExprKind::Intrinsic(Intrinsic::WrappingShl, vec![self.expr, amount.expr]),
            self.owner.merge(amount.owner),
        )
    }

    pub fn wrapping_shr(self, amount: TypedVal<u32>) -> Self {
        Self::new_unchecked(
            ExprKind::Intrinsic(Intrinsic::WrappingShr, vec![self.expr, amount.expr]),
            self.owner.merge(amount.owner),
        )
    }

    pub fn div_euclid(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Intrinsic(Intrinsic::DivEuclid, vec![self.expr, rhs.expr]),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn rem_euclid(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Intrinsic(Intrinsic::RemEuclid, vec![self.expr, rhs.expr]),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn min(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Intrinsic(Intrinsic::Min, vec![self.expr, rhs.expr]),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn max(self, rhs: Self) -> Self {
        Self::new_unchecked(
            ExprKind::Intrinsic(Intrinsic::Max, vec![self.expr, rhs.expr]),
            self.owner.merge(rhs.owner),
        )
    }

    pub fn count_ones(self) -> TypedVal<u32> {
        TypedVal::new_unchecked(
            ExprKind::Intrinsic(Intrinsic::CountOnes, vec![self.expr]),
            self.owner,
        )
    }

    pub fn trailing_zeros(self) -> TypedVal<u32> {
        TypedVal::new_unchecked(
            ExprKind::Intrinsic(Intrinsic::TrailingZeros, vec![self.expr]),
            self.owner,
        )
    }

    pub fn leading_zeros(self) -> TypedVal<u32> {
        TypedVal::new_unchecked(
            ExprKind::Intrinsic(Intrinsic::LeadingZeros, vec![self.expr]),
            self.owner,
        )
    }

    pub fn reverse_bits(self) -> Self {
        Self::new_unchecked(
            ExprKind::Intrinsic(Intrinsic::ReverseBits, vec![self.expr]),
            self.owner,
        )
    }

    pub fn cast<U: IntType>(self) -> TypedVal<U> {
        if T::INT == U::INT {
            TypedVal {
                expr: self.expr,
                owner: self.owner,
                _marker: PhantomData,
            }
        } else {
            TypedVal::new_unchecked(ExprKind::Cast(Box::new(self.expr)), self.owner)
        }
    }
}

impl<T: IntType> std::ops::Add for TypedVal<T> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        self.wrapping_add(rhs)
    }
}

impl<T: IntType> std::ops::Sub for TypedVal<T> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self.wrapping_sub(rhs)
    }
}

impl<T: IntType> std::ops::Mul for TypedVal<T> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.wrapping_mul(rhs)
    }
}

impl<T: IntType> std::ops::Div for TypedVal<T> {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        self.div_trunc(rhs)
    }
}

impl<T: IntType> std::ops::Rem for TypedVal<T> {
    type Output = Self;
    fn rem(self, rhs: Self) -> Self {
        self.rem_trunc(rhs)
    }
}

impl<T: IntType> std::ops::BitAnd for TypedVal<T> {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self {
        self.bit_and(rhs)
    }
}

impl<T: IntType> std::ops::BitOr for TypedVal<T> {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self {
        self.bit_or(rhs)
    }
}

impl<T: IntType> std::ops::BitXor for TypedVal<T> {
    type Output = Self;
    fn bitxor(self, rhs: Self) -> Self {
        self.bit_xor(rhs)
    }
}

impl<T: IntType> std::ops::Not for TypedVal<T> {
    type Output = Self;
    fn not(self) -> Self {
        self.bit_not()
    }
}

impl<T: IntType> std::ops::Neg for TypedVal<T> {
    type Output = Self;
    fn neg(self) -> Self {
        self.wrapping_neg()
    }
}

impl<T: IntType, U: IntType> std::ops::Shl<TypedVal<U>> for TypedVal<T> {
    type Output = Self;
    fn shl(self, rhs: TypedVal<U>) -> Self {
        self.shift_left(rhs)
    }
}

impl<T: IntType, U: IntType> std::ops::Shr<TypedVal<U>> for TypedVal<T> {
    type Output = Self;
    fn shr(self, rhs: TypedVal<U>) -> Self {
        self.shift_right(rhs)
    }
}

impl<T: SignedInt> TypedVal<T> {
    pub fn abs(self) -> Self {
        Self::new_unchecked(
            ExprKind::Intrinsic(Intrinsic::Abs, vec![self.expr]),
            self.owner,
        )
    }
}

impl<T: IrType> From<TypedVal<T>> for StagedVal {
    fn from(v: TypedVal<T>) -> Self {
        v.into_val()
    }
}

/// Compile-time typed local variable handle, bound to the [`FnBuilder`] that created it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedLocal<T: IrType> {
    fn_id: u64,
    local: Local,
    name: String,
    shared: bool,
    _marker: PhantomData<T>,
}

impl<T: IrType> TypedLocal<T> {
    pub fn local(&self) -> Local {
        self.local
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn is_shared(&self) -> bool {
        self.shared
    }

    pub fn get(&self) -> TypedVal<T> {
        TypedVal::new_unchecked(ExprKind::Local(self.local), ValOwner::for_fn(self.fn_id))
    }

    pub fn place(&self) -> TypedPlace<T> {
        TypedPlace {
            fn_id: self.fn_id,
            place: Place::Local(self.local),
            root_name: self.name.clone(),
            shared: self.shared,
            _marker: PhantomData,
        }
    }

    pub fn to_staged(&self) -> StagedLocal {
        StagedLocal {
            fn_id: self.fn_id,
            local: self.local,
            name: self.name.clone(),
            ty: T::ir_ty(),
            shared: self.shared,
        }
    }
}

/// Compile-time typed assignable place handle, bound to the [`FnBuilder`] that created it.
#[derive(Clone, Debug, PartialEq)]
pub struct TypedPlace<T: IrType> {
    fn_id: u64,
    place: Place,
    root_name: String,
    shared: bool,
    _marker: PhantomData<T>,
}

impl<T: IrType> TypedPlace<T> {
    pub fn into_staged(self) -> StagedPlace {
        let read = place_read(&self.place, T::ir_ty());
        StagedPlace {
            fn_id: self.fn_id,
            place: self.place,
            ty: T::ir_ty(),
            root_name: self.root_name,
            shared: self.shared,
            index_owner: ValOwner::NONE,
            read,
        }
    }
}

// ---------------------------------------------------------------------------
// Dynamic-shape typed handles (`StagedVal`, `StagedLocal`, `StagedPlace`)
// ---------------------------------------------------------------------------

/// A typed IR expression carrying its [`Ty`], validated on every construction operation.
#[derive(Clone, Debug, PartialEq)]
pub struct StagedVal {
    expr: Expr,
    owner: ValOwner,
}

impl StagedVal {
    /// Wraps a standalone [`Expr`] that references no function-local slots.
    pub fn from_expr(expr: Expr) -> Self {
        let owner = if expr_has_local(&expr) {
            ValOwner::CONFLICT
        } else {
            ValOwner::NONE
        };
        Self { expr, owner }
    }

    pub fn ty(&self) -> &Ty {
        &self.expr.ty
    }

    pub fn into_expr(self) -> Expr {
        self.expr
    }

    pub fn as_expr(&self) -> &Expr {
        &self.expr
    }

    pub fn bool(v: bool) -> Self {
        Self {
            expr: Expr {
                kind: ExprKind::Bool(v),
                ty: Ty::Bool,
            },
            owner: ValOwner::NONE,
        }
    }

    pub fn unit() -> Self {
        Self {
            expr: Expr {
                kind: ExprKind::Tuple(Vec::new()),
                ty: Ty::Unit,
            },
            owner: ValOwner::NONE,
        }
    }

    /// Integer literal wrapped to `ty` (matching [`Int::wrap`]).
    pub fn int_wrapping(ty: Int, value: i128) -> Self {
        Self {
            expr: Expr {
                kind: ExprKind::Int(ty.wrap(value)),
                ty: Ty::Int(ty),
            },
            owner: ValOwner::NONE,
        }
    }

    /// Integer literal verified to be in range for `ty` (for `u128`, negative two's-complement
    /// twins representing values above `i128::MAX` are accepted by [`Int::wrap`]).
    pub fn try_int(ty: Int, value: i128) -> BuildResult<Self> {
        if ty.wrap(value) != value {
            return Err(BuildError::IntOutOfRange { ty, value });
        }
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Int(value),
                ty: Ty::Int(ty),
            },
            owner: ValOwner::NONE,
        })
    }

    pub fn i8(v: i8) -> Self {
        TypedVal::lit(v).into_val()
    }
    pub fn i16(v: i16) -> Self {
        TypedVal::lit(v).into_val()
    }
    pub fn i32(v: i32) -> Self {
        TypedVal::lit(v).into_val()
    }
    pub fn i64(v: i64) -> Self {
        TypedVal::lit(v).into_val()
    }
    pub fn i128(v: i128) -> Self {
        TypedVal::lit(v).into_val()
    }
    pub fn u8(v: u8) -> Self {
        TypedVal::lit(v).into_val()
    }
    pub fn u16(v: u16) -> Self {
        TypedVal::lit(v).into_val()
    }
    pub fn u32(v: u32) -> Self {
        TypedVal::lit(v).into_val()
    }
    pub fn u64(v: u64) -> Self {
        TypedVal::lit(v).into_val()
    }
    pub fn u128(v: u128) -> Self {
        TypedVal::lit(v).into_val()
    }

    /// Array literal `[e0, e1, ...]`, validating every element has type `elem_ty`.
    pub fn array(elem_ty: Ty, elems: Vec<StagedVal>) -> BuildResult<Self> {
        let len = elems.len() as u64;
        let mut exprs = Vec::with_capacity(elems.len());
        let mut owner = ValOwner::NONE;
        for e in elems {
            if e.expr.ty != elem_ty {
                return Err(BuildError::TypeMismatch {
                    context: "array element",
                    expected: format!("{elem_ty:?}"),
                    found: e.expr.ty,
                });
            }
            owner = owner.merge(e.owner);
            exprs.push(e.expr);
        }
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Array(exprs),
                ty: Ty::Array(Box::new(elem_ty), len),
            },
            owner,
        })
    }

    /// Repeated array literal `[elem; len]`.
    pub fn fill(elem: StagedVal, len: u64) -> Self {
        let elem_ty = elem.expr.ty.clone();
        Self {
            expr: Expr {
                kind: ExprKind::Fill(Box::new(elem.expr)),
                ty: Ty::Array(Box::new(elem_ty), len),
            },
            owner: elem.owner,
        }
    }

    /// Tuple literal `(e0, e1, ...)`; empty list produces `Ty::Unit`.
    pub fn tuple(elems: Vec<StagedVal>) -> Self {
        if elems.is_empty() {
            return Self::unit();
        }
        let tys = elems.iter().map(|e| e.expr.ty.clone()).collect();
        let owner = elems
            .iter()
            .fold(ValOwner::NONE, |acc, e| acc.merge(e.owner));
        let exprs = elems.into_iter().map(|e| e.expr).collect();
        Self {
            expr: Expr {
                kind: ExprKind::Tuple(exprs),
                ty: Ty::Tuple(tys),
            },
            owner,
        }
    }

    /// Conditional selection `if cond { then_val } else { else_val }`.
    pub fn select(cond: StagedVal, then_val: StagedVal, else_val: StagedVal) -> BuildResult<Self> {
        if cond.expr.ty != Ty::Bool {
            return Err(BuildError::TypeMismatch {
                context: "select condition",
                expected: "Bool".into(),
                found: cond.expr.ty,
            });
        }
        if then_val.expr.ty != else_val.expr.ty {
            return Err(BuildError::TypeMismatch {
                context: "select else branch",
                expected: format!("{:?}", then_val.expr.ty),
                found: else_val.expr.ty,
            });
        }
        let ty = then_val.expr.ty.clone();
        let owner = cond.owner.merge(then_val.owner).merge(else_val.owner);
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Select(
                    Box::new(cond.expr),
                    Box::new(then_val.expr),
                    Box::new(else_val.expr),
                ),
                ty,
            },
            owner,
        })
    }

    pub fn logical_not(self) -> BuildResult<Self> {
        if self.expr.ty != Ty::Bool {
            return Err(BuildError::TypeMismatch {
                context: "UnOp::Not",
                expected: "Bool".into(),
                found: self.expr.ty,
            });
        }
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Unary(UnOp::Not, Box::new(self.expr)),
                ty: Ty::Bool,
            },
            owner: self.owner,
        })
    }

    pub fn bit_not(self) -> BuildResult<Self> {
        let Some(i) = self.expr.ty.int() else {
            return Err(BuildError::TypeMismatch {
                context: "UnOp::BitNot",
                expected: "integer".into(),
                found: self.expr.ty,
            });
        };
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Unary(UnOp::BitNot, Box::new(self.expr)),
                ty: Ty::Int(i),
            },
            owner: self.owner,
        })
    }

    pub fn wrapping_neg(self) -> BuildResult<Self> {
        let Some(i) = self.expr.ty.int() else {
            return Err(BuildError::TypeMismatch {
                context: "UnOp::Neg",
                expected: "integer".into(),
                found: self.expr.ty,
            });
        };
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Unary(UnOp::Neg, Box::new(self.expr)),
                ty: Ty::Int(i),
            },
            owner: self.owner,
        })
    }

    pub fn binary(self, op: BinOp, rhs: StagedVal) -> BuildResult<Self> {
        let res_ty = match op {
            BinOp::And | BinOp::Or => {
                if self.expr.ty != Ty::Bool {
                    return Err(BuildError::TypeMismatch {
                        context: "logical op lhs",
                        expected: "Bool".into(),
                        found: self.expr.ty,
                    });
                }
                if rhs.expr.ty != Ty::Bool {
                    return Err(BuildError::TypeMismatch {
                        context: "logical op rhs",
                        expected: "Bool".into(),
                        found: rhs.expr.ty,
                    });
                }
                Ty::Bool
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                if self.expr.ty != rhs.expr.ty {
                    return Err(BuildError::TypeMismatch {
                        context: "comparison rhs",
                        expected: format!("{:?}", self.expr.ty),
                        found: rhs.expr.ty,
                    });
                }
                Ty::Bool
            }
            BinOp::Shl | BinOp::Shr => {
                let Some(lhs_int) = self.expr.ty.int() else {
                    return Err(BuildError::TypeMismatch {
                        context: "shift lhs",
                        expected: "integer".into(),
                        found: self.expr.ty,
                    });
                };
                if rhs.expr.ty.int().is_none() {
                    return Err(BuildError::TypeMismatch {
                        context: "shift rhs",
                        expected: "integer".into(),
                        found: rhs.expr.ty,
                    });
                }
                Ty::Int(lhs_int)
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                if self.expr.ty != rhs.expr.ty {
                    return Err(BuildError::TypeMismatch {
                        context: "bitwise op rhs",
                        expected: format!("{:?}", self.expr.ty),
                        found: rhs.expr.ty,
                    });
                }
                if !self.expr.ty.is_scalar() {
                    return Err(BuildError::TypeMismatch {
                        context: "bitwise op lhs",
                        expected: "Bool or integer".into(),
                        found: self.expr.ty,
                    });
                }
                self.expr.ty.clone()
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let Some(lhs_int) = self.expr.ty.int() else {
                    return Err(BuildError::TypeMismatch {
                        context: "arithmetic op lhs",
                        expected: "integer".into(),
                        found: self.expr.ty,
                    });
                };
                if rhs.expr.ty != Ty::Int(lhs_int) {
                    return Err(BuildError::TypeMismatch {
                        context: "arithmetic op rhs",
                        expected: format!("{:?}", Ty::Int(lhs_int)),
                        found: rhs.expr.ty,
                    });
                }
                Ty::Int(lhs_int)
            }
        };
        match (op, lit_int(&rhs.expr), res_ty.int()) {
            (BinOp::Div, Some(0), _) => return Err(BuildError::DivisionByZero("BinOp::Div")),
            (BinOp::Rem, Some(0), _) => return Err(BuildError::DivisionByZero("BinOp::Rem")),
            (BinOp::Shl | BinOp::Shr, Some(amount), Some(i))
                if amount < 0 || amount >= i128::from(i.bits()) =>
            {
                return Err(BuildError::ShiftOutOfRange {
                    amount,
                    bits: i.bits(),
                });
            }
            _ => {}
        }
        let owner = self.owner.merge(rhs.owner);
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Binary(op, Box::new(self.expr), Box::new(rhs.expr)),
                ty: res_ty,
            },
            owner,
        })
    }

    pub fn wrapping_add(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Add, rhs)
    }
    pub fn wrapping_sub(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Sub, rhs)
    }
    pub fn wrapping_mul(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Mul, rhs)
    }
    pub fn div_trunc(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Div, rhs)
    }
    pub fn rem_trunc(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Rem, rhs)
    }
    pub fn bit_and(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::BitAnd, rhs)
    }
    pub fn bit_or(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::BitOr, rhs)
    }
    pub fn bit_xor(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::BitXor, rhs)
    }
    pub fn shift_left(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Shl, rhs)
    }
    pub fn shift_right(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Shr, rhs)
    }
    pub fn eq(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Eq, rhs)
    }
    pub fn ne(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Ne, rhs)
    }
    pub fn lt(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Lt, rhs)
    }
    pub fn le(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Le, rhs)
    }
    pub fn gt(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Gt, rhs)
    }
    pub fn ge(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Ge, rhs)
    }
    pub fn and(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::And, rhs)
    }
    pub fn or(self, rhs: Self) -> BuildResult<Self> {
        self.binary(BinOp::Or, rhs)
    }

    /// The short-circuit conjunction of `conds` left to right, `true` for none: a condition
    /// runs only when every one before it held
    pub fn all(conds: Vec<StagedVal>) -> BuildResult<Self> {
        Self::fold_logical(conds, BinOp::And, true)
    }

    /// The short-circuit disjunction of `conds` left to right, `false` for none: a condition
    /// runs only when every one before it failed
    pub fn any(conds: Vec<StagedVal>) -> BuildResult<Self> {
        Self::fold_logical(conds, BinOp::Or, false)
    }

    fn fold_logical(conds: Vec<StagedVal>, op: BinOp, empty: bool) -> BuildResult<Self> {
        let mut it = conds.into_iter();
        let Some(first) = it.next() else {
            return Ok(Self::bool(empty));
        };
        if first.expr.ty != Ty::Bool {
            return Err(BuildError::TypeMismatch {
                context: "logical fold operand",
                expected: "Bool".into(),
                found: first.expr.ty,
            });
        }
        // keep the emitted expression within host compiler nesting limits
        let mut level = vec![first];
        level.extend(it);
        while level.len() > 1 {
            let mut next = Vec::with_capacity(level.len().div_ceil(2));
            let mut pairs = level.into_iter();
            while let Some(lhs) = pairs.next() {
                next.push(match pairs.next() {
                    Some(rhs) => lhs.binary(op, rhs)?,
                    None => lhs,
                });
            }
            level = next;
        }
        Ok(level.pop().unwrap())
    }

    pub fn intrinsic(k: Intrinsic, args: Vec<StagedVal>) -> BuildResult<Self> {
        let arity = match k {
            Intrinsic::Abs
            | Intrinsic::CountOnes
            | Intrinsic::TrailingZeros
            | Intrinsic::LeadingZeros
            | Intrinsic::ReverseBits => 1,
            Intrinsic::WrappingShl
            | Intrinsic::WrappingShr
            | Intrinsic::DivEuclid
            | Intrinsic::RemEuclid
            | Intrinsic::Min
            | Intrinsic::Max => 2,
        };
        if args.len() != arity {
            return Err(BuildError::ArityMismatch {
                context: format!("intrinsic {k:?}"),
                expected: arity,
                found: args.len(),
            });
        }
        let Some(lhs_int) = args[0].expr.ty.int() else {
            return Err(BuildError::TypeMismatch {
                context: "intrinsic receiver",
                expected: "integer".into(),
                found: args[0].expr.ty.clone(),
            });
        };
        let res_ty = match k {
            Intrinsic::WrappingShl | Intrinsic::WrappingShr => {
                if args[1].expr.ty != Ty::Int(Int::U32) {
                    return Err(BuildError::TypeMismatch {
                        context: "wrapping shift amount",
                        expected: "Int(U32)".into(),
                        found: args[1].expr.ty.clone(),
                    });
                }
                Ty::Int(lhs_int)
            }
            Intrinsic::DivEuclid | Intrinsic::RemEuclid | Intrinsic::Min | Intrinsic::Max => {
                if args[1].expr.ty != Ty::Int(lhs_int) {
                    return Err(BuildError::TypeMismatch {
                        context: "intrinsic rhs",
                        expected: format!("{:?}", Ty::Int(lhs_int)),
                        found: args[1].expr.ty.clone(),
                    });
                }
                if matches!(k, Intrinsic::DivEuclid | Intrinsic::RemEuclid)
                    && lit_int(&args[1].expr) == Some(0)
                {
                    return Err(BuildError::DivisionByZero("euclidean division"));
                }
                Ty::Int(lhs_int)
            }
            Intrinsic::Abs => {
                if !lhs_int.signed() {
                    return Err(BuildError::TypeMismatch {
                        context: "Intrinsic::Abs",
                        expected: "signed integer".into(),
                        found: args[0].expr.ty.clone(),
                    });
                }
                Ty::Int(lhs_int)
            }
            Intrinsic::CountOnes | Intrinsic::TrailingZeros | Intrinsic::LeadingZeros => {
                Ty::Int(Int::U32)
            }
            Intrinsic::ReverseBits => Ty::Int(lhs_int),
        };
        let owner = args
            .iter()
            .fold(ValOwner::NONE, |acc, a| acc.merge(a.owner));
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Intrinsic(k, args.into_iter().map(|a| a.expr).collect()),
                ty: res_ty,
            },
            owner,
        })
    }

    pub fn cast(self, to: Int) -> BuildResult<Self> {
        if !self.expr.ty.is_scalar() {
            return Err(BuildError::TypeMismatch {
                context: "cast operand",
                expected: "Bool or integer".into(),
                found: self.expr.ty,
            });
        }
        if self.expr.ty == Ty::Int(to) {
            return Ok(self);
        }
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Cast(Box::new(self.expr)),
                ty: Ty::Int(to),
            },
            owner: self.owner,
        })
    }

    /// Indexes an array expression by a `u64` index.
    pub fn index(self, idx: StagedVal) -> BuildResult<Self> {
        let Some((elem_ty, len)) = self.expr.ty.array() else {
            return Err(BuildError::TypeMismatch {
                context: "array index base",
                expected: "Array".into(),
                found: self.expr.ty,
            });
        };
        if idx.expr.ty != Ty::Int(Int::U64) {
            return Err(BuildError::TypeMismatch {
                context: "array index",
                expected: "Int(U64)".into(),
                found: idx.expr.ty,
            });
        }
        check_literal_index(&idx.expr, len)?;
        let elem_ty = elem_ty.clone();
        let owner = self.owner.merge(idx.owner);
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Index(Box::new(self.expr), Box::new(idx.expr)),
                ty: elem_ty,
            },
            owner,
        })
    }

    /// Projects field `index` of a tuple expression.
    pub fn field(self, index: u32) -> BuildResult<Self> {
        let Some(fields) = self.expr.ty.tuple() else {
            return Err(BuildError::TypeMismatch {
                context: "tuple field base",
                expected: "Tuple".into(),
                found: self.expr.ty,
            });
        };
        let Some(field_ty) = fields.get(index as usize) else {
            return Err(BuildError::FieldOutOfBounds {
                index,
                len: fields.len(),
            });
        };
        let field_ty = field_ty.clone();
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Field(Box::new(self.expr), index),
                ty: field_ty,
            },
            owner: self.owner,
        })
    }

    /// Constructs a checked call to a runtime/visitor [`HostFn`].
    pub fn host(f: HostFn, args: Vec<StagedVal>) -> BuildResult<Self> {
        let (param_tys, ret_ty) = f.sig();
        if args.len() != param_tys.len() {
            return Err(BuildError::ArityMismatch {
                context: format!("HostFn::{}", f.name()),
                expected: param_tys.len(),
                found: args.len(),
            });
        }
        let mut owner = ValOwner::NONE;
        for (a, expected) in args.iter().zip(&param_tys) {
            if &a.expr.ty != expected {
                return Err(BuildError::TypeMismatch {
                    context: "host call argument",
                    expected: format!("{expected:?}"),
                    found: a.expr.ty.clone(),
                });
            }
            owner = owner.merge(a.owner);
        }
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Host(f, args.into_iter().map(|a| a.expr).collect()),
                ty: ret_ty,
            },
            owner,
        })
    }

    /// Constructs a checked call into the interned-value arena ([`ArenaFn`]).
    pub fn arena(f: ArenaFn, args: Vec<StagedVal>) -> BuildResult<Self> {
        let (param_tys, ret_ty) = f.sig();
        if args.len() != param_tys.len() {
            return Err(BuildError::ArityMismatch {
                context: format!("ArenaFn::{}", f.name()),
                expected: param_tys.len(),
                found: args.len(),
            });
        }
        let mut owner = ValOwner::NONE;
        for (a, expected) in args.iter().zip(&param_tys) {
            if &a.expr.ty != expected {
                return Err(BuildError::TypeMismatch {
                    context: "arena call argument",
                    expected: format!("{expected:?}"),
                    found: a.expr.ty.clone(),
                });
            }
            owner = owner.merge(a.owner);
        }
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Arena(f, args.into_iter().map(|a| a.expr).collect()),
                ty: ret_ty,
            },
            owner,
        })
    }
}

/// Handle to a declared local variable inside a function.
#[derive(Clone, Debug, PartialEq)]
pub struct StagedLocal {
    fn_id: u64,
    local: Local,
    name: String,
    ty: Ty,
    shared: bool,
}

impl StagedLocal {
    pub fn local(&self) -> Local {
        self.local
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn ty(&self) -> &Ty {
        &self.ty
    }

    pub fn is_shared(&self) -> bool {
        self.shared
    }

    pub fn get(&self) -> StagedVal {
        StagedVal {
            expr: Expr {
                kind: ExprKind::Local(self.local),
                ty: self.ty.clone(),
            },
            owner: ValOwner::for_fn(self.fn_id),
        }
    }

    pub fn place(&self) -> StagedPlace {
        StagedPlace {
            fn_id: self.fn_id,
            place: Place::Local(self.local),
            ty: self.ty.clone(),
            root_name: self.name.clone(),
            shared: self.shared,
            index_owner: ValOwner::NONE,
            read: Expr {
                kind: ExprKind::Local(self.local),
                ty: self.ty.clone(),
            },
        }
    }
}

/// Handle to a typed place (root local + index/field projections).
#[derive(Clone, Debug, PartialEq)]
pub struct StagedPlace {
    fn_id: u64,
    place: Place,
    ty: Ty,
    root_name: String,
    shared: bool,
    index_owner: ValOwner,
    /// The same place as an expression that reads it
    read: Expr,
}

impl StagedPlace {
    /// Captures each index before a read and a later assignment through the same place
    fn bind_indices(self, b: &mut BlockBuilder<'_, '_>) -> BuildResult<Self> {
        fn project(
            b: &mut BlockBuilder<'_, '_>,
            root: StagedPlace,
            path: Place,
            owner: ValOwner,
        ) -> BuildResult<StagedPlace> {
            match path {
                Place::Local(_) => Ok(root),
                Place::Field(base, field) => project(b, root, *base, owner)?.field(field),
                Place::Index(base, index) => {
                    let base = project(b, root, *base, owner)?;
                    let index = b.let_val(
                        "ws_index",
                        StagedVal {
                            expr: *index,
                            owner,
                        },
                    )?;
                    base.index(index.get())
                }
            }
        }
        b.state.check_place(&self)?;
        let local = self.place.root();
        let root = StagedLocal {
            fn_id: self.fn_id,
            local,
            name: self.root_name,
            ty: b.state.locals[local.0 as usize].ty.clone(),
            shared: self.shared,
        };
        project(b, root.place(), self.place, self.index_owner)
    }

    pub fn ty(&self) -> &Ty {
        &self.ty
    }

    /// Reads the value stored at this place; its index expressions run again on each read
    pub fn get(&self) -> StagedVal {
        StagedVal {
            expr: self.read.clone(),
            owner: ValOwner::for_fn(self.fn_id).merge(self.index_owner),
        }
    }

    pub fn is_shared(&self) -> bool {
        self.shared
    }

    pub fn into_place(self) -> Place {
        self.place
    }

    /// Projects an array element place `self[idx]`.
    pub fn index(self, idx: StagedVal) -> BuildResult<Self> {
        let Some((elem_ty, len)) = self.ty.array() else {
            return Err(BuildError::TypeMismatch {
                context: "place index base",
                expected: "Array".into(),
                found: self.ty,
            });
        };
        if idx.expr.ty != Ty::Int(Int::U64) {
            return Err(BuildError::TypeMismatch {
                context: "place index",
                expected: "Int(U64)".into(),
                found: idx.expr.ty,
            });
        }
        check_literal_index(&idx.expr, len)?;
        let elem_ty = elem_ty.clone();
        let read = Expr {
            kind: ExprKind::Index(Box::new(self.read), Box::new(idx.expr.clone())),
            ty: elem_ty.clone(),
        };
        Ok(Self {
            fn_id: self.fn_id,
            place: Place::Index(Box::new(self.place), Box::new(idx.expr)),
            ty: elem_ty,
            root_name: self.root_name,
            shared: self.shared,
            index_owner: self.index_owner.merge(idx.owner),
            read,
        })
    }

    /// Projects a tuple field place `self.index`.
    pub fn field(self, index: u32) -> BuildResult<Self> {
        let Some(fields) = self.ty.tuple() else {
            return Err(BuildError::TypeMismatch {
                context: "place field base",
                expected: "Tuple".into(),
                found: self.ty,
            });
        };
        let Some(field_ty) = fields.get(index as usize) else {
            return Err(BuildError::FieldOutOfBounds {
                index,
                len: fields.len(),
            });
        };
        let field_ty = field_ty.clone();
        let read = Expr {
            kind: ExprKind::Field(Box::new(self.read), index),
            ty: field_ty.clone(),
        };
        Ok(Self {
            fn_id: self.fn_id,
            place: Place::Field(Box::new(self.place), index),
            ty: field_ty,
            root_name: self.root_name,
            shared: self.shared,
            index_owner: self.index_owner,
            read,
        })
    }
}

/// A typed function call argument.
#[derive(Clone, Debug, PartialEq)]
pub enum StagedArg {
    Value(StagedVal),
    Place(StagedPlace),
}

impl StagedArg {
    pub fn value(v: impl Into<StagedVal>) -> Self {
        Self::Value(v.into())
    }

    pub fn place(p: StagedPlace) -> Self {
        Self::Place(p)
    }

    pub fn local_ref(l: &StagedLocal) -> Self {
        Self::Place(l.place())
    }

    fn ty(&self) -> &Ty {
        match self {
            Self::Value(v) => v.ty(),
            Self::Place(p) => p.ty(),
        }
    }
}

/// Handle to a declared module constant.
#[derive(Clone, Debug, PartialEq)]
pub struct ConstRef {
    mod_id: u64,
    name: String,
    ty: Ty,
}

impl ConstRef {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn ty(&self) -> &Ty {
        &self.ty
    }

    pub fn val(&self) -> StagedVal {
        StagedVal {
            expr: Expr {
                kind: ExprKind::Const(self.name.clone()),
                ty: self.ty.clone(),
            },
            owner: ValOwner::for_mod(self.mod_id),
        }
    }
}

// ---------------------------------------------------------------------------
// ABI packing helpers using `warpspec_abi` constants directly
// ---------------------------------------------------------------------------

/// Typed IR helpers for `warpspec_abi`'s packed `build` return values and counters.
///
/// Helpers that inspect an operand more than once take `&mut BlockBuilder` and bind each
/// operand once in left-to-right order so effectful calls are never evaluated twice.
pub mod abi {
    use super::{BlockBuilder, BuildResult, TypedVal};

    /// Packs `(count << COUNT_SHIFT) | (outcome & OUTCOME_MASK)`, evaluating `outcome` then
    /// `count` exactly once.
    ///
    /// Counts `0` or above `MULT_MAX` pack with raw count `0` (fork overflow sentinel) unless
    /// `outcome == DISABLED`, matching `warpspec_abi::pack_build`.
    pub fn pack_build(
        b: &mut BlockBuilder<'_, '_>,
        outcome: TypedVal<u32>,
        count: TypedVal<u32>,
    ) -> BuildResult<TypedVal<u32>> {
        let outcome = b.let_typed("abi_out", outcome)?;
        let masked_outcome = outcome
            .get()
            .bit_and(TypedVal::lit(warpspec_abi::OUTCOME_MASK));
        let cnt = b.let_typed("abi_cnt", count)?;
        let is_disabled = masked_outcome
            .clone()
            .eq(TypedVal::lit(warpspec_abi::DISABLED));
        let in_range = cnt
            .get()
            .gt(TypedVal::lit(0u32))
            .and(cnt.get().le(TypedVal::lit(warpspec_abi::MULT_MAX)));
        let raw_count = in_range.select(cnt.get(), TypedVal::lit(0u32));
        let packed = raw_count
            .wrapping_shl(TypedVal::lit(warpspec_abi::COUNT_SHIFT))
            .bit_or(masked_outcome);
        let intermediate = TypedVal::lit(warpspec_abi::INTERMEDIATE);
        Ok(outcome.get().eq(intermediate.clone()).select(
            intermediate,
            is_disabled.select(TypedVal::lit(warpspec_abi::DISABLED), packed),
        ))
    }

    /// Extracts the low tag for comparisons with BUILT, CONSTRAINED, or OVERFLOW.
    /// The shared trace walk also recognizes the count-only encoding within the disabled tag.
    pub fn build_outcome(raw: TypedVal<u32>) -> TypedVal<u32> {
        raw.bit_and(TypedVal::lit(warpspec_abi::OUTCOME_MASK))
    }

    /// Extracts the packed raw count (`raw >> COUNT_SHIFT`).
    pub fn build_raw_count(raw: TypedVal<u32>) -> TypedVal<u32> {
        raw.wrapping_shr(TypedVal::lit(warpspec_abi::COUNT_SHIFT))
    }

    /// Whether a packed `build` return encodes fork overflow (`outcome != DISABLED && count == 0`),
    /// evaluating `raw` exactly once.
    pub fn is_fork_overflow(
        b: &mut BlockBuilder<'_, '_>,
        raw: TypedVal<u32>,
    ) -> BuildResult<TypedVal<bool>> {
        let r = b.let_typed("abi_raw", raw)?;
        Ok(build_outcome(r.get())
            .ne(TypedVal::lit(warpspec_abi::DISABLED))
            .and(build_raw_count(r.get()).eq(TypedVal::lit(0u32))))
    }

    /// Saturating `u32` addition so generated-successor counters never silently wrap to 0,
    /// evaluating `a` then `rhs` exactly once.
    pub fn saturating_add_u32(
        b: &mut BlockBuilder<'_, '_>,
        a: TypedVal<u32>,
        rhs: TypedVal<u32>,
    ) -> BuildResult<TypedVal<u32>> {
        let lv = b.let_typed("abi_a", a)?;
        let rv = b.let_typed("abi_b", rhs)?;
        let room = TypedVal::lit(u32::MAX).wrapping_sub(lv.get());
        Ok(rv
            .get()
            .gt(room)
            .select(TypedVal::lit(u32::MAX), lv.get().wrapping_add(rv.get())))
    }
}

// ---------------------------------------------------------------------------
// Module, Function, Block, and Switch Builders
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
struct FuncSig {
    params: Vec<(Pass, Ty)>,
    ret: Ty,
    sink: bool,
}

/// Typed builder for constructing a complete [`Module`] and its [`ModelMeta`].
#[derive(Debug)]
pub struct ModuleBuilder {
    budget: NodeBudget,
    mod_id: u64,
    consts: Vec<Const>,
    const_tys: HashMap<String, Ty>,
    funcs: Vec<Func>,
    func_sigs: HashMap<String, FuncSig>,
    defined_funcs: HashSet<String>,
    live_funcs: HashSet<String>,
    meta: Meta,
    live: Liveness,
    pruned_trace: Option<Result<PrunedTrace, String>>,
    intern: Option<Intern>,
}

impl Clone for ModuleBuilder {
    fn clone(&self) -> Self {
        Self {
            mod_id: alloc_mod_id(),
            budget: self.budget,
            consts: self.consts.clone(),
            const_tys: self.const_tys.clone(),
            funcs: self.funcs.clone(),
            func_sigs: self.func_sigs.clone(),
            defined_funcs: self.defined_funcs.clone(),
            live_funcs: self.live_funcs.clone(),
            meta: self.meta.clone(),
            live: self.live.clone(),
            pruned_trace: self.pruned_trace.clone(),
            intern: self.intern.clone(),
        }
    }
}

impl Default for ModuleBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl ModuleBuilder {
    /// Continue an expansion that has already charged earlier compiler work
    pub fn with_budget(budget: NodeBudget) -> Self {
        Self {
            budget,
            ..Self::new()
        }
    }

    /// Work charged through the last statement of this module
    pub fn budget(&self) -> NodeBudget {
        self.budget
    }

    /// Creates an empty module builder with default [`Meta`] (using `warpspec_abi`'s standard
    /// invariant code flags).
    pub fn new() -> Self {
        let meta = Meta {
            inv_eval_error: warpspec_abi::INV_EVAL_ERROR,
            inv_overflow: warpspec_abi::INV_OVERFLOW,
            ..Meta::default()
        };
        Self {
            mod_id: alloc_mod_id(),
            budget: NodeBudget::default(),
            consts: Vec::new(),
            const_tys: HashMap::new(),
            funcs: Vec::new(),
            func_sigs: HashMap::new(),
            defined_funcs: HashSet::new(),
            live_funcs: HashSet::new(),
            meta,
            live: Liveness::Off,
            pruned_trace: None,
            intern: None,
        }
    }

    /// Returns a mutable reference to the module's [`Meta`].
    pub fn meta_mut(&mut self) -> &mut Meta {
        &mut self.meta
    }

    /// Returns a shared reference to the module's [`Meta`].
    pub fn meta(&self) -> &Meta {
        &self.meta
    }

    /// Configures state width in 64-bit words and initial states.
    pub fn set_init(&mut self, words: u64, init: Vec<u64>, init_generated: u64) -> &mut Self {
        self.meta.words = words;
        self.meta.init = init;
        self.meta.init_generated = init_generated;
        self
    }

    /// Sets `check_deadlock` on metadata.
    pub fn set_check_deadlock(&mut self, check: bool) -> &mut Self {
        self.meta.check_deadlock = check;
        self
    }

    /// Sets invariant names and `inv_one_code` on metadata.
    pub fn set_invariants(&mut self, names: Vec<String>, one_code: bool) -> &mut Self {
        self.meta.invariant_names = names;
        self.meta.inv_one_code = one_code;
        self
    }

    /// Bind the executable to the check tables and ordered action map used at lowering
    pub fn add_runner_metadata(&mut self) -> BuildResult<()> {
        for c in runner_metadata(&self.meta) {
            self.add_const(c.name, c.ty, c.value)?;
        }
        Ok(())
    }

    /// Sets liveness state ([`Liveness::Off`], [`Liveness::Lowered`], or [`Liveness::Unsupported`]).
    pub fn set_liveness(&mut self, live: Liveness) -> &mut Self {
        self.live_funcs.clear();
        if let Liveness::Lowered(l) = &live {
            for f in &l.funcs {
                self.live_funcs.insert(f.name.clone());
            }
        }
        self.live = live;
        self
    }

    /// Sets the interned-value arena seed metadata.
    pub fn set_intern(&mut self, intern: Intern) -> &mut Self {
        self.intern = Some(intern);
        self
    }

    /// Sets the pruned-state trace decoders.
    pub fn set_pruned_trace(&mut self, trace: Result<PrunedTrace, String>) -> &mut Self {
        self.pruned_trace = Some(trace);
        self
    }

    /// Adds a typed module constant or static lookup table, validating its value against `ty`.
    pub fn add_const(
        &mut self,
        name: impl Into<String>,
        ty: Ty,
        value: ConstVal,
    ) -> BuildResult<ConstRef> {
        let name = name.into();
        if !is_valid_ident(&name) {
            return Err(BuildError::InvalidIdent(name));
        }
        if self.const_tys.contains_key(&name) || self.func_sigs.contains_key(&name) {
            return Err(BuildError::DuplicateConst(name));
        }
        if !const_val_matches_ty(&value, &ty) {
            return Err(BuildError::InvalidConstVal { name, ty });
        }
        self.const_tys.insert(name.clone(), ty.clone());
        self.consts.push(Const {
            name: name.clone(),
            ty: ty.clone(),
            value,
        });
        Ok(ConstRef {
            mod_id: self.mod_id,
            name,
            ty,
        })
    }

    pub fn add_bool_const(&mut self, name: impl Into<String>, v: bool) -> BuildResult<ConstRef> {
        self.add_const(name, Ty::Bool, ConstVal::Bool(v))
    }

    pub fn add_int_const(
        &mut self,
        name: impl Into<String>,
        ty: Int,
        v: i128,
    ) -> BuildResult<ConstRef> {
        if ty.wrap(v) != v {
            return Err(BuildError::IntOutOfRange { ty, value: v });
        }
        self.add_const(name, Ty::Int(ty), ConstVal::Int(v))
    }

    pub fn add_u32_const(&mut self, name: impl Into<String>, v: u32) -> BuildResult<ConstRef> {
        self.add_int_const(name, Int::U32, i128::from(v))
    }

    pub fn add_u64_const(&mut self, name: impl Into<String>, v: u64) -> BuildResult<ConstRef> {
        self.add_int_const(name, Int::U64, i128::from(v))
    }

    pub fn add_i64_const(&mut self, name: impl Into<String>, v: i64) -> BuildResult<ConstRef> {
        self.add_int_const(name, Int::I64, i128::from(v))
    }

    /// Adds a static `[u64; N]` lookup table constant.
    pub fn add_u64_table(
        &mut self,
        name: impl Into<String>,
        values: &[u64],
    ) -> BuildResult<ConstRef> {
        let ty = Ty::Array(Box::new(Ty::Int(Int::U64)), values.len() as u64);
        let val = ConstVal::Array(
            values
                .iter()
                .map(|&v| ConstVal::Int(i128::from(v)))
                .collect(),
        );
        self.add_const(name, ty, val)
    }

    /// Adds a static `[u32; N]` lookup table constant.
    pub fn add_u32_table(
        &mut self,
        name: impl Into<String>,
        values: &[u32],
    ) -> BuildResult<ConstRef> {
        let ty = Ty::Array(Box::new(Ty::Int(Int::U32)), values.len() as u64);
        let val = ConstVal::Array(
            values
                .iter()
                .map(|&v| ConstVal::Int(i128::from(v)))
                .collect(),
        );
        self.add_const(name, ty, val)
    }

    /// Adds a static `[i64; N]` lookup table constant.
    pub fn add_i64_table(
        &mut self,
        name: impl Into<String>,
        values: &[i64],
    ) -> BuildResult<ConstRef> {
        let ty = Ty::Array(Box::new(Ty::Int(Int::I64)), values.len() as u64);
        let val = ConstVal::Array(
            values
                .iter()
                .map(|&v| ConstVal::Int(i128::from(v)))
                .collect(),
        );
        self.add_const(name, ty, val)
    }

    /// Adds the standard `warpspec_abi` model outcome, fault, invariant, pruned, and site
    /// constants directly from `warpspec_abi`.
    pub fn add_abi_model_consts(&mut self) -> BuildResult<()> {
        for (name, val) in [
            ("BUILT", warpspec_abi::BUILT),
            ("CONSTRAINED", warpspec_abi::CONSTRAINED),
            ("DISABLED", warpspec_abi::DISABLED),
            ("OVERFLOW", warpspec_abi::OVERFLOW),
            ("FAULT_OVERFLOW", warpspec_abi::FAULT_OVERFLOW),
            ("FAULT_EVAL", warpspec_abi::FAULT_EVAL),
            ("FAULT_ASSERT", warpspec_abi::FAULT_ASSERT),
            ("FAULT_CONSTRAINT", warpspec_abi::FAULT_CONSTRAINT),
            (
                "FAULT_ACTION_CONSTRAINT",
                warpspec_abi::FAULT_ACTION_CONSTRAINT,
            ),
            ("FAULT_PRUNING", warpspec_abi::FAULT_PRUNING),
            ("FAULT_MODULE", warpspec_abi::FAULT_MODULE),
            ("FAULT_UNDEFINED", warpspec_abi::FAULT_UNDEFINED),
            ("FAULT_UNKNOWN", warpspec_abi::FAULT_UNKNOWN),
            ("FAULT_TRAP_SHIFT", warpspec_abi::FAULT_TRAP_SHIFT),
            ("FAULT_TRAP_MASK", warpspec_abi::FAULT_TRAP_MASK),
            ("INV_EVAL_ERROR", warpspec_abi::INV_EVAL_ERROR),
            ("INV_OVERFLOW", warpspec_abi::INV_OVERFLOW),
            ("INV_TRAP_SHIFT", warpspec_abi::INV_TRAP_SHIFT),
            ("INV_TRAP_MASK", warpspec_abi::INV_TRAP_MASK),
            ("PRUNED_PROPERTY", warpspec_abi::PRUNED_PROPERTY),
            ("PRUNED_TRUNCATED", warpspec_abi::PRUNED_TRUNCATED),
        ] {
            self.add_u32_const(name, val)?;
        }
        for (name, val) in [
            ("NO_SITE", warpspec_abi::NO_SITE),
            ("GENERATED_SITE", warpspec_abi::GENERATED_SITE),
            ("COMPOSED_SITE", warpspec_abi::COMPOSED_SITE),
            ("INCOMPLETE_SITE", warpspec_abi::INCOMPLETE_SITE),
            ("FORK_SITE", warpspec_abi::FORK_SITE),
            ("TRUNCATED_SITE", warpspec_abi::TRUNCATED_SITE),
        ] {
            self.add_u64_const(name, val)?;
        }
        Ok(())
    }

    /// Looks up a previously declared module constant.
    pub fn get_const(&self, name: &str) -> BuildResult<ConstRef> {
        let Some(ty) = self.const_tys.get(name) else {
            return Err(BuildError::UnknownConst(name.into()));
        };
        Ok(ConstRef {
            mod_id: self.mod_id,
            name: name.into(),
            ty: ty.clone(),
        })
    }

    /// Forward-declares a function signature so other functions can call it before its body is
    /// defined.
    pub fn declare_func(
        &mut self,
        name: impl Into<String>,
        params: Vec<(Pass, Ty)>,
        ret: Ty,
        sink: bool,
    ) -> BuildResult<()> {
        let name = name.into();
        if !is_valid_ident(&name) || is_reserved_meta_item(&name) {
            return Err(BuildError::InvalidIdent(name));
        }
        if self.live_funcs.contains(&name) || self.const_tys.contains_key(&name) {
            return Err(BuildError::DuplicateFunc(name));
        }
        let sig = FuncSig { params, ret, sink };
        if let Some(existing) = self.func_sigs.get(&name) {
            if existing != &sig {
                return Err(BuildError::SignatureMismatch {
                    func: name,
                    detail: "re-declared with a different signature".into(),
                });
            }
            return Ok(());
        }
        self.func_sigs.insert(name, sig);
        Ok(())
    }

    /// Builds the trace decoder against the model's signatures without making it a search entry
    pub fn pruned_var(
        &mut self,
        build: impl FnOnce(&mut FnBuilder<'_>) -> BuildResult<()>,
    ) -> BuildResult<Func> {
        let mut f = FnBuilder::new(
            &mut self.budget,
            self.mod_id,
            self.meta.words,
            "pruned_var".into(),
            Ty::Unit,
            false,
            &self.const_tys,
            &self.func_sigs,
        )?;
        build(&mut f)?;
        f.finish()
    }

    /// Defines a function using a closure that receives a [`FnBuilder`].
    pub fn func<F>(
        &mut self,
        name: impl Into<String>,
        ret: Ty,
        sink: bool,
        build: F,
    ) -> BuildResult<()>
    where
        F: FnOnce(&mut FnBuilder<'_>) -> BuildResult<()>,
    {
        let name = name.into();
        if !is_valid_ident(&name) || is_reserved_meta_item(&name) {
            return Err(BuildError::InvalidIdent(name));
        }
        if self.defined_funcs.contains(&name)
            || self.live_funcs.contains(&name)
            || self.const_tys.contains_key(&name)
        {
            return Err(BuildError::DuplicateFunc(name));
        }
        let mut fb = FnBuilder::new(
            &mut self.budget,
            self.mod_id,
            self.meta.words,
            name.clone(),
            ret,
            sink,
            &self.const_tys,
            &self.func_sigs,
        )?;
        build(&mut fb)?;
        let func = fb.finish()?;
        let sig = FuncSig {
            params: func
                .params
                .iter()
                .map(|p| (p.pass, func.locals[p.local.0 as usize].ty.clone()))
                .collect(),
            ret: func.ret.clone(),
            sink: func.sink,
        };
        if let Some(declared) = self.func_sigs.get(&name)
            && declared != &sig
        {
            return Err(BuildError::SignatureMismatch {
                func: name,
                detail: "definition does not match prior forward declaration".into(),
            });
        }
        self.func_sigs.insert(name.clone(), sig);
        self.defined_funcs.insert(name);
        self.funcs.push(func);
        Ok(())
    }

    /// Builds a [`Live`] liveness sub-module using [`FnBuilder`]s that can reference all
    /// constants and helper functions already declared on this [`ModuleBuilder`].
    pub fn build_live<F>(
        &mut self,
        state_atoms: u64,
        step_atoms: u64,
        tables: BTreeMap<String, Table>,
        build: F,
    ) -> BuildResult<()>
    where
        F: FnOnce(&mut LiveBuilder<'_>) -> BuildResult<()>,
    {
        let mut lb = LiveBuilder {
            budget: &mut self.budget,
            mod_id: self.mod_id,
            const_tys: &self.const_tys,
            func_sigs: self.func_sigs.clone(),
            defined_live: HashSet::new(),
            mapped_live: HashSet::new(),
            funcs: Vec::new(),
        };
        build(&mut lb)?;
        let live = Live {
            state_atoms,
            step_atoms,
            funcs: lb.funcs,
            tables,
        };
        live.meta().map_err(BuildError::InvalidLiveness)?;
        validate_live_hooks(&live, self.meta.words)?;
        self.live_funcs = lb.defined_live;
        self.live = Liveness::Lowered(live);
        Ok(())
    }

    /// Validates that every forward-declared function was defined, no liveness function
    /// collides with any safety function, and explicit metadata constants agree with `Meta`,
    /// then returns the built [`Module`].
    pub fn finish(self) -> BuildResult<Module> {
        for name in self.func_sigs.keys() {
            if !self.defined_funcs.contains(name) {
                return Err(BuildError::UndefinedFunc(name.clone()));
            }
        }
        if let Liveness::Lowered(live) = &self.live {
            let mut seen = self.defined_funcs.clone();
            for f in &live.funcs {
                if !seen.insert(f.name.clone()) {
                    return Err(BuildError::DuplicateFunc(f.name.clone()));
                }
            }
            validate_live_hooks(live, self.meta.words)?;
        }
        if let Err((name, ty)) = validate_meta_consts(&self.consts, &self.meta) {
            return Err(BuildError::InvalidConstVal { name, ty });
        }
        if self.meta.pruned_lowered && !self.meta.pruned_checks {
            return Err(BuildError::InvalidMeta(
                "meta.pruned_lowered is true while meta.pruned_checks is false".into(),
            ));
        }
        let any_pruned_slot = self.funcs.iter().any(|f| {
            f.name == "pruned"
                || f.name
                    .strip_prefix("pruned_")
                    .is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
        });
        if (!self.meta.init_pruned.is_empty()
            || self.meta.pruned_property != 0
            || self.meta.pruned_truncated != 0
            || any_pruned_slot
            || self.funcs.iter().any(func_has_sink_pruned))
            && (!self.meta.pruned_checks || !self.meta.pruned_lowered)
        {
            return Err(BuildError::InvalidMeta(
                "meta sets init_pruned/pruned_property/pruned_truncated or contains pruned/pruned_<k>/sink.pruned(...) without pruned_checks && pruned_lowered"
                    .into(),
            ));
        }
        if self.meta.words > 0 {
            let w = usize::try_from(self.meta.words)
                .map_err(|_| BuildError::InvalidMeta("meta.words exceeds usize".into()))?;
            if !self.meta.init.len().is_multiple_of(w) {
                return Err(BuildError::InvalidMeta(format!(
                    "meta.init length {} is not a multiple of meta.words {}",
                    self.meta.init.len(),
                    self.meta.words
                )));
            }
            for f in &self.funcs {
                validate_sink_emit_width(&f.body, self.meta.words)?;
            }
            if let Liveness::Lowered(live) = &self.live {
                for f in &live.funcs {
                    validate_sink_emit_width(&f.body, self.meta.words)?;
                }
            }
            if let Some(Ok(pt)) = &self.pruned_trace {
                for f in &pt.funcs {
                    validate_sink_emit_width(&f.body, self.meta.words)?;
                }
            }
        } else if !self.meta.init.is_empty() {
            return Err(BuildError::InvalidMeta(
                "meta.init is non-empty while meta.words is 0".into(),
            ));
        }
        let m = &self.meta;
        meta::InitEvidence::parse(
            m.init.len() / (m.words as usize).max(1),
            (!m.init_at.is_empty()).then_some(&m.init_at),
            &m.init_pruned,
            warpspec_abi::PrunedCodes {
                property: m.pruned_property,
                truncated: m.pruned_truncated,
                eval_error: m.inv_eval_error,
                overflow: m.inv_overflow,
            },
            m.invariant_names.len(),
        )
        .map_err(|e| BuildError::InvalidMeta(e.to_string()))?;
        Ok(Module {
            consts: self.consts,
            funcs: self.funcs,
            meta: self.meta,
            live: self.live,
            pruned_trace: self.pruned_trace,
            intern: self.intern,
        })
    }

    /// Finishes the [`Module`], verifies it for a verdict run, and builds its [`ModelMeta`] for
    /// `name`
    pub fn finish_with_meta(
        self,
        name: &str,
    ) -> BuildResult<(crate::verify::VerifiedModule, ModelMeta)> {
        let module = crate::verify::verify(self.finish()?).map_err(BuildError::Unverified)?;
        let liveness = match &module.live {
            Liveness::Off => None,
            Liveness::Unsupported(why) => Some(meta::Liveness::Unsupported(why.clone())),
            Liveness::Lowered(l) => Some(meta::Liveness::Lowered(
                l.meta().map_err(BuildError::InvalidLiveness)?,
            )),
        };
        let model_meta = ModelMeta::new(name, &module, liveness);
        Ok((module, model_meta))
    }
}

/// Builder for a module's liveness atom functions (`live_state`, `live_step`, etc.).
pub struct LiveBuilder<'m> {
    budget: &'m mut NodeBudget,
    mod_id: u64,
    const_tys: &'m HashMap<String, Ty>,
    func_sigs: HashMap<String, FuncSig>,
    defined_live: HashSet<String>,
    /// Mapped `pub mod live` identifiers (`live_state` -> `state`, etc.) to prevent collisions.
    mapped_live: HashSet<String>,
    funcs: Vec<Func>,
}

impl LiveBuilder<'_> {
    pub fn func<F>(&mut self, name: impl Into<String>, ret: Ty, build: F) -> BuildResult<()>
    where
        F: FnOnce(&mut FnBuilder<'_>) -> BuildResult<()>,
    {
        let name = name.into();
        if !is_valid_ident(&name) {
            return Err(BuildError::InvalidIdent(name));
        }
        if matches!(
            name.as_str(),
            "state" | "step" | "init" | "step_fault" | "atom_fault" | "tableau"
        ) || is_non_live_model_hook(&name)
        {
            return Err(BuildError::InvalidIdent(name));
        }
        let mapped = match name.as_str() {
            "live_state" => "state",
            "live_step" => "step",
            "live_init" => "init",
            "live_step_fault" => "step_fault",
            "live_atom_fault" => "atom_fault",
            "live_tableau" => "tableau",
            other => other,
        };
        if self.defined_live.contains(&name)
            || self.func_sigs.contains_key(&name)
            || self.mapped_live.contains(mapped)
            || matches!(
                mapped,
                "ON" | "STATE_ATOMS"
                    | "STEP_ATOMS"
                    | "ATOM_NAMES"
                    | "FAIR"
                    | "INIT"
                    | "ACTION"
                    | "CHECKS"
                    | "SOLUTIONS"
                    | "TABLEAU_ATOMS"
                    | "SAFETY_SINKS"
            )
        {
            return Err(BuildError::DuplicateFunc(name));
        }
        let mut fb = FnBuilder::new(
            self.budget,
            self.mod_id,
            0,
            name.clone(),
            ret,
            false,
            self.const_tys,
            &self.func_sigs,
        )?;
        build(&mut fb)?;
        let func = fb.finish()?;
        let sig = FuncSig {
            params: func
                .params
                .iter()
                .map(|p| (p.pass, func.locals[p.local.0 as usize].ty.clone()))
                .collect(),
            ret: func.ret.clone(),
            sink: false,
        };
        self.func_sigs.insert(name.clone(), sig);
        self.mapped_live.insert(mapped.to_string());
        self.defined_live.insert(name);
        self.funcs.push(func);
        Ok(())
    }
}

/// Shared function state (locals, labels, lexical scopes, signatures) borrowed by nested
/// [`BlockBuilder`]s.
struct FnState<'m> {
    budget: &'m mut NodeBudget,
    mod_id: u64,
    state_words: u64,
    fn_id: u64,
    name: String,
    params: Vec<Param>,
    sink: bool,
    ret: Ty,
    locals: Vec<LocalDecl>,
    /// Lexical scope ID in which each local slot was declared.
    local_scopes: Vec<u64>,
    used_names: HashSet<String>,
    suffixes: HashMap<String, u64>,
    /// Next unique lexical scope ID within this function (`0` is the function top-level scope).
    next_scope_id: u64,
    /// Stack of currently active lexical scope IDs, innermost last.
    active_scopes: Vec<u64>,
    labels: u32,
    /// Expected exit value type for each label (`None` for statement blocks, `Some(ty)` for
    /// expression blocks).
    label_tys: Vec<Option<Ty>>,
    /// Stack of enclosing labeled blocks (`(label, loop_depth_at_entry)`), innermost last.
    active_labels: Vec<(Label, u32)>,
    /// Loop depths when entering each enclosing `switch` arm (a bare `break` cannot leave a switch).
    switch_loop_depths: Vec<u32>,
    /// Nesting depth of enclosing loops (`while` / `loop`).
    loop_depth: u32,
    /// Set once [`FnBuilder::body`] is entered; prevents adding new parameters after body/self-calls.
    body_started: bool,
    /// Targets of `Stmt::LetRef` locals (`local.0 -> place`), used for call-argument borrow checks.
    ref_aliases: HashMap<u32, Place>,
    const_tys: &'m HashMap<String, Ty>,
    func_sigs: &'m HashMap<String, FuncSig>,
}

impl<'m> FnState<'m> {
    fn push_scope(&mut self) -> BuildResult<u64> {
        let id = self.next_scope_id;
        self.next_scope_id = self
            .next_scope_id
            .checked_add(1)
            .ok_or(BuildError::CapacityOverflow("lexical scope IDs exhausted"))?;
        self.active_scopes.push(id);
        Ok(id)
    }

    fn pop_scope(&mut self) {
        self.active_scopes.pop();
    }

    fn check_local_in_scope(&self, local: Local) -> BuildResult<()> {
        let idx = local.0 as usize;
        let Some(&scope_id) = self.local_scopes.get(idx) else {
            return Err(BuildError::ForeignLocal(format!("local {}", local.0)));
        };
        if !self.active_scopes.contains(&scope_id) {
            let name = self
                .locals
                .get(idx)
                .map_or_else(|| format!("local {}", local.0), |d| d.name.clone());
            return Err(BuildError::OutOfScopeLocal(name));
        }
        Ok(())
    }

    fn check_owner(&self, owner: ValOwner, local_ctx: &str) -> BuildResult<()> {
        match owner.fn_id {
            IdOwner::None => {}
            IdOwner::Id(id) if id == self.fn_id => {}
            IdOwner::Id(_) | IdOwner::Conflict => {
                return Err(BuildError::ForeignLocal(local_ctx.into()));
            }
        }
        match owner.mod_id {
            IdOwner::None => {}
            IdOwner::Id(id) if id == self.mod_id => {}
            IdOwner::Id(_) | IdOwner::Conflict => {
                return Err(BuildError::ForeignConst(local_ctx.into()));
            }
        }
        Ok(())
    }

    fn check_expr(&self, expr: &Expr, owner: ValOwner) -> BuildResult<()> {
        self.check_owner(owner, "<expr>")?;
        let mut bound = HashSet::new();
        self.check_expr_scopes(expr, &mut bound)
    }

    fn check_expr_scopes(&self, expr: &Expr, bound: &mut HashSet<u32>) -> BuildResult<()> {
        match &expr.kind {
            ExprKind::Local(l) => {
                if !bound.contains(&l.0) {
                    self.check_local_in_scope(*l)?;
                }
                Ok(())
            }
            ExprKind::Const(name) => {
                let Some(expected_ty) = self.const_tys.get(name) else {
                    return Err(BuildError::UnknownConst(name.clone()));
                };
                if expected_ty != &expr.ty {
                    return Err(BuildError::TypeMismatch {
                        context: "constant reference",
                        expected: format!("{expected_ty:?}"),
                        found: expr.ty.clone(),
                    });
                }
                Ok(())
            }
            ExprKind::Int(_) | ExprKind::Bool(_) => Ok(()),
            ExprKind::Sink(s) => s
                .operands()
                .into_iter()
                .try_for_each(|x| self.check_expr_scopes(x, bound)),
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x) => self.check_expr_scopes(x, bound),
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                self.check_expr_scopes(a, bound)?;
                self.check_expr_scopes(b, bound)
            }
            ExprKind::Select(c, a, b) => {
                self.check_expr_scopes(c, bound)?;
                self.check_expr_scopes(a, bound)?;
                self.check_expr_scopes(b, bound)
            }
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs) => {
                xs.iter().try_for_each(|x| self.check_expr_scopes(x, bound))
            }
            ExprKind::Call { args, .. } => args.iter().try_for_each(|a| match a {
                Arg::Value(x) => self.check_expr_scopes(x, bound),
                Arg::Place(p) => self.check_place_scopes(p, bound),
            }),
            ExprKind::Block { body, .. } => self.check_block_scopes(body, bound),
        }
    }

    fn check_place_scopes(&self, place: &Place, bound: &mut HashSet<u32>) -> BuildResult<()> {
        match place {
            Place::Local(l) => {
                if !bound.contains(&l.0) {
                    self.check_local_in_scope(*l)?;
                }
                Ok(())
            }
            Place::Index(b, i) => {
                self.check_place_scopes(b, bound)?;
                self.check_expr_scopes(i, bound)
            }
            Place::Field(b, _) => self.check_place_scopes(b, bound),
        }
    }

    fn check_block_scopes(&self, block: &Block, bound: &mut HashSet<u32>) -> BuildResult<()> {
        let mut added = Vec::new();
        for s in &block.stmts {
            match s {
                Stmt::Let { local, init } => {
                    self.check_expr_scopes(init, bound)?;
                    if bound.insert(local.0) {
                        added.push(local.0);
                    }
                }
                Stmt::LetRef { local, place, .. } => {
                    self.check_place_scopes(place, bound)?;
                    if bound.insert(local.0) {
                        added.push(local.0);
                    }
                }
                Stmt::Assign { place, value } => {
                    self.check_place_scopes(place, bound)?;
                    self.check_expr_scopes(value, bound)?;
                }
                Stmt::Expr(e) | Stmt::Return(Some(e)) | Stmt::Exit { value: Some(e), .. } => {
                    self.check_expr_scopes(e, bound)?;
                }
                Stmt::If { cond, then, els } => {
                    self.check_expr_scopes(cond, bound)?;
                    self.check_block_scopes(then, bound)?;
                    if let Some(e) = els {
                        self.check_block_scopes(e, bound)?;
                    }
                }
                Stmt::While { cond, body } => {
                    self.check_expr_scopes(cond, bound)?;
                    self.check_block_scopes(body, bound)?;
                }
                Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                    self.check_block_scopes(body, bound)?;
                }
                Stmt::Switch { scrutinee, arms } => {
                    self.check_expr_scopes(scrutinee, bound)?;
                    for a in arms {
                        self.check_block_scopes(&a.body, bound)?;
                    }
                }
                Stmt::Break
                | Stmt::Continue
                | Stmt::Return(None)
                | Stmt::Exit { value: None, .. } => {}
            }
        }
        for id in added {
            bound.remove(&id);
        }
        Ok(())
    }

    fn check_place(&self, place: &StagedPlace) -> BuildResult<()> {
        if place.fn_id != self.fn_id {
            return Err(BuildError::ForeignLocal(place.root_name.clone()));
        }
        self.check_owner(place.index_owner, "<index>")?;
        let mut bound = HashSet::new();
        self.check_place_scopes(&place.place, &mut bound)
    }

    fn alloc_local(&mut self, hint: &str, ty: Ty) -> BuildResult<(Local, String)> {
        let id = u32::try_from(self.locals.len())
            .map_err(|_| BuildError::CapacityOverflow("more than u32::MAX locals"))?;
        let base = sanitize_local_hint(hint);
        let name = if self.used_names.insert(base.clone()) {
            base
        } else {
            let sep = if base.ends_with('_') { "" } else { "_" };
            let k = self.suffixes.entry(base.clone()).or_default();
            loop {
                *k = k
                    .checked_add(1)
                    .ok_or(BuildError::CapacityOverflow("local name disambiguation"))?;
                let cand = format!("{base}{sep}{k}");
                if self.used_names.insert(cand.clone()) {
                    break cand;
                }
            }
        };
        let scope = *self.active_scopes.last().unwrap_or(&0);
        self.locals.push(LocalDecl {
            name: name.clone(),
            ty,
        });
        self.local_scopes.push(scope);
        Ok((Local(id), name))
    }

    fn alloc_label(&mut self, value_ty: Option<Ty>) -> BuildResult<Label> {
        let id = self.labels;
        self.labels = self
            .labels
            .checked_add(1)
            .ok_or(BuildError::CapacityOverflow("more than u32::MAX labels"))?;
        self.label_tys.push(value_ty);
        Ok(Label(id))
    }

    fn const_val(&self, name: &str) -> BuildResult<StagedVal> {
        let Some(ty) = self.const_tys.get(name) else {
            return Err(BuildError::UnknownConst(name.into()));
        };
        Ok(StagedVal {
            expr: Expr {
                kind: ExprKind::Const(name.into()),
                ty: ty.clone(),
            },
            owner: ValOwner::for_mod(self.mod_id),
        })
    }

    fn call(&self, func: &str, args: Vec<StagedArg>) -> BuildResult<StagedVal> {
        let sig = if func == self.name {
            FuncSig {
                params: self
                    .params
                    .iter()
                    .map(|p| (p.pass, self.locals[p.local.0 as usize].ty.clone()))
                    .collect(),
                ret: self.ret.clone(),
                sink: self.sink,
            }
        } else {
            self.func_sigs
                .get(func)
                .cloned()
                .ok_or_else(|| BuildError::UnknownFunc(func.into()))?
        };
        if sig.sink && !self.sink {
            return Err(BuildError::MissingSink {
                context: format!("call to `{func}`"),
            });
        }
        if args.len() != sig.params.len() {
            return Err(BuildError::ArityMismatch {
                context: format!("call to `{func}`"),
                expected: sig.params.len(),
                found: args.len(),
            });
        }
        let mut ir_args = Vec::with_capacity(args.len());
        for (idx, (arg, (pass, expected_ty))) in args.into_iter().zip(&sig.params).enumerate() {
            if arg.ty() != expected_ty {
                return Err(BuildError::TypeMismatch {
                    context: "call argument",
                    expected: format!("{expected_ty:?}"),
                    found: arg.ty().clone(),
                });
            }
            match (arg, *pass) {
                (StagedArg::Value(v), Pass::Value | Pass::Ref) => {
                    self.check_expr(&v.expr, v.owner)?;
                    ir_args.push(Arg::Value(v.expr));
                }
                (StagedArg::Place(p), Pass::RefMut) => {
                    self.check_place(&p)?;
                    if p.shared {
                        return Err(BuildError::WriteThroughSharedRef { local: p.root_name });
                    }
                    ir_args.push(Arg::Place(p.place));
                }
                (StagedArg::Place(p), Pass::Ref | Pass::Value) => {
                    self.check_place(&p)?;
                    ir_args.push(Arg::Place(p.place));
                }
                (StagedArg::Value(_), Pass::RefMut) => {
                    return Err(BuildError::InvalidPass {
                        func: func.into(),
                        param: idx,
                        detail: "cannot pass a value by &mut; pass a StagedArg::Place",
                    });
                }
            }
        }
        let passes: Vec<Pass> = sig.params.iter().map(|(p, _)| *p).collect();
        let mut fn_passes: HashMap<&str, Vec<Pass>> = self
            .func_sigs
            .iter()
            .map(|(k, v)| (k.as_str(), v.params.iter().map(|(p, _)| *p).collect()))
            .collect();
        fn_passes.insert(
            self.name.as_str(),
            self.params.iter().map(|p| p.pass).collect(),
        );
        if let Err((param, detail)) = crate::rust_emit::check_call_arg_borrows(
            &ir_args,
            &passes,
            &fn_passes,
            &self.ref_aliases,
        ) {
            return Err(BuildError::InvalidPass {
                func: func.into(),
                param,
                detail,
            });
        }
        Ok(StagedVal {
            expr: Expr {
                kind: ExprKind::Call {
                    func: func.into(),
                    args: ir_args,
                    sink: sig.sink,
                },
                ty: sig.ret,
            },
            owner: ValOwner::for_fn(self.fn_id),
        })
    }
}

fn sanitize_local_hint(hint: &str) -> String {
    let cleaned: String = hint
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if cleaned.is_empty()
        || !cleaned
            .bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        || is_rust_keyword(&cleaned)
        || is_c_reserved(&cleaned)
    {
        format!("v_{cleaned}")
    } else {
        cleaned
    }
}

/// Builder for one IR [`Func`]: declares parameters, then constructs statements in its body.
pub struct FnBuilder<'m> {
    state: FnState<'m>,
    stmts: Vec<Stmt>,
}

impl<'m> FnBuilder<'m> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        budget: &'m mut NodeBudget,
        mod_id: u64,
        state_words: u64,
        name: String,
        ret: Ty,
        sink: bool,
        const_tys: &'m HashMap<String, Ty>,
        func_sigs: &'m HashMap<String, FuncSig>,
    ) -> BuildResult<Self> {
        let fn_id = alloc_fn_id()?;
        Ok(Self {
            state: FnState {
                budget,
                mod_id,
                state_words,
                fn_id,
                name,
                params: Vec::new(),
                sink,
                ret,
                locals: Vec::new(),
                local_scopes: Vec::new(),
                used_names: HashSet::new(),
                suffixes: HashMap::new(),
                next_scope_id: 1,
                active_scopes: vec![0],
                labels: 0,
                label_tys: Vec::new(),
                active_labels: Vec::new(),
                switch_loop_depths: Vec::new(),
                loop_depth: 0,
                body_started: false,
                ref_aliases: HashMap::new(),
                const_tys,
                func_sigs,
            },
            stmts: Vec::new(),
        })
    }

    /// Adds a parameter to the function. Must be called before [`Self::body`].
    pub fn param(&mut self, name: &str, ty: Ty, pass: Pass) -> BuildResult<StagedLocal> {
        if self.state.body_started {
            return Err(BuildError::SignatureMismatch {
                func: self.state.name.clone(),
                detail: "cannot add parameters after starting the function body".into(),
            });
        }
        let (local, actual_name) = self.state.alloc_local(name, ty.clone())?;
        self.state.params.push(Param { local, pass });
        Ok(StagedLocal {
            fn_id: self.state.fn_id,
            local,
            name: actual_name,
            ty,
            shared: pass == Pass::Ref,
        })
    }

    /// Adds a compile-time typed scalar parameter to the function. Must be called before
    /// [`Self::body`].
    pub fn param_typed<T: IrType>(&mut self, name: &str, pass: Pass) -> BuildResult<TypedLocal<T>> {
        if self.state.body_started {
            return Err(BuildError::SignatureMismatch {
                func: self.state.name.clone(),
                detail: "cannot add parameters after starting the function body".into(),
            });
        }
        let (local, actual_name) = self.state.alloc_local(name, T::ir_ty())?;
        self.state.params.push(Param { local, pass });
        Ok(TypedLocal {
            fn_id: self.state.fn_id,
            local,
            name: actual_name,
            shared: pass == Pass::Ref,
            _marker: PhantomData,
        })
    }

    /// Returns a [`BlockBuilder`] over the function's top-level body.
    pub fn body(&mut self) -> BlockBuilder<'_, 'm> {
        self.state.body_started = true;
        BlockBuilder {
            state: &mut self.state,
            stmts: &mut self.stmts,
        }
    }

    fn finish(self) -> BuildResult<Func> {
        let body = Block { stmts: self.stmts };
        if !matches!(self.state.ret, Ty::Unit) && !block_diverges(&body) {
            return Err(BuildError::MissingReturn {
                func: self.state.name,
                ret: self.state.ret,
            });
        }
        Ok(Func {
            name: self.state.name,
            params: self.state.params,
            sink: self.state.sink,
            ret: self.state.ret,
            locals: self.state.locals,
            labels: self.state.labels,
            body,
        })
    }
}

/// Builder for a structured [`Block`] of IR statements.
pub struct BlockBuilder<'a, 'm> {
    state: &'a mut FnState<'m>,
    stmts: &'a mut Vec<Stmt>,
}

/// Function-owned label handle yielded by [`BlockBuilder::labeled`] and
/// [`BlockBuilder::expr_block`] so labels from one function cannot exit another function's block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LabelHandle {
    fn_id: u64,
    label: Label,
}

impl LabelHandle {
    /// Returns the underlying raw IR [`Label`].
    pub fn raw(self) -> Label {
        self.label
    }
}

impl<'a, 'm> BlockBuilder<'a, 'm> {
    fn push(&mut self, stmt: Stmt) -> BuildResult<()> {
        self.state
            .budget
            .charge(crate::opt::statement_cost(&stmt))
            .map_err(BuildError::Budget)?;
        self.stmts.push(stmt);
        Ok(())
    }

    /// Bind a computed value before reusing it in this block, including field and index paths
    pub fn share(&mut self, hint: &str, value: StagedVal) -> BuildResult<StagedVal> {
        if matches!(
            value.expr.kind,
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_)
        ) {
            self.state.check_expr(&value.expr, value.owner)?;
            Ok(value)
        } else {
            Ok(self.let_val(hint, value)?.get())
        }
    }

    /// Commits a multi-statement operation only after its callbacks succeed
    fn statements<T>(
        &mut self,
        build: impl FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<T>,
    ) -> BuildResult<T> {
        let mut stmts = Vec::new();
        let result = build(&mut BlockBuilder {
            state: self.state,
            stmts: &mut stmts,
        })?;
        self.stmts.extend(stmts);
        Ok(result)
    }

    /// Looks up a declared module constant as a typed [`StagedVal`].
    pub fn const_val(&self, name: &str) -> BuildResult<StagedVal> {
        self.state.const_val(name)
    }

    /// Looks up a declared module constant as a compile-time typed [`TypedVal<T>`].
    pub fn const_typed<T: IrType>(&self, name: &str) -> BuildResult<TypedVal<T>> {
        TypedVal::from_val(self.state.const_val(name)?)
    }

    /// Builds a checked call expression to another function in the module.
    pub fn call(&self, func: &str, args: Vec<StagedArg>) -> BuildResult<StagedVal> {
        self.state.call(func, args)
    }

    /// Emits a checked call statement to another function in the module.
    pub fn call_stmt(&mut self, func: &str, args: Vec<StagedArg>) -> BuildResult<()> {
        let expr = self.state.call(func, args)?;
        self.push(Stmt::Expr(expr.expr))?;
        Ok(())
    }

    /// Declares a new local initialized to `init`.
    pub fn let_val(&mut self, name: &str, init: impl Into<StagedVal>) -> BuildResult<StagedLocal> {
        let init = init.into();
        self.state.check_expr(&init.expr, init.owner)?;
        let ty = init.expr.ty.clone();
        let (local, actual_name) = self.state.alloc_local(name, ty.clone())?;
        self.push(Stmt::Let {
            local,
            init: init.expr,
        })?;
        Ok(StagedLocal {
            fn_id: self.state.fn_id,
            local,
            name: actual_name,
            ty,
            shared: false,
        })
    }

    /// Declares a compile-time typed local initialized to `init`.
    pub fn let_typed<T: IrType>(
        &mut self,
        name: &str,
        init: TypedVal<T>,
    ) -> BuildResult<TypedLocal<T>> {
        self.state.check_expr(&init.expr, init.owner)?;
        let (local, actual_name) = self.state.alloc_local(name, T::ir_ty())?;
        self.push(Stmt::Let {
            local,
            init: init.expr,
        })?;
        Ok(TypedLocal {
            fn_id: self.state.fn_id,
            local,
            name: actual_name,
            shared: false,
            _marker: PhantomData,
        })
    }

    /// Declares a reference local aliasing `place`.
    pub fn let_ref(
        &mut self,
        name: &str,
        place: StagedPlace,
        mutable: bool,
    ) -> BuildResult<StagedLocal> {
        self.state.check_place(&place)?;
        if mutable && place.shared {
            return Err(BuildError::WriteThroughSharedRef {
                local: place.root_name,
            });
        }
        let ty = place.ty.clone();
        let (local, actual_name) = self.state.alloc_local(name, ty.clone())?;
        self.state.ref_aliases.insert(local.0, place.place.clone());
        self.push(Stmt::LetRef {
            local,
            place: place.place,
            mutable,
        })?;
        Ok(StagedLocal {
            fn_id: self.state.fn_id,
            local,
            name: actual_name,
            ty,
            shared: !mutable || place.shared,
        })
    }

    /// Assigns `value` to `place`, checking ownership, mutability, and type equality.
    pub fn assign(&mut self, place: StagedPlace, value: impl Into<StagedVal>) -> BuildResult<()> {
        self.state.check_place(&place)?;
        if place.shared {
            return Err(BuildError::WriteThroughSharedRef {
                local: place.root_name,
            });
        }
        let value = value.into();
        self.state.check_expr(&value.expr, value.owner)?;
        if value.expr.ty != place.ty {
            return Err(BuildError::TypeMismatch {
                context: "assignment",
                expected: format!("{:?}", place.ty),
                found: value.expr.ty,
            });
        }
        self.push(Stmt::Assign {
            place: place.place,
            value: value.expr,
        })?;
        Ok(())
    }

    /// Assigns `value` to a local variable.
    pub fn assign_local(
        &mut self,
        local: &StagedLocal,
        value: impl Into<StagedVal>,
    ) -> BuildResult<()> {
        self.assign(local.place(), value)
    }

    /// Assigns a compile-time typed `value` to a compile-time typed local.
    pub fn assign_typed<T: IrType>(
        &mut self,
        local: &TypedLocal<T>,
        value: TypedVal<T>,
    ) -> BuildResult<()> {
        if local.fn_id != self.state.fn_id {
            return Err(BuildError::ForeignLocal(local.name.clone()));
        }
        self.state.check_local_in_scope(local.local)?;
        self.state.check_expr(&value.expr, value.owner)?;
        if local.shared {
            return Err(BuildError::WriteThroughSharedRef {
                local: local.name.clone(),
            });
        }
        self.push(Stmt::Assign {
            place: Place::Local(local.local),
            value: value.expr,
        })?;
        Ok(())
    }

    /// Emits an expression evaluated for its effect.
    pub fn expr_stmt(&mut self, expr: impl Into<StagedVal>) -> BuildResult<()> {
        let expr = expr.into();
        self.state.check_expr(&expr.expr, expr.owner)?;
        self.push(Stmt::Expr(expr.expr))?;
        Ok(())
    }

    /// Emits `sink.generated()`.
    pub fn sink_generated(&mut self) -> BuildResult<()> {
        if !self.state.sink {
            return Err(BuildError::MissingSink {
                context: "sink.generated()".into(),
            });
        }
        self.push(Stmt::Expr(Expr {
            kind: ExprKind::Sink(SinkCall::Generated),
            ty: Ty::Unit,
        }))?;
        Ok(())
    }

    /// Emits `sink.overflow()`.
    pub fn sink_overflow(&mut self) -> BuildResult<()> {
        if !self.state.sink {
            return Err(BuildError::MissingSink {
                context: "sink.overflow()".into(),
            });
        }
        self.push(Stmt::Expr(Expr {
            kind: ExprKind::Sink(SinkCall::Overflow),
            ty: Ty::Unit,
        }))?;
        Ok(())
    }

    /// Emits `sink.emit(state)`.
    pub fn sink_emit(&mut self, state: StagedVal) -> BuildResult<()> {
        if !self.state.sink {
            return Err(BuildError::MissingSink {
                context: "sink.emit()".into(),
            });
        }
        self.state.check_expr(&state.expr, state.owner)?;
        let state_words = self.state.state_words;
        let valid_state = match state.expr.ty.array() {
            Some((Ty::Int(Int::U64), n)) => state_words == 0 || n == state_words,
            _ => false,
        };
        if !valid_state {
            return Err(BuildError::TypeMismatch {
                context: "sink.emit",
                expected: if state_words > 0 {
                    format!("[u64; {state_words}]")
                } else {
                    "[u64; W]".into()
                },
                found: state.expr.ty,
            });
        }
        self.push(Stmt::Expr(Expr {
            kind: ExprKind::Sink(SinkCall::Emit(Box::new(state.expr))),
            ty: Ty::Unit,
        }))?;
        Ok(())
    }

    /// Emits `sink.pruned(code)`.
    pub fn sink_pruned(&mut self, code: impl Into<StagedVal>) -> BuildResult<()> {
        if !self.state.sink {
            return Err(BuildError::MissingSink {
                context: "sink.pruned()".into(),
            });
        }
        let code = code.into();
        self.state.check_expr(&code.expr, code.owner)?;
        if code.expr.ty != Ty::Int(Int::U32) {
            return Err(BuildError::TypeMismatch {
                context: "sink.pruned",
                expected: "Int(U32)".into(),
                found: code.expr.ty,
            });
        }
        self.push(Stmt::Expr(Expr {
            kind: ExprKind::Sink(SinkCall::Pruned(Box::new(code.expr))),
            ty: Ty::Unit,
        }))?;
        Ok(())
    }

    /// Whether the sink checks pruned successors ([`SinkCall::ChecksPruned`]), a bool
    pub fn sink_checks_pruned(&self) -> BuildResult<StagedVal> {
        if !self.state.sink {
            return Err(BuildError::MissingSink {
                context: "sink.checks_pruned()".into(),
            });
        }
        Ok(StagedVal::from_expr(Expr {
            kind: ExprKind::Sink(SinkCall::ChecksPruned),
            ty: Ty::Bool,
        }))
    }

    /// Emits a checked runtime/visitor host call statement.
    pub fn host_stmt(&mut self, f: HostFn, args: Vec<StagedVal>) -> BuildResult<()> {
        let e = StagedVal::host(f, args)?;
        self.state.check_expr(&e.expr, e.owner)?;
        self.push(Stmt::Expr(e.expr))?;
        Ok(())
    }

    /// Emits a checked arena call statement.
    pub fn arena_stmt(&mut self, f: ArenaFn, args: Vec<StagedVal>) -> BuildResult<()> {
        let e = StagedVal::arena(f, args)?;
        self.state.check_expr(&e.expr, e.owner)?;
        self.push(Stmt::Expr(e.expr))?;
        Ok(())
    }

    /// Emits `if cond { then }`.
    pub fn if_then<F>(&mut self, cond: impl Into<StagedVal>, then_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let cond = cond.into();
        self.state.check_expr(&cond.expr, cond.owner)?;
        if cond.expr.ty != Ty::Bool {
            return Err(BuildError::TypeMismatch {
                context: "if condition",
                expected: "Bool".into(),
                found: cond.expr.ty,
            });
        }
        let mut then_stmts = Vec::new();
        self.state.push_scope()?;
        let res = {
            let mut tb = BlockBuilder {
                state: self.state,
                stmts: &mut then_stmts,
            };
            then_fn(&mut tb)
        };
        self.state.pop_scope();
        res?;
        self.push(Stmt::If {
            cond: cond.expr,
            then: Block { stmts: then_stmts },
            els: None,
        })?;
        Ok(())
    }

    /// Emits `if cond { then } else { els }`.
    pub fn if_else<FT, FE>(
        &mut self,
        cond: impl Into<StagedVal>,
        then_fn: FT,
        else_fn: FE,
    ) -> BuildResult<()>
    where
        FT: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
        FE: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let cond = cond.into();
        self.state.check_expr(&cond.expr, cond.owner)?;
        if cond.expr.ty != Ty::Bool {
            return Err(BuildError::TypeMismatch {
                context: "if condition",
                expected: "Bool".into(),
                found: cond.expr.ty,
            });
        }
        let mut then_stmts = Vec::new();
        self.state.push_scope()?;
        let res = {
            let mut tb = BlockBuilder {
                state: self.state,
                stmts: &mut then_stmts,
            };
            then_fn(&mut tb)
        };
        self.state.pop_scope();
        res?;
        let mut else_stmts = Vec::new();
        self.state.push_scope()?;
        let res = {
            let mut eb = BlockBuilder {
                state: self.state,
                stmts: &mut else_stmts,
            };
            else_fn(&mut eb)
        };
        self.state.pop_scope();
        res?;
        self.push(Stmt::If {
            cond: cond.expr,
            then: Block { stmts: then_stmts },
            els: Some(Block { stmts: else_stmts }),
        })?;
        Ok(())
    }

    /// Emits `while cond { body }`.
    pub fn while_loop<F>(&mut self, cond: impl Into<StagedVal>, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let cond = cond.into();
        self.state.check_expr(&cond.expr, cond.owner)?;
        if cond.expr.ty != Ty::Bool {
            return Err(BuildError::TypeMismatch {
                context: "while condition",
                expected: "Bool".into(),
                found: cond.expr.ty,
            });
        }
        let mut body_stmts = Vec::new();
        self.state.loop_depth += 1;
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut body_stmts,
            };
            body_fn(&mut bb)
        };
        self.state.pop_scope();
        self.state.loop_depth -= 1;
        res?;
        self.push(Stmt::While {
            cond: cond.expr,
            body: Block { stmts: body_stmts },
        })?;
        Ok(())
    }

    /// Emits `loop { body }`.
    pub fn infinite_loop<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let mut body_stmts = Vec::new();
        self.state.loop_depth += 1;
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut body_stmts,
            };
            body_fn(&mut bb)
        };
        self.state.pop_scope();
        self.state.loop_depth -= 1;
        res?;
        self.push(Stmt::Loop {
            body: Block { stmts: body_stmts },
        })?;
        Ok(())
    }

    /// Structured half-open range loop `for var in start..end` over any integer type `T`.
    ///
    /// Advances the internal cursor before running `body_fn`, so `continue_loop()` always
    /// advances to the next iteration without skipping the increment and `start..T::MAX` never
    /// overflows the cursor.
    pub fn for_range<T: IntType, F>(
        &mut self,
        var_name: &str,
        start: TypedVal<T>,
        end: TypedVal<T>,
        body_fn: F,
    ) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>, TypedVal<T>) -> BuildResult<()>,
    {
        self.for_range_val(var_name, start, end, |b, item| {
            body_fn(b, TypedVal::from_val(item)?)
        })
    }

    /// Emits `break;` (leaves the innermost loop without crossing a labeled block or switch).
    pub fn break_loop(&mut self) -> BuildResult<()> {
        let min_label = self.state.active_labels.last().map_or(0, |&(_, d)| d);
        let min_switch = self.state.switch_loop_depths.last().copied().unwrap_or(0);
        let min_depth = min_label.max(min_switch);
        if self.state.loop_depth <= min_depth {
            return Err(BuildError::ControlFlowCrossing(
                "break outside a loop, leaving a switch arm, or crossing a labeled block",
            ));
        }
        self.push(Stmt::Break)?;
        Ok(())
    }

    /// Emits `continue;` (continues the innermost loop without crossing a labeled block).
    pub fn continue_loop(&mut self) -> BuildResult<()> {
        let min_depth = self.state.active_labels.last().map_or(0, |&(_, d)| d);
        if self.state.loop_depth <= min_depth {
            return Err(BuildError::ControlFlowCrossing(
                "continue outside a loop or crossing a labeled block",
            ));
        }
        self.push(Stmt::Continue)?;
        Ok(())
    }

    /// Emits `return;` for a `Ty::Unit` function.
    pub fn ret_unit(&mut self) -> BuildResult<()> {
        if !self.state.active_labels.is_empty() {
            return Err(BuildError::ControlFlowCrossing(
                "return cannot cross a labeled block",
            ));
        }
        if !self.state.ret.is_unit() {
            return Err(BuildError::TypeMismatch {
                context: "return",
                expected: format!("{:?}", self.state.ret),
                found: Ty::Unit,
            });
        }
        self.push(Stmt::Return(None))?;
        Ok(())
    }

    /// Emits `return val;`, checking `val.ty()` against the function's return type.
    pub fn ret(&mut self, val: impl Into<StagedVal>) -> BuildResult<()> {
        if !self.state.active_labels.is_empty() {
            return Err(BuildError::ControlFlowCrossing(
                "return cannot cross a labeled block",
            ));
        }
        let val = val.into();
        self.state.check_expr(&val.expr, val.owner)?;
        if val.expr.ty != self.state.ret {
            return Err(BuildError::TypeMismatch {
                context: "return",
                expected: format!("{:?}", self.state.ret),
                found: val.expr.ty,
            });
        }
        self.push(Stmt::Return(Some(val.expr)))?;
        Ok(())
    }

    /// Emits a lexical statement block `{ ... }`.
    pub fn block<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let mut stmts = Vec::new();
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut stmts,
            };
            body_fn(&mut bb)
        };
        self.state.pop_scope();
        res?;
        self.push(Stmt::Block(Block { stmts }))?;
        Ok(())
    }

    /// Emits a labeled statement block `'l: { ... }` exited via [`Self::exit_unit`].
    pub fn labeled<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>, LabelHandle) -> BuildResult<()>,
    {
        let label = self.state.alloc_label(None)?;
        let handle = LabelHandle {
            fn_id: self.state.fn_id,
            label,
        };
        let mut stmts = Vec::new();
        let depth = self.state.loop_depth;
        self.state.active_labels.push((label, depth));
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut stmts,
            };
            body_fn(&mut bb, handle)
        };
        self.state.pop_scope();
        self.state.active_labels.pop();
        res?;
        self.push(Stmt::Labeled {
            label,
            body: Block { stmts },
        })?;
        Ok(())
    }

    /// Emits `break 'label;` to exit the innermost labeled statement block.
    pub fn exit_unit(&mut self, handle: LabelHandle) -> BuildResult<()> {
        let label = handle.label;
        if handle.fn_id != self.state.fn_id
            || self.state.active_labels.last().map(|&(l, _)| l) != Some(label)
        {
            return Err(BuildError::InvalidLabel(label));
        }
        if let Some(Some(expected)) = self.state.label_tys.get(label.0 as usize) {
            return Err(BuildError::TypeMismatch {
                context: "exit from value block",
                expected: format!("{expected:?}"),
                found: Ty::Unit,
            });
        }
        self.push(Stmt::Exit { label, value: None })?;
        Ok(())
    }

    /// Emits `break 'label value;` to exit the innermost value-producing expression block.
    pub fn exit_val(
        &mut self,
        handle: LabelHandle,
        value: impl Into<StagedVal>,
    ) -> BuildResult<()> {
        let label = handle.label;
        if handle.fn_id != self.state.fn_id
            || self.state.active_labels.last().map(|&(l, _)| l) != Some(label)
        {
            return Err(BuildError::InvalidLabel(label));
        }
        let value = value.into();
        self.state.check_expr(&value.expr, value.owner)?;
        match self.state.label_tys.get(label.0 as usize) {
            Some(Some(expected)) => {
                if &value.expr.ty != expected {
                    return Err(BuildError::TypeMismatch {
                        context: "exit value",
                        expected: format!("{expected:?}"),
                        found: value.expr.ty,
                    });
                }
            }
            Some(None) => {
                return Err(BuildError::TypeMismatch {
                    context: "exit from statement block",
                    expected: "no value (use exit_unit)".into(),
                    found: value.expr.ty,
                });
            }
            None => return Err(BuildError::InvalidLabel(label)),
        }
        self.push(Stmt::Exit {
            label,
            value: Some(value.expr),
        })?;
        Ok(())
    }

    /// Builds a value-producing expression block (`ExprKind::Block`) of type `ty`.
    ///
    /// Every reachable path must exit the block via [`Self::exit_val`].
    pub fn expr_block<F>(&mut self, ty: Ty, body_fn: F) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>, LabelHandle) -> BuildResult<()>,
    {
        let label = self.state.alloc_label(Some(ty.clone()))?;
        let handle = LabelHandle {
            fn_id: self.state.fn_id,
            label,
        };
        let mut stmts = Vec::new();
        let depth = self.state.loop_depth;
        self.state.active_labels.push((label, depth));
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut stmts,
            };
            body_fn(&mut bb, handle)
        };
        self.state.pop_scope();
        self.state.active_labels.pop();
        res?;
        let body = Block { stmts };
        if !block_diverges(&body) {
            return Err(BuildError::ControlFlowCrossing(
                "value block can reach its end without exiting via exit_val",
            ));
        }
        Ok(StagedVal {
            expr: Expr {
                kind: ExprKind::Block { label, body },
                ty,
            },
            owner: ValOwner::for_fn(self.state.fn_id),
        })
    }

    /// Emits a structured integer `switch` (`match`) whose arms each diverge (`return`/`exit`)
    /// and which includes a `default` arm so every backend agrees on unmatched values.
    pub fn switch<F>(&mut self, scrutinee: impl Into<StagedVal>, build: F) -> BuildResult<()>
    where
        F: FnOnce(&mut SwitchBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let scrutinee = scrutinee.into();
        self.state.check_expr(&scrutinee.expr, scrutinee.owner)?;
        let Some(int_ty) = scrutinee.expr.ty.int() else {
            return Err(BuildError::TypeMismatch {
                context: "switch scrutinee",
                expected: "integer".into(),
                found: scrutinee.expr.ty,
            });
        };
        let mut sw = SwitchBuilder {
            state: self.state,
            int_ty,
            seen: HashSet::new(),
            has_default: false,
            arms: Vec::new(),
        };
        build(&mut sw)?;
        if sw.arms.is_empty() {
            return Err(BuildError::InvalidSwitch("switch has no arms".into()));
        }
        if !sw.has_default {
            return Err(BuildError::InvalidSwitch(
                "switch must have a default arm so all backends agree on unmatched values".into(),
            ));
        }
        let arms = sw.arms;
        self.push(Stmt::Switch {
            scrutinee: scrutinee.expr,
            arms,
        })?;
        Ok(())
    }
}

/// Builder for the arms of a [`Stmt::Switch`].
pub struct SwitchBuilder<'a, 'm> {
    state: &'a mut FnState<'m>,
    int_ty: Int,
    seen: HashSet<i128>,
    has_default: bool,
    arms: Vec<Arm>,
}

impl<'a, 'm> SwitchBuilder<'a, 'm> {
    /// Adds a case arm matching any of `cases` (validating range, uniqueness, and divergence).
    pub fn arm<F>(&mut self, cases: &[i128], body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        if cases.is_empty() {
            return Err(BuildError::InvalidSwitch("arm has no case values".into()));
        }
        let mut checked = Vec::with_capacity(cases.len());
        let mut arm_seen = HashSet::with_capacity(cases.len());
        for &c in cases {
            if self.int_ty.wrap(c) != c {
                return Err(BuildError::IntOutOfRange {
                    ty: self.int_ty,
                    value: c,
                });
            }
            if self.seen.contains(&c) || !arm_seen.insert(c) {
                return Err(BuildError::InvalidSwitch(format!(
                    "duplicate switch case {c}"
                )));
            }
            checked.push(c);
        }
        let mut stmts = Vec::new();
        let depth = self.state.loop_depth;
        self.state.switch_loop_depths.push(depth);
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut stmts,
            };
            body_fn(&mut bb)
        };
        self.state.pop_scope();
        self.state.switch_loop_depths.pop();
        res?;
        let body = Block { stmts };
        if !block_diverges(&body) {
            return Err(BuildError::InvalidSwitch(
                "switch arm can fall through; every arm must return, exit, or diverge".into(),
            ));
        }
        self.seen.extend(arm_seen);
        self.arms.push(Arm {
            cases: checked,
            default: false,
            body,
        });
        Ok(())
    }

    /// Adds the single `default` arm (`_ => { ... }`), validating that it diverges.
    pub fn default<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        if self.has_default {
            return Err(BuildError::InvalidSwitch(
                "switch has more than one default arm".into(),
            ));
        }
        let mut stmts = Vec::new();
        let depth = self.state.loop_depth;
        self.state.switch_loop_depths.push(depth);
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut stmts,
            };
            body_fn(&mut bb)
        };
        self.state.pop_scope();
        self.state.switch_loop_depths.pop();
        res?;
        let body = Block { stmts };
        if !block_diverges(&body) {
            return Err(BuildError::InvalidSwitch(
                "switch default arm can fall through; every arm must return, exit, or diverge"
                    .into(),
            ));
        }
        self.has_default = true;
        self.arms.push(Arm {
            cases: Vec::new(),
            default: true,
            body,
        });
        Ok(())
    }
}

/// One alternative of a [`BlockBuilder::matches`] pattern over an integer, as a `matches!`
/// arm spells it
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CasePat {
    /// `_`: every value
    Any,
    /// A literal: that value only
    Eq(i128),
    /// A range with each end included, excluded or open (`lo..=hi`, `lo..hi`, `..=hi`, `lo..`)
    Range(Bound<i128>, Bound<i128>),
}

impl<'a, 'm> BlockBuilder<'a, 'm> {
    /// Whether control can no longer reach the end of the statements built so far
    pub fn diverges(&self) -> bool {
        self.stmts.iter().any(stmt_diverges)
    }

    /// `val` as a value that can be read many times with one evaluation: a literal, constant
    /// or local read (through literal indices and fields) as is, anything else bound to a
    /// fresh local named after `hint` first. The binding is a statement here, so `val` runs
    /// at this point of the block: to keep it inside a short-circuit or a select branch, bind
    /// it within that operand's own [`Self::block_val`]. A local read comes back unbound, so it
    /// reads the local where it is used: an assignment to that local in between shows through
    pub fn once(&mut self, hint: &str, val: impl Into<StagedVal>) -> BuildResult<StagedVal> {
        self.once_before(hint, val, &[])
    }

    /// [`Self::once`] for an operand evaluated before `later`: a local read is bound too when
    /// any of `later` calls, since the call could assign it before the read
    pub fn once_before(
        &mut self,
        hint: &str,
        val: impl Into<StagedVal>,
        later: &[&StagedVal],
    ) -> BuildResult<StagedVal> {
        let val = val.into();
        if is_pure_path(&val.expr) && !later.iter().any(|v| v.expr.has_call()) {
            self.state.check_expr(&val.expr, val.owner)?;
            return Ok(val);
        }
        Ok(self.let_val(hint, val)?.get())
    }

    /// The value `f` builds, run so that anything it binds with [`Self::once`] stays at the
    /// operand position: as is when its operands are all pure paths ([`all_pure`]), as
    /// nothing is bound then, and inside a value block of type `ty` otherwise
    fn in_place<F>(&mut self, ty: Ty, pure: bool, f: F) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
    {
        if pure { f(self) } else { self.block_val(ty, f) }
    }

    /// A value block of type `ty` whose statements `body_fn` builds and whose value is the one
    /// it returns (`{ stmts; value }`)
    pub fn block_val<F>(&mut self, ty: Ty, body_fn: F) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
    {
        self.expr_block(ty, |b, label| {
            let v = body_fn(b)?;
            b.yield_to(label, v)
        })
    }

    /// `if cond { then } else { els }` as a value of type `ty`: only the branch taken runs,
    /// so either may call, assign or fault
    pub fn if_val<FT, FE>(
        &mut self,
        ty: Ty,
        cond: impl Into<StagedVal>,
        then_fn: FT,
        else_fn: FE,
    ) -> BuildResult<StagedVal>
    where
        FT: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
        FE: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
    {
        let cond = cond.into();
        self.expr_block(ty, |b, label| {
            b.if_else(
                cond,
                |t| {
                    let v = then_fn(t)?;
                    t.yield_to(label, v)
                },
                |e| {
                    let v = else_fn(e)?;
                    e.yield_to(label, v)
                },
            )
        })
    }

    /// `loop { .. }` as a value of type `ty`: `body_fn` leaves it only through
    /// [`Self::exit_val`] on the handle it gets, never a bare `break`
    pub fn loop_val<F>(&mut self, ty: Ty, body_fn: F) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>, LabelHandle) -> BuildResult<()>,
    {
        self.expr_block(ty, |b, label| b.infinite_loop(|lb| body_fn(lb, label)))
    }

    /// A `match` on an integer as a value of type `ty`: every arm, the required `default`
    /// among them, gives its value ([`ValueSwitchBuilder`]), and only the arm taken runs
    pub fn switch_val<F>(
        &mut self,
        ty: Ty,
        scrutinee: impl Into<StagedVal>,
        build: F,
    ) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut ValueSwitchBuilder<'_, '_, 'm>) -> BuildResult<()>,
    {
        let scrutinee = scrutinee.into();
        self.expr_block(ty, |b, label| {
            b.switch(scrutinee, |sw| {
                build(&mut ValueSwitchBuilder { inner: sw, label })
            })
        })
    }

    /// A `match` on an integer for its effects, whose arms may fall through to the statement
    /// after it ([`UnitSwitchBuilder`]); an arm cannot `return`, `break` or `continue` past
    /// it, as every backend leaves it through its own label
    pub fn switch_unit<F>(&mut self, scrutinee: impl Into<StagedVal>, build: F) -> BuildResult<()>
    where
        F: FnOnce(&mut UnitSwitchBuilder<'_, '_, 'm>) -> BuildResult<()>,
    {
        let scrutinee = scrutinee.into();
        self.labeled(|b, label| {
            b.switch(scrutinee, |sw| {
                build(&mut UnitSwitchBuilder { inner: sw, label })
            })
        })
    }

    /// `if !cond { on_fail }`, where `on_fail` must leave (return, exit a label, or continue),
    /// as a fault or a disabled action leaves the expression it stops
    pub fn guard<F>(&mut self, cond: impl Into<StagedVal>, on_fail: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let cond = cond.into();
        if cond.expr.ty != Ty::Bool {
            return Err(BuildError::TypeMismatch {
                context: "guard condition",
                expected: "Bool".into(),
                found: cond.expr.ty,
            });
        }
        self.if_then(cond.logical_not()?, |b| {
            on_fail(b)?;
            if b.diverges() {
                Ok(())
            } else {
                Err(BuildError::ControlFlowCrossing(
                    "a guard's failure branch can fall through; it must return, exit or continue",
                ))
            }
        })
    }

    /// The value of a fallible `(value, ok)` result such as a fallible [`ArenaFn`] call's,
    /// evaluated once: when `ok` is false `on_fail` runs and must leave, as [`Self::guard`].
    /// Like a guard it is a statement, so `fallible` runs here, before any later statement
    pub fn unwrap_ok<F>(
        &mut self,
        hint: &str,
        fallible: impl Into<StagedVal>,
        on_fail: F,
    ) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let fallible = fallible.into();
        match fallible.expr.ty.tuple() {
            Some([_, Ty::Bool]) => {}
            _ => {
                return Err(BuildError::TypeMismatch {
                    context: "unwrap_ok operand",
                    expected: "Tuple([T, Bool])".into(),
                    found: fallible.expr.ty,
                });
            }
        }
        self.statements(|b| {
            let r = b.let_val(hint, fallible)?.get();
            b.guard(r.clone().field(1)?, on_fail)?;
            r.field(0)
        })
    }

    /// Whether integer `x` matches any of `pats` (`matches!(x, ..)`), `x` evaluated once
    /// where the result is and the alternatives tested left to right with short-circuit `||`.
    /// A literal outside `x`'s type and a range that holds no value are refused, as `rustc`
    /// refuses them in a pattern
    pub fn matches(&mut self, x: impl Into<StagedVal>, pats: &[CasePat]) -> BuildResult<StagedVal> {
        let x = x.into();
        let Some(it) = x.expr.ty.int() else {
            return Err(BuildError::TypeMismatch {
                context: "matches scrutinee",
                expected: "integer".into(),
                found: x.expr.ty,
            });
        };
        let lit = |v: i128| StagedVal::try_int(it, v);
        // literals are checked before `x` is bound, so a refused pattern emits nothing
        for p in pats {
            match p {
                CasePat::Any => {}
                CasePat::Eq(v) => {
                    lit(*v)?;
                }
                CasePat::Range(lo, hi) => {
                    for b in [lo, hi] {
                        if let Bound::Included(v) | Bound::Excluded(v) = b {
                            lit(*v)?;
                        }
                    }
                    if range_is_empty(it, lo, hi) {
                        return Err(BuildError::InvalidSwitch(format!(
                            "the range pattern ({lo:?}, {hi:?}) holds no {it:?} value"
                        )));
                    }
                }
            }
        }
        let pure = all_pure(&[&x]);
        self.in_place(Ty::Bool, pure, |b| {
            let x = b.once("ws_m", x)?;
            let mut tests = Vec::with_capacity(pats.len());
            for p in pats {
                let t = match p {
                    CasePat::Any => StagedVal::bool(true),
                    CasePat::Eq(v) => x.clone().eq(lit(*v)?)?,
                    CasePat::Range(lo, hi) => {
                        let mut parts = Vec::new();
                        match lo {
                            Bound::Included(v) => parts.push(x.clone().ge(lit(*v)?)?),
                            Bound::Excluded(v) => parts.push(x.clone().gt(lit(*v)?)?),
                            Bound::Unbounded => {}
                        }
                        match hi {
                            Bound::Included(v) => parts.push(x.clone().le(lit(*v)?)?),
                            Bound::Excluded(v) => parts.push(x.clone().lt(lit(*v)?)?),
                            Bound::Unbounded => {}
                        }
                        StagedVal::all(parts)?
                    }
                };
                tests.push(t);
            }
            StagedVal::any(tests)
        })
    }

    /// Half-open range loop `for var in start..end` over a dynamically typed integer, as
    /// [`Self::for_range`]: the cursor advances before the body, so `continue` never skips it
    /// and `start..MAX` never overflows
    pub fn for_range_val<F>(
        &mut self,
        var_name: &str,
        start: impl Into<StagedVal>,
        end: impl Into<StagedVal>,
        body_fn: F,
    ) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>, StagedVal) -> BuildResult<()>,
    {
        let (start, end) = (start.into(), end.into());
        let Some(it) = start.expr.ty.int() else {
            return Err(BuildError::TypeMismatch {
                context: "range start",
                expected: "integer".into(),
                found: start.expr.ty,
            });
        };
        if end.expr.ty != start.expr.ty {
            return Err(BuildError::TypeMismatch {
                context: "range end",
                expected: format!("{:?}", start.expr.ty),
                found: end.expr.ty,
            });
        }
        self.statements(|b| {
            let cursor = b.let_val(&format!("{var_name}_cur"), start)?;
            let end_local = b.let_val(&format!("{var_name}_end"), end)?;
            let cond = cursor.get().lt(end_local.get())?;
            b.while_loop(cond, |b| {
                let item = b.let_val(var_name, cursor.get())?;
                let next = cursor.get().wrapping_add(StagedVal::try_int(it, 1)?)?;
                b.assign_local(&cursor, next)?;
                body_fn(b, item.get())
            })
        })
    }

    /// Leaves value block `label` with `v`, unless the statements already left it
    fn yield_to(&mut self, label: LabelHandle, v: StagedVal) -> BuildResult<()> {
        if self.diverges() {
            return Ok(());
        }
        self.exit_val(label, v)
    }
}

/// Builder for the arms of a value-producing switch ([`BlockBuilder::switch_val`])
pub struct ValueSwitchBuilder<'s, 'a, 'm> {
    inner: &'s mut SwitchBuilder<'a, 'm>,
    label: LabelHandle,
}

impl<'m> ValueSwitchBuilder<'_, '_, 'm> {
    /// The switch's value label, which an arm may leave early through
    /// [`BlockBuilder::exit_val`] with the switch's value
    pub fn label(&self) -> LabelHandle {
        self.label
    }

    /// Adds an arm taking `cases`, whose statements `body_fn` builds and whose value it returns
    pub fn arm<F>(&mut self, cases: &[i128], body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
    {
        let label = self.label;
        self.inner.arm(cases, |b| {
            let v = body_fn(b)?;
            b.yield_to(label, v)
        })
    }

    /// Adds the required `default` arm (`_ => ..`)
    pub fn default<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
    {
        let label = self.label;
        self.inner.default(|b| {
            let v = body_fn(b)?;
            b.yield_to(label, v)
        })
    }
}

/// Builder for the arms of a switch run for its effects ([`BlockBuilder::switch_unit`])
pub struct UnitSwitchBuilder<'s, 'a, 'm> {
    inner: &'s mut SwitchBuilder<'a, 'm>,
    label: LabelHandle,
}

impl<'m> UnitSwitchBuilder<'_, '_, 'm> {
    /// Adds an arm taking `cases`, which continues after the switch when it falls through
    pub fn arm<F>(&mut self, cases: &[i128], body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let label = self.label;
        self.inner.arm(cases, |b| {
            body_fn(b)?;
            b.leave_unit(label)
        })
    }

    /// Adds the required `default` arm (`_ => ..`)
    pub fn default<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let label = self.label;
        self.inner.default(|b| {
            body_fn(b)?;
            b.leave_unit(label)
        })
    }
}

impl BlockBuilder<'_, '_> {
    /// Leaves statement block `label`, unless the statements already left it
    fn leave_unit(&mut self, label: LabelHandle) -> BuildResult<()> {
        if self.diverges() {
            return Ok(());
        }
        self.exit_unit(label)
    }
}

/// The expression reading a [`TypedPlace`]'s place, which is always its local
fn place_read(place: &Place, ty: Ty) -> Expr {
    let local = place.root();
    Expr {
        kind: ExprKind::Local(local),
        ty,
    }
}

/// Whether no value of `it` lies between `lo` and `hi`, both literals of `it`. A `u128`
/// literal past `i128::MAX` is held as its bit pattern, so bounds compare by their place in
/// the type's own order: signed values with the sign bit flipped, `u128` by its bits
fn range_is_empty(it: Int, lo: &Bound<i128>, hi: &Bound<i128>) -> bool {
    let key = |v: i128| {
        let bits = u128::from_ne_bytes(v.to_ne_bytes());
        if it.signed() { bits ^ (1 << 127) } else { bits }
    };
    let lo = match lo {
        Bound::Included(v) => Some(key(*v)),
        Bound::Excluded(v) => key(*v).checked_add(1),
        Bound::Unbounded => Some(key(it.min())),
    };
    let hi = match hi {
        Bound::Included(v) => Some(key(*v)),
        Bound::Excluded(v) => key(*v).checked_sub(1),
        Bound::Unbounded => Some(it.max().map_or(u128::MAX, key)),
    };
    match (lo, hi) {
        (Some(lo), Some(hi)) => lo > hi,
        _ => true,
    }
}

/// Whether every operand is a pure path, which [`BlockBuilder::once`] reads without binding
fn all_pure(operands: &[&StagedVal]) -> bool {
    operands.iter().all(|v| is_pure_path(&v.expr))
}

/// The value of `e` when it is an integer literal
fn lit_int(e: &Expr) -> Option<i128> {
    match e.kind {
        ExprKind::Int(v) => Some(v),
        _ => None,
    }
}

/// Refuses a literal index at or past `len`, which every backend would reject or trap on
fn check_literal_index(idx: &Expr, len: u64) -> BuildResult<()> {
    match lit_int(idx) {
        Some(v) if u64::try_from(v).map_or(true, |i| i >= len) => {
            Err(BuildError::IndexOutOfBounds {
                index: u64::try_from(v).unwrap_or(u64::MAX),
                len,
            })
        }
        _ => Ok(()),
    }
}

/// Whether `e` reads only locals, constants and literals through field and literal-index
/// projections, so reading it again gives the same value and has no effect
fn is_pure_path(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => true,
        ExprKind::Tuple(xs) => xs.is_empty(),
        ExprKind::Field(b, _) => is_pure_path(b),
        ExprKind::Index(b, i) => is_pure_path(b) && lit_int(i).is_some(),
        _ => false,
    }
}

/// Whether `e` references any function-local slot (used by [`StagedVal::from_expr`]).
fn expr_has_local(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Local(_) => true,
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Const(_) => false,
        ExprKind::Sink(s) => s.operands().into_iter().any(expr_has_local),
        ExprKind::Block { body, .. } => block_has_local(body),
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            expr_has_local(x)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => expr_has_local(a) || expr_has_local(b),
        ExprKind::Select(c, a, b) => expr_has_local(c) || expr_has_local(a) || expr_has_local(b),
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs.iter().any(expr_has_local),
        ExprKind::Call { args, .. } => args.iter().any(|a| match a {
            Arg::Value(x) => expr_has_local(x),
            Arg::Place(_) => true,
        }),
    }
}

fn block_has_local(b: &Block) -> bool {
    b.stmts.iter().any(|s| match s {
        Stmt::Let { .. } | Stmt::LetRef { .. } | Stmt::Assign { .. } => true,
        Stmt::Expr(e) | Stmt::Return(Some(e)) | Stmt::Exit { value: Some(e), .. } => {
            expr_has_local(e)
        }
        Stmt::If { cond, then, els } => {
            expr_has_local(cond)
                || block_has_local(then)
                || els.as_ref().is_some_and(block_has_local)
        }
        Stmt::While { cond, body } => expr_has_local(cond) || block_has_local(body),
        Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
            block_has_local(body)
        }
        Stmt::Switch { scrutinee, arms } => {
            expr_has_local(scrutinee) || arms.iter().any(|a| block_has_local(&a.body))
        }
        Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => false,
    })
}

/// Validates that every `SinkCall::Emit` in `b` passes a `[u64; words]` state array.
fn validate_sink_emit_width(b: &Block, words: u64) -> BuildResult<()> {
    fn in_expr(e: &Expr, words: u64) -> BuildResult<()> {
        match &e.kind {
            ExprKind::Sink(SinkCall::Emit(s)) => {
                if !matches!(s.ty.array(), Some((Ty::Int(Int::U64), n)) if n == words) {
                    return Err(BuildError::TypeMismatch {
                        context: "sink.emit",
                        expected: format!("[u64; {words}]"),
                        found: s.ty.clone(),
                    });
                }
                in_expr(s, words)
            }
            ExprKind::Block { body, .. } => validate_sink_emit_width(body, words),
            ExprKind::Sink(s) => s.operands().into_iter().try_for_each(|x| in_expr(x, words)),
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x) => in_expr(x, words),
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                in_expr(a, words)?;
                in_expr(b, words)
            }
            ExprKind::Select(c, a, b) => {
                in_expr(c, words)?;
                in_expr(a, words)?;
                in_expr(b, words)
            }
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs) => xs.iter().try_for_each(|x| in_expr(x, words)),
            ExprKind::Call { args, .. } => args.iter().try_for_each(|a| match a {
                Arg::Value(x) => in_expr(x, words),
                Arg::Place(p) => in_place(p, words),
            }),
            _ => Ok(()),
        }
    }
    fn in_place(p: &Place, words: u64) -> BuildResult<()> {
        match p {
            Place::Local(_) => Ok(()),
            Place::Index(b, i) => {
                in_place(b, words)?;
                in_expr(i, words)
            }
            Place::Field(b, _) => in_place(b, words),
        }
    }
    for s in &b.stmts {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::Exit { value: Some(e), .. } => in_expr(e, words)?,
            Stmt::Assign { place, value } => {
                in_place(place, words)?;
                in_expr(value, words)?;
            }
            Stmt::LetRef { place, .. } => in_place(place, words)?,
            Stmt::If { cond, then, els } => {
                in_expr(cond, words)?;
                validate_sink_emit_width(then, words)?;
                if let Some(els) = els {
                    validate_sink_emit_width(els, words)?;
                }
            }
            Stmt::While { cond, body } => {
                in_expr(cond, words)?;
                validate_sink_emit_width(body, words)?;
            }
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                validate_sink_emit_width(body, words)?;
            }
            Stmt::Switch { scrutinee, arms } => {
                in_expr(scrutinee, words)?;
                for a in arms {
                    validate_sink_emit_width(&a.body, words)?;
                }
            }
            Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => {}
        }
    }
    Ok(())
}

/// The statements through the first one that cannot fall through
pub(crate) fn reachable_stmts(b: &Block) -> &[Stmt] {
    match b.stmts.iter().position(stmt_diverges) {
        Some(last) => &b.stmts[..=last],
        None => &b.stmts,
    }
}

/// Visit expressions in reachable statements, including those in place indices
pub(crate) fn visit_reachable<'a>(b: &'a Block, visit: &mut impl FnMut(&'a Expr)) {
    fn in_expr<'a>(e: &'a Expr, visit: &mut impl FnMut(&'a Expr)) {
        visit(e);
        match &e.kind {
            ExprKind::Block { body, .. } => visit_reachable(body, visit),
            ExprKind::Sink(s) => s.operands().into_iter().for_each(|x| in_expr(x, visit)),
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x) => in_expr(x, visit),
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                in_expr(a, visit);
                in_expr(b, visit);
            }
            ExprKind::Select(c, a, b) => {
                in_expr(c, visit);
                in_expr(a, visit);
                in_expr(b, visit);
            }
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs) => xs.iter().for_each(|x| in_expr(x, visit)),
            ExprKind::Call { args, .. } => args.iter().for_each(|a| match a {
                Arg::Value(x) => in_expr(x, visit),
                Arg::Place(p) => in_place(p, visit),
            }),
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => {}
        }
    }

    fn in_place<'a>(p: &'a Place, visit: &mut impl FnMut(&'a Expr)) {
        match p {
            Place::Local(_) => {}
            Place::Index(b, i) => {
                in_place(b, visit);
                in_expr(i, visit);
            }
            Place::Field(b, _) => in_place(b, visit),
        }
    }
    for s in reachable_stmts(b) {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::Exit { value: Some(e), .. } => in_expr(e, visit),
            Stmt::Assign { place, value } => {
                in_place(place, visit);
                in_expr(value, visit);
            }
            Stmt::LetRef { place, .. } => in_place(place, visit),
            Stmt::If { cond, then, els } => {
                in_expr(cond, visit);
                visit_reachable(then, visit);
                if let Some(els) = els {
                    visit_reachable(els, visit);
                }
            }
            Stmt::While { cond, body } => {
                in_expr(cond, visit);
                visit_reachable(body, visit);
            }
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                visit_reachable(body, visit);
            }
            Stmt::Switch { scrutinee, arms } => {
                in_expr(scrutinee, visit);
                for a in arms {
                    visit_reachable(&a.body, visit);
                }
            }
            Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => {}
        }
    }
}

/// Whether a reachable call reports a pruned successor
pub(crate) fn func_has_sink_pruned(f: &Func) -> bool {
    let mut found = false;
    visit_reachable(&f.body, &mut |e| {
        found |= matches!(e.kind, ExprKind::Sink(SinkCall::Pruned(_)));
    });
    found
}

fn block_diverges(b: &Block) -> bool {
    !Flow::block(b).falls_through
}

fn stmt_diverges(s: &Stmt) -> bool {
    !Flow::stmt(s).falls_through
}

/// Ways control can leave a statement and resume in its enclosing block, loop or label
#[derive(Default)]
struct Flow {
    falls_through: bool,
    breaks: bool,
    exits: bool,
}

impl Flow {
    const NEXT: Self = Self {
        falls_through: true,
        breaks: false,
        exits: false,
    };

    fn block(b: &Block) -> Self {
        let mut flow = Self::NEXT;
        for stmt in &b.stmts {
            let next = Self::stmt(stmt);
            flow.breaks |= next.breaks;
            flow.exits |= next.exits;
            flow.falls_through = next.falls_through;
            if !flow.falls_through {
                break;
            }
        }
        flow
    }

    fn either(self, other: Self) -> Self {
        Self {
            falls_through: self.falls_through || other.falls_through,
            breaks: self.breaks || other.breaks,
            exits: self.exits || other.exits,
        }
    }

    fn stmt(s: &Stmt) -> Self {
        match s {
            Stmt::Return(_) | Stmt::Continue => Self::default(),
            Stmt::Break => Self {
                breaks: true,
                ..Self::default()
            },
            Stmt::Exit { .. } => Self {
                exits: true,
                ..Self::default()
            },
            Stmt::Block(b) => Self::block(b),
            Stmt::If { then, els, .. } => {
                Self::block(then).either(els.as_ref().map_or(Self::NEXT, Self::block))
            }
            Stmt::Switch { arms, .. } => arms
                .iter()
                .map(|a| Self::block(&a.body))
                .reduce(Self::either)
                .unwrap_or(Self::NEXT),
            Stmt::While { body, .. } | Stmt::Loop { body } => {
                let inner = Self::block(body);
                Self {
                    falls_through: matches!(s, Stmt::While { .. }) || inner.breaks,
                    breaks: false,
                    exits: inner.exits,
                }
            }
            // the builder and verifier only permit exits to the innermost label
            Stmt::Labeled { body, .. } => {
                let inner = Self::block(body);
                Self {
                    falls_through: inner.falls_through || inner.exits,
                    exits: false,
                    breaks: inner.breaks,
                }
            }
            Stmt::Let { .. } | Stmt::LetRef { .. } | Stmt::Assign { .. } | Stmt::Expr(_) => {
                Self::NEXT
            }
        }
    }
}

/// Words that a C-family backend reserves or uses for its own names, which a local may not
/// keep; the IR's local names are safe in C, C++, CUDA and MSL alike
const RESERVED: &[&str] = &[
    "auto",
    "break",
    "case",
    "char",
    "const",
    "constant",
    "continue",
    "default",
    "device",
    "do",
    "double",
    "else",
    "enum",
    "extern",
    "float",
    "for",
    "goto",
    "half",
    "if",
    "inline",
    "int",
    "kernel",
    "long",
    "register",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "struct",
    "switch",
    "template",
    "thread",
    "threadgroup",
    "typedef",
    "union",
    "unsigned",
    "void",
    "volatile",
    "while",
    "bool",
    "true",
    "false",
    "uint",
    "ulong",
    "uchar",
    "ushort",
    "array",
    "min",
    "max",
    "abs",
    "select",
    "all",
    "any",
    "clamp",
    "mix",
    "step",
    "sign",
    "popcount",
    "ctz",
    "clz",
    "as_type",
    "vec",
    "fragment",
    "vertex",
    "using",
    "namespace",
    "this",
    "new",
    "delete",
    "class",
    "private",
    "public",
    "protected",
    "operator",
    "friend",
    "virtual",
    "explicit",
    "mutable",
    "catch",
    "throw",
    "try",
    "typename",
    "static_cast",
    "const_cast",
    "dynamic_cast",
    "reinterpret_cast",
    "typeid",
    "wchar_t",
    "char8_t",
    "char16_t",
    "char32_t",
    "co_await",
    "co_return",
    "co_yield",
    "concept",
    "consteval",
    "constinit",
    "requires",
    "final",
    "override",
    "import",
    "module",
    "NULL",
    "_Alignas",
    "_Alignof",
    "_Atomic",
    "_Complex",
    "_Generic",
    "_Imaginary",
    "_Noreturn",
    "_Static_assert",
    "_Thread_local",
    "size_t",
    "ptrdiff_t",
    "and",
    "or",
    "not",
    "xor",
    "bitand",
    "bitor",
    "compl",
    "not_eq",
    "and_eq",
    "or_eq",
    "xor_eq",
    "asm",
    "export",
    "nullptr",
    "decltype",
    "alignas",
    "alignof",
    "constexpr",
    "static_assert",
    "noexcept",
    "thread_local",
    "metal",
    "State",
    "S",
    "W",
    "__global__",
    "__device__",
    "__host__",
    "__shared__",
    "__constant__",
    "threadIdx",
    "blockIdx",
    "blockDim",
    "gridDim",
    "warpSize",
    "_Bool",
    "inline_",
    "main",
];

/// Whether `name` is reserved by a C-family backend (C/C++/CUDA/MSL keyword, `ws_` helper
/// prefix, or `m_` global-constant prefix).
pub(crate) fn is_c_reserved(name: &str) -> bool {
    RESERVED.contains(&name) || name.starts_with("ws_") || name.starts_with("m_")
}

/// Reserved visitor index for a pruned value that could not be reconstructed
pub const INVALID_VISIT: u32 = u32::MAX;

/// The shared check body for a one-based invariant index
pub fn invariant_entry(index: usize) -> String {
    format!("check_invariant_{index}")
}

const SITE_COUNT: &str = "FAULT_SITE_COUNT";
const ACTION_IDS: &str = "SLOT_ACTION_IDS";

pub(crate) fn declares_runner(consts: &[Const]) -> bool {
    consts
        .iter()
        .any(|c| matches!(c.name.as_str(), SITE_COUNT | ACTION_IDS))
}

pub(crate) fn runner_metadata(meta: &Meta) -> [Const; 2] {
    [
        Const {
            name: SITE_COUNT.into(),
            ty: Ty::Int(Int::U64),
            value: ConstVal::Int(meta.sites.len() as i128),
        },
        Const {
            name: ACTION_IDS.into(),
            ty: Ty::Array(
                Box::new(Ty::Int(Int::U32)),
                meta.tlc_action_ids.len() as u64,
            ),
            value: ConstVal::Array(
                meta.tlc_action_ids
                    .iter()
                    .map(|&id| ConstVal::Int(id.into()))
                    .collect(),
            ),
        },
    ]
}

#[cfg(kani)]
mod growth_proofs;
