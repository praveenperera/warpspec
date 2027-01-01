//! Scalar handles whose type parameter is the value's type: [`TypedVal`], [`TypedLocal`] and
//! [`TypedPlace`]

use std::marker::PhantomData;

use super::error::{BuildError, BuildResult};
use super::owner::ValOwner;
use super::staged::{StagedLocal, StagedPlace, StagedVal, place_read};
use crate::ir::{BinOp, Expr, ExprKind, Int, Intrinsic, Local, Place, Ty, UnOp};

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

/// A compile-time typed expression handle wrapping an [`Expr`] guaranteed to have type `T`.
#[derive(Clone, Debug, PartialEq)]
pub struct TypedVal<T: IrType> {
    pub(super) expr: Expr,
    pub(super) owner: ValOwner,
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

/// Compile-time typed local variable handle, bound to the [`FnBuilder`](super::FnBuilder) that created it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedLocal<T: IrType> {
    pub(super) fn_id: u64,
    pub(super) local: Local,
    pub(super) name: String,
    pub(super) shared: bool,
    pub(super) _marker: PhantomData<T>,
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

/// Compile-time typed assignable place handle, bound to the [`FnBuilder`](super::FnBuilder) that created it.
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
