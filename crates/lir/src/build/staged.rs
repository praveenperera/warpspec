//! Handles whose type is chosen as the module is generated: [`StagedVal`], [`StagedLocal`],
//! [`StagedPlace`], [`StagedArg`] and [`ConstRef`]

use super::block::BlockBuilder;
use super::error::{BuildError, BuildResult};
use super::owner::ValOwner;
use super::typed::TypedVal;
use crate::analysis::{Bounds, Shift};
use crate::ir::{
    ArenaFn, BinOp, Expr, ExprKind, HostFn, Int, Intrinsic, Local, Place, Stmt, Ty, UnOp,
};
use crate::walk::{Node, Walk};

/// A typed IR expression carrying its [`Ty`], validated on every construction operation.
#[derive(Clone, Debug, PartialEq)]
pub struct StagedVal {
    pub(super) expr: Expr,
    pub(super) owner: ValOwner,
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

    fn unary_int(self, op: UnOp, context: &'static str) -> BuildResult<Self> {
        let Some(i) = self.expr.ty.int() else {
            return Err(BuildError::TypeMismatch {
                context,
                expected: "integer".into(),
                found: self.expr.ty,
            });
        };
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Unary(op, Box::new(self.expr)),
                ty: Ty::Int(i),
            },
            owner: self.owner,
        })
    }

    pub fn bit_not(self) -> BuildResult<Self> {
        self.unary_int(UnOp::BitNot, "UnOp::BitNot")
    }

    pub fn wrapping_neg(self) -> BuildResult<Self> {
        self.unary_int(UnOp::Neg, "UnOp::Neg")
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
            (_, Some(amount), Some(i))
                if Shift::of_binary(op, i).is_some_and(|shift| !shift.in_range(amount)) =>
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
        let arity = k.arity();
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
        let elem_ty = check_array_index(&self.expr.ty, &idx, "array index base", "array index")?;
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
        let field_ty = check_tuple_field(&self.expr.ty, index, "tuple field base")?;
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
        let (exprs, owner) = check_call_args(
            || format!("HostFn::{}", f.name()),
            "host call argument",
            &param_tys,
            args,
        )?;
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Host(f, exprs),
                ty: ret_ty,
            },
            owner,
        })
    }

    /// Constructs a checked call into the interned-value arena ([`ArenaFn`]).
    pub fn arena(f: ArenaFn, args: Vec<StagedVal>) -> BuildResult<Self> {
        let (param_tys, ret_ty) = f.sig();
        let (exprs, owner) = check_call_args(
            || format!("ArenaFn::{}", f.name()),
            "arena call argument",
            &param_tys,
            args,
        )?;
        Ok(Self {
            expr: Expr {
                kind: ExprKind::Arena(f, exprs),
                ty: ret_ty,
            },
            owner,
        })
    }
}

/// Handle to a declared local variable inside a function.
#[derive(Clone, Debug, PartialEq)]
pub struct StagedLocal {
    pub(super) fn_id: u64,
    pub(super) local: Local,
    pub(super) name: String,
    pub(super) ty: Ty,
    pub(super) shared: bool,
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
    pub(super) fn_id: u64,
    pub(super) place: Place,
    pub(super) ty: Ty,
    pub(super) root_name: String,
    pub(super) shared: bool,
    pub(super) index_owner: ValOwner,
    /// The same place as an expression that reads it
    pub(super) read: Expr,
}

impl StagedPlace {
    /// Captures each index before a read and a later assignment through the same place
    pub(super) fn bind_indices(self, b: &mut BlockBuilder<'_, '_>) -> BuildResult<Self> {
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
            ty: b.state.local_ty(local).clone(),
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
        let elem_ty = check_array_index(&self.ty, &idx, "place index base", "place index")?;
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
        let field_ty = check_tuple_field(&self.ty, index, "place field base")?;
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

    pub(super) fn ty(&self) -> &Ty {
        match self {
            Self::Value(v) => v.ty(),
            Self::Place(p) => p.ty(),
        }
    }
}

/// Handle to a declared module constant.
#[derive(Clone, Debug, PartialEq)]
pub struct ConstRef {
    pub(super) mod_id: u64,
    pub(super) name: String,
    pub(super) ty: Ty,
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

/// The expression reading a [`TypedPlace`](super::TypedPlace)'s place, which is always its local
pub(super) fn place_read(place: &Place, ty: Ty) -> Expr {
    let local = place.root();
    Expr {
        kind: ExprKind::Local(local),
        ty,
    }
}

/// Whether every operand is a pure path, which [`BlockBuilder::once`] reads without binding
pub(super) fn all_pure(operands: &[&StagedVal]) -> bool {
    operands.iter().all(|v| is_pure_path(&v.expr))
}

/// The value of `e` when it is an integer literal
pub(super) fn lit_int(e: &Expr) -> Option<i128> {
    match e.kind {
        ExprKind::Int(v) => Some(v),
        _ => None,
    }
}

/// Refuses a literal index at or past `len`, which every backend would reject or trap on
fn check_literal_index(idx: &Expr, len: u64) -> BuildResult<()> {
    match lit_int(idx) {
        Some(v) if Bounds(len).position(v).is_none() => Err(BuildError::IndexOutOfBounds {
            index: u64::try_from(v).unwrap_or(u64::MAX),
            len,
        }),
        _ => Ok(()),
    }
}

/// Validates array indexing (`base[idx]`) and returns the element type.
fn check_array_index(
    base_ty: &Ty,
    idx: &StagedVal,
    base_context: &'static str,
    index_context: &'static str,
) -> BuildResult<Ty> {
    let Some((elem_ty, len)) = base_ty.array() else {
        return Err(BuildError::TypeMismatch {
            context: base_context,
            expected: "Array".into(),
            found: base_ty.clone(),
        });
    };
    if idx.expr.ty != Ty::Int(Int::U64) {
        return Err(BuildError::TypeMismatch {
            context: index_context,
            expected: "Int(U64)".into(),
            found: idx.expr.ty.clone(),
        });
    }
    check_literal_index(&idx.expr, len)?;
    Ok(elem_ty.clone())
}

/// Validates tuple field projection (`base.index`) and returns the field type.
fn check_tuple_field(base_ty: &Ty, index: u32, base_context: &'static str) -> BuildResult<Ty> {
    let Some(fields) = base_ty.tuple() else {
        return Err(BuildError::TypeMismatch {
            context: base_context,
            expected: "Tuple".into(),
            found: base_ty.clone(),
        });
    };
    let Some(field_ty) = fields.get(index as usize) else {
        return Err(BuildError::FieldOutOfBounds {
            index,
            len: fields.len(),
        });
    };
    Ok(field_ty.clone())
}

/// Validates the arity and argument types of a fixed-signature call ([`HostFn`] or [`ArenaFn`])
/// and merges argument owners.
fn check_call_args(
    arity_context: impl FnOnce() -> String,
    arg_context: &'static str,
    param_tys: &[Ty],
    args: Vec<StagedVal>,
) -> BuildResult<(Vec<Expr>, ValOwner)> {
    if args.len() != param_tys.len() {
        return Err(BuildError::ArityMismatch {
            context: arity_context(),
            expected: param_tys.len(),
            found: args.len(),
        });
    }
    let mut owner = ValOwner::NONE;
    let mut exprs = Vec::with_capacity(args.len());
    for (a, expected) in args.into_iter().zip(param_tys) {
        if &a.expr.ty != expected {
            return Err(BuildError::TypeMismatch {
                context: arg_context,
                expected: format!("{expected:?}"),
                found: a.expr.ty,
            });
        }
        owner = owner.merge(a.owner);
        exprs.push(a.expr);
    }
    Ok((exprs, owner))
}

/// Whether `e` reads only locals, constants and literals through field and literal-index
/// projections, so reading it again gives the same value and has no effect
pub(super) fn is_pure_path(e: &Expr) -> bool {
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
    Node::Expr(e).any(Walk::All, |n| match n {
        Node::Place(..) => true,
        Node::Expr(x) => matches!(x.kind, ExprKind::Local(_)),
        Node::Stmt(s) => matches!(
            s,
            Stmt::Let { .. } | Stmt::LetRef { .. } | Stmt::Assign { .. }
        ),
        Node::Block(_) => false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::ModuleBuilder;
    use crate::ir::Pass;

    #[test]
    fn shared_staged_checks_preserve_exact_error_contexts() {
        assert_eq!(
            StagedVal::bool(true).bit_not().unwrap_err(),
            BuildError::TypeMismatch {
                context: "UnOp::BitNot",
                expected: "integer".into(),
                found: Ty::Bool,
            }
        );
        assert_eq!(
            StagedVal::bool(true).wrapping_neg().unwrap_err(),
            BuildError::TypeMismatch {
                context: "UnOp::Neg",
                expected: "integer".into(),
                found: Ty::Bool,
            }
        );

        assert_eq!(
            StagedVal::host(HostFn::RegGet, vec![StagedVal::u64(0)]).unwrap_err(),
            BuildError::ArityMismatch {
                context: "HostFn::reg_get".into(),
                expected: 2,
                found: 1,
            }
        );
        assert_eq!(
            StagedVal::host(
                HostFn::RegGet,
                vec![StagedVal::bool(true), StagedVal::i64(0)]
            )
            .unwrap_err(),
            BuildError::TypeMismatch {
                context: "host call argument",
                expected: format!("{:?}", Ty::Int(Int::U64)),
                found: Ty::Bool,
            }
        );
        assert_eq!(
            StagedVal::arena(ArenaFn::Eq, vec![StagedVal::u64(0)]).unwrap_err(),
            BuildError::ArityMismatch {
                context: "ArenaFn::eq".into(),
                expected: 2,
                found: 1,
            }
        );
        assert_eq!(
            StagedVal::arena(ArenaFn::Eq, vec![StagedVal::bool(true), StagedVal::u32(0)])
                .unwrap_err(),
            BuildError::TypeMismatch {
                context: "arena call argument",
                expected: format!("{:?}", Ty::Int(Int::U32)),
                found: Ty::Bool,
            }
        );

        assert_eq!(
            StagedVal::u64(0).index(StagedVal::u64(0)).unwrap_err(),
            BuildError::TypeMismatch {
                context: "array index base",
                expected: "Array".into(),
                found: Ty::Int(Int::U64),
            }
        );
        assert_eq!(
            StagedVal::fill(StagedVal::u64(0), 2)
                .index(StagedVal::u32(0))
                .unwrap_err(),
            BuildError::TypeMismatch {
                context: "array index",
                expected: "Int(U64)".into(),
                found: Ty::Int(Int::U32),
            }
        );
        assert_eq!(
            StagedVal::u64(0).field(0).unwrap_err(),
            BuildError::TypeMismatch {
                context: "tuple field base",
                expected: "Tuple".into(),
                found: Ty::Int(Int::U64),
            }
        );
        assert_eq!(
            StagedVal::tuple(vec![StagedVal::u64(0)])
                .field(1)
                .unwrap_err(),
            BuildError::FieldOutOfBounds { index: 1, len: 1 }
        );

        let mut m = ModuleBuilder::new();
        m.func("places", Ty::Unit, false, |f| {
            let scalar = f.param("s", Ty::Int(Int::U64), Pass::Value)?;
            let arr = f.param("a", Ty::Array(Box::new(Ty::Int(Int::U64)), 2), Pass::Value)?;
            let tup = f.param("t", Ty::Tuple(vec![Ty::Int(Int::U64)]), Pass::Value)?;
            assert_eq!(
                scalar.place().index(StagedVal::u64(0)).unwrap_err(),
                BuildError::TypeMismatch {
                    context: "place index base",
                    expected: "Array".into(),
                    found: Ty::Int(Int::U64),
                }
            );
            assert_eq!(
                arr.place().index(StagedVal::u32(0)).unwrap_err(),
                BuildError::TypeMismatch {
                    context: "place index",
                    expected: "Int(U64)".into(),
                    found: Ty::Int(Int::U32),
                }
            );
            assert_eq!(
                scalar.place().field(0).unwrap_err(),
                BuildError::TypeMismatch {
                    context: "place field base",
                    expected: "Tuple".into(),
                    found: Ty::Int(Int::U64),
                }
            );
            assert_eq!(
                tup.place().field(1).unwrap_err(),
                BuildError::FieldOutOfBounds { index: 1, len: 1 }
            );
            Ok(())
        })
        .unwrap();
    }
}
