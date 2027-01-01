//! The checked integer operations: what traps, what proves that it cannot, and the value of the
//! rest
//!
//! Every pass and backend, Cranelift and PTX among them, reads these rules here. An operation
//! evaluates its operands once each, left to right, then tests its trap condition, then
//! computes. A literal operand can prove the test away, which alone lets a pass drop, move or
//! fold the operation

use std::fmt;

use crate::ir::{BinOp, Expr, ExprKind, Int, Intrinsic};

/// What a checked operation traps on
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trap {
    DivideByZero,
    /// `MIN / -1` or `MIN % -1`, whose quotient the type cannot hold
    DivideOverflow,
}

impl fmt::Display for Trap {
    /// The message Rust panics with
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::DivideByZero => "attempt to divide by zero",
            Self::DivideOverflow => "attempt to divide with overflow",
        })
    }
}

/// The operands a division traps on: those whose divisor is `divisor` and, where `dividend` is
/// given, whose dividend is that
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrapTest {
    pub trap: Trap,
    pub dividend: Option<i128>,
    pub divisor: i128,
}

impl TrapTest {
    fn holds(self, x: i128, y: i128) -> bool {
        y == self.divisor && self.dividend.is_none_or(|dividend| x == dividend)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DivisionOp {
    Div,
    Rem,
    DivEuclid,
    RemEuclid,
}

/// A division or remainder of two integers of type `int`
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Division {
    pub op: DivisionOp,
    pub int: Int,
}

impl Division {
    pub fn of_binary(op: BinOp, int: Int) -> Option<Self> {
        let op = match op {
            BinOp::Div => DivisionOp::Div,
            BinOp::Rem => DivisionOp::Rem,
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or => return None,
        };
        Some(Self { op, int })
    }

    pub fn of_intrinsic(k: Intrinsic, int: Int) -> Option<Self> {
        let op = match k {
            Intrinsic::DivEuclid => DivisionOp::DivEuclid,
            Intrinsic::RemEuclid => DivisionOp::RemEuclid,
            Intrinsic::WrappingShl
            | Intrinsic::WrappingShr
            | Intrinsic::Min
            | Intrinsic::Max
            | Intrinsic::Abs
            | Intrinsic::CountOnes
            | Intrinsic::TrailingZeros
            | Intrinsic::LeadingZeros
            | Intrinsic::ReverseBits => return None,
        };
        Some(Self { op, int })
    }

    /// Every test a division of this type makes before it computes, no two of which hold at once.
    /// A zero divisor traps in any type, and the least value of a signed type by -1 traps
    pub fn trap_tests(self) -> impl Iterator<Item = TrapTest> {
        let zero = TrapTest {
            trap: Trap::DivideByZero,
            dividend: None,
            divisor: 0,
        };
        let overflow = self.int.signed().then(|| TrapTest {
            trap: Trap::DivideOverflow,
            dividend: Some(self.int.min()),
            divisor: -1,
        });
        std::iter::once(zero).chain(overflow)
    }

    /// Whether `divisor` is a literal no dividend traps with
    pub(crate) fn proven_by(self, divisor: &Expr) -> bool {
        matches!(divisor.kind, ExprKind::Int(d) if self.trap_tests().all(|test| test.divisor != d))
    }

    fn trap(self, x: i128, y: i128) -> Option<Trap> {
        self.trap_tests()
            .find(|test| test.holds(x, y))
            .map(|test| test.trap)
    }

    /// `x` by `y`, both values of its type, before the result wraps to the type
    pub fn apply(self, x: i128, y: i128) -> Result<i128, Trap> {
        if let Some(trap) = self.trap(x, y) {
            return Err(trap);
        }
        if !self.int.signed() {
            let (x, y) = (bits_of(self.int, x), bits_of(self.int, y));
            return Ok(match self.op {
                DivisionOp::Div | DivisionOp::DivEuclid => x / y,
                DivisionOp::Rem | DivisionOp::RemEuclid => x % y,
            } as i128);
        }
        let (quotient, remainder) = (x / y, x % y);
        Ok(match self.op {
            DivisionOp::Div => quotient,
            DivisionOp::Rem => remainder,
            DivisionOp::DivEuclid if remainder < 0 && y > 0 => quotient - 1,
            DivisionOp::DivEuclid if remainder < 0 => quotient + 1,
            DivisionOp::DivEuclid => quotient,
            // |y| may be i128::MIN, so the sum wraps, as Rust's does
            DivisionOp::RemEuclid if remainder < 0 => remainder.wrapping_add(y.wrapping_abs()),
            DivisionOp::RemEuclid => remainder,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShiftDirection {
    Left,
    /// Fills with the sign bit of a signed type, with zeros otherwise
    Right,
}

/// A shift of an integer of type `int`. Its amount is masked to the width, as Rust's release
/// builds mask it, so it never traps
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shift {
    pub direction: ShiftDirection,
    pub int: Int,
}

impl Shift {
    pub fn left(int: Int) -> Self {
        Self {
            direction: ShiftDirection::Left,
            int,
        }
    }

    pub fn right(int: Int) -> Self {
        Self {
            direction: ShiftDirection::Right,
            int,
        }
    }

    pub(crate) fn of_binary(op: BinOp, int: Int) -> Option<Self> {
        match op {
            BinOp::Shl => Some(Self::left(int)),
            BinOp::Shr => Some(Self::right(int)),
            _ => None,
        }
    }

    pub(crate) fn of_intrinsic(k: Intrinsic, int: Int) -> Option<Self> {
        match k {
            Intrinsic::WrappingShl => Some(Self::left(int)),
            Intrinsic::WrappingShr => Some(Self::right(int)),
            _ => None,
        }
    }

    /// The bits of an amount that count
    pub fn mask(self) -> u32 {
        self.int.bits() - 1
    }

    /// The places an amount of `n`, of any integer type, shifts by
    pub fn places(self, n: i128) -> u32 {
        (n as u32) & self.mask()
    }

    /// The places a literal amount shifts by
    pub fn literal_places(self, amount: &Expr) -> Option<u32> {
        match amount.kind {
            ExprKind::Int(n) => Some(self.places(n)),
            _ => None,
        }
    }

    /// A literal amount below the width, which needs no mask
    pub(crate) fn unmasked(self, amount: &Expr) -> Option<u32> {
        match amount.kind {
            ExprKind::Int(n) if self.in_range(n) => Some(self.places(n)),
            _ => None,
        }
    }

    pub(crate) fn in_range(self, n: i128) -> bool {
        (0..i128::from(self.int.bits())).contains(&n)
    }

    /// `x`, a value of its type, by an amount of `n`, before the result wraps to the type
    pub fn apply(self, x: i128, n: i128) -> i128 {
        let n = self.places(n);
        match self.direction {
            ShiftDirection::Left => x.wrapping_shl(n),
            ShiftDirection::Right if self.int.signed() => x >> n,
            ShiftDirection::Right => (bits_of(self.int, x) >> n) as i128,
        }
    }
}

/// The indices an array of this length takes: an index of any integer type traps unless it is
/// at least zero and below the length, at its full width
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Bounds(pub(crate) u64);

impl Bounds {
    /// Whether `index` is a literal in bounds
    pub(crate) fn proven_by(self, index: &Expr) -> bool {
        matches!(index.kind, ExprKind::Int(i) if self.position(i).is_some())
    }

    /// The position `index` names, or nothing where it traps. A `u128` index past `i128::MAX`
    /// is negative here and out of bounds either way
    pub(crate) fn position(self, index: i128) -> Option<u64> {
        u64::try_from(index).ok().filter(|i| *i < self.0)
    }
}

/// Whether the operation `e` itself performs may trap, whatever its operands do
pub(crate) fn may_trap(e: &Expr) -> bool {
    let unproven = |division: Option<Division>, divisor: &Expr| {
        division.is_some_and(|d| !d.proven_by(divisor))
    };
    match &e.kind {
        ExprKind::Binary(op, l, r) => {
            matches!(op, BinOp::Div | BinOp::Rem)
                && l.ty
                    .int()
                    .is_none_or(|i| unproven(Division::of_binary(*op, i), r))
        }
        ExprKind::Intrinsic(k @ (Intrinsic::DivEuclid | Intrinsic::RemEuclid), xs) => {
            match xs.as_slice() {
                [l, r] => {
                    l.ty.int()
                        .is_none_or(|i| unproven(Division::of_intrinsic(*k, i), r))
                }
                _ => true,
            }
        }
        ExprKind::Index(a, i) => !index_in_bounds(a, i),
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::Local(_)
        | ExprKind::Const(_)
        | ExprKind::Unary(..)
        | ExprKind::Intrinsic(..)
        | ExprKind::Cast(_)
        | ExprKind::Field(..)
        | ExprKind::Select(..)
        | ExprKind::Array(_)
        | ExprKind::Tuple(_)
        | ExprKind::Fill(_)
        | ExprKind::Call { .. }
        | ExprKind::Host(..)
        | ExprKind::Arena(..)
        | ExprKind::Sink(_)
        | ExprKind::Block { .. } => false,
    }
}

/// Whether `a[i]` can never panic: `i` a literal within the length of `a`, an array; a literal
/// out of range still panics whenever it runs, so it is no more safe to speculate or drop
pub fn index_in_bounds(a: &Expr, i: &Expr) -> bool {
    a.ty.array().is_some_and(|(_, n)| Bounds(n).proven_by(i))
}

/// The bits of `x`, a value of type `int`, zero-extended
pub(crate) fn bits_of(int: Int, x: i128) -> u128 {
    let x = x as u128;
    if int.bits() == 128 {
        x
    } else {
        x & ((1u128 << int.bits()) - 1)
    }
}

#[cfg(test)]
mod vectors;
