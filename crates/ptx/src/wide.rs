//! 128-bit integers as pairs of 64-bit registers, low half first
//!
//! PTX has no 128-bit arithmetic, so each operation is built from 64-bit instructions:
//! additions and subtractions through the carry flag (`add.cc`/`addc`, `sub.cc`/`subc`),
//! products from `mul.lo`, `mul.hi` and `mad.lo`, shifts from shifts of both halves (PTX
//! clamps an amount past 64, which the formulas below lean on), and comparisons from the
//! high halves, typed by signedness, then the low halves, unsigned. Division and remainder
//! call [`Helper`] functions, written into the module only when a model divides 128-bit
//! values. Every operation keeps Rust's release semantics: results wrap, and where Rust panics
//! the call site traps on them, and divides by 1

use std::collections::BTreeSet;

use warpspec_lir::analysis::{Division, DivisionOp};

use crate::isa::{Body, Carry, Class, Cmp, Function, Inst, It, Kind, Op1, Op2, PLogic, Reg, Src};
use crate::lower::Trap;

/// A 128-bit integer's halves, each a 64-bit register
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Wide {
    pub lo: Reg,
    pub hi: Reg,
}

const ADD_CC: Carry = Carry {
    sub: false,
    cin: false,
    cout: true,
};
const ADDC: Carry = Carry {
    sub: false,
    cin: true,
    cout: false,
};
const SUB_CC: Carry = Carry {
    sub: true,
    cin: false,
    cout: true,
};
const SUBC: Carry = Carry {
    sub: true,
    cin: true,
    cout: false,
};

/// A helper function that 128-bit division calls, written once per module that needs it
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Helper {
    /// `ws_divmod_u128(a, b) -> (a / b, a % b)`, unsigned, `b` not zero
    DivmodU128,
    /// `ws_divmod_i128(a, b) -> (a / b, a % b)`, truncating, `b` not zero and not
    /// `MIN / -1`; calls [`Helper::DivmodU128`]
    DivmodI128,
}

impl Helper {
    fn name(self) -> &'static str {
        match self {
            Helper::DivmodU128 => "ws_divmod_u128",
            Helper::DivmodI128 => "ws_divmod_i128",
        }
    }
}

/// Fresh registers for a 128-bit variable
pub(crate) fn var(b: &mut Body) -> Wide {
    Wide {
        lo: b.reg(Class::B64),
        hi: b.reg(Class::B64),
    }
}

/// The constant `v`
pub(crate) fn imm(b: &mut Body, v: u128) -> Wide {
    Wide {
        lo: b.imm(Class::B64, v as u64),
        hi: b.imm(Class::B64, (v >> 64) as u64),
    }
}

/// Copies `x` into `d`'s registers
pub(crate) fn mov(b: &mut Body, d: Wide, x: Wide) {
    b.push(Inst::Mov {
        d: d.lo,
        a: Src::Reg(x.lo),
    });
    b.push(Inst::Mov {
        d: d.hi,
        a: Src::Reg(x.hi),
    });
}

/// `x` copied into fresh registers
pub(crate) fn copy(b: &mut Body, x: Wide) -> Wide {
    Wide {
        lo: b.copy(x.lo),
        hi: b.copy(x.hi),
    }
}

/// The 64-bit register `v`, extended to 128 bits by `signed`
pub(crate) fn extend(b: &mut Body, v: Reg, signed: bool) -> Wide {
    let hi = if signed {
        b.op2(Op2::Shr, It::S64, v, 63u64)
    } else {
        b.imm(Class::B64, 0)
    };
    Wide { lo: v, hi }
}

pub(crate) fn add(b: &mut Body, x: Wide, y: Wide) -> Wide {
    let lo = b.carry(ADD_CC, x.lo, y.lo);
    let hi = b.carry(ADDC, x.hi, y.hi);
    Wide { lo, hi }
}

pub(crate) fn sub(b: &mut Body, x: Wide, y: Wide) -> Wide {
    let lo = b.carry(SUB_CC, x.lo, y.lo);
    let hi = b.carry(SUBC, x.hi, y.hi);
    Wide { lo, hi }
}

/// Two's-complement negation, wrapping
pub(crate) fn neg(b: &mut Body, x: Wide) -> Wide {
    let lo = b.carry(SUB_CC, 0u64, x.lo);
    let hi = b.carry(SUBC, 0u64, x.hi);
    Wide { lo, hi }
}

/// The low 128 bits of the product, which signedness does not change
pub(crate) fn mul(b: &mut Body, x: Wide, y: Wide) -> Wide {
    let lo = b.op2(Op2::Mul, It::U64, x.lo, y.lo);
    let h = b.op2(Op2::MulHi, It::U64, x.lo, y.lo);
    let h = b.mad_lo(x.lo, y.hi, h);
    let hi = b.mad_lo(x.hi, y.lo, h);
    Wide { lo, hi }
}

/// A bitwise `op` (and, or, xor) of each half
pub(crate) fn bitwise(b: &mut Body, op: Op2, x: Wide, y: Wide) -> Wide {
    Wide {
        lo: b.op2(op, It::U64, x.lo, y.lo),
        hi: b.op2(op, It::U64, x.hi, y.hi),
    }
}

pub(crate) fn not(b: &mut Body, x: Wide) -> Wide {
    Wide {
        lo: b.op1(Op1::Not, It::U64, x.lo),
        hi: b.op1(Op1::Not, It::U64, x.hi),
    }
}

/// `p ? x : y`
pub(crate) fn select(b: &mut Body, p: Reg, x: Wide, y: Wide) -> Wide {
    Wide {
        lo: b.selp(It::U64, x.lo, y.lo, p),
        hi: b.selp(It::U64, x.hi, y.hi, p),
    }
}

/// `x << n`, the amount already masked to 0..128: a 32-bit register or an immediate
pub(crate) fn shl(b: &mut Body, x: Wide, n: Src) -> Wide {
    match n {
        Src::Imm(0) => copy(b, x),
        Src::Imm(n) if n < 64 => {
            let lo = b.op2(Op2::Shl, It::U64, x.lo, n);
            let h = b.op2(Op2::Shl, It::U64, x.hi, n);
            let c = b.op2(Op2::Shr, It::U64, x.lo, 64 - n);
            let hi = b.op2(Op2::Or, It::U64, h, c);
            Wide { lo, hi }
        }
        Src::Imm(n) => {
            let lo = b.imm(Class::B64, 0);
            let hi = b.op2(Op2::Shl, It::U64, x.lo, n - 64);
            Wide { lo, hi }
        }
        Src::Reg(n) => {
            // an amount past 64, and 64 - n or n - 64 wrapped past it, shifts everything out,
            // so of the three terms of the high half only the ones that apply are nonzero
            let lo = b.op2(Op2::Shl, It::U64, x.lo, n);
            let h = b.op2(Op2::Shl, It::U64, x.hi, n);
            let up = b.op2(Op2::Sub, It::U32, 64u64, n);
            let c = b.op2(Op2::Shr, It::U64, x.lo, up);
            let down = b.op2(Op2::Sub, It::U32, n, 64u64);
            let f = b.op2(Op2::Shl, It::U64, x.lo, down);
            let h = b.op2(Op2::Or, It::U64, h, c);
            let hi = b.op2(Op2::Or, It::U64, h, f);
            Wide { lo, hi }
        }
    }
}

/// `x >> n`, arithmetic when `signed`, the amount already masked to 0..128
pub(crate) fn shr(b: &mut Body, signed: bool, x: Wide, n: Src) -> Wide {
    let ht = It::of(true, signed);
    match n {
        Src::Imm(0) => copy(b, x),
        Src::Imm(n) if n < 64 => {
            let hi = b.op2(Op2::Shr, ht, x.hi, n);
            let l = b.op2(Op2::Shr, It::U64, x.lo, n);
            let c = b.op2(Op2::Shl, It::U64, x.hi, 64 - n);
            let lo = b.op2(Op2::Or, It::U64, l, c);
            Wide { lo, hi }
        }
        Src::Imm(n) => {
            let lo = b.op2(Op2::Shr, ht, x.hi, n - 64);
            let hi = if signed {
                b.op2(Op2::Shr, It::S64, x.hi, 63u64)
            } else {
                b.imm(Class::B64, 0)
            };
            Wide { lo, hi }
        }
        Src::Reg(n) => {
            // an arithmetic shift past 64 fills with the sign, so a shift of the high half
            // by n - 64 wrapped would not vanish: the low half picks its case
            let hi = b.op2(Op2::Shr, ht, x.hi, n);
            let l = b.op2(Op2::Shr, It::U64, x.lo, n);
            let up = b.op2(Op2::Sub, It::U32, 64u64, n);
            let c = b.op2(Op2::Shl, It::U64, x.hi, up);
            let small = b.op2(Op2::Or, It::U64, l, c);
            let down = b.op2(Op2::Sub, It::U32, n, 64u64);
            let big = b.op2(Op2::Shr, ht, x.hi, down);
            let under = b.setp(Cmp::Lt, It::U32, n, 64u64);
            let lo = b.selp(It::U64, small, big, under);
            Wide { lo, hi }
        }
    }
}

/// Whether `x` holds the bits of `v`
fn equals(b: &mut Body, x: Wide, v: i128) -> Reg {
    if v == 0 {
        let or = b.op2(Op2::Or, It::U64, x.lo, x.hi);
        return b.setp(Cmp::Eq, It::U64, or, 0u64);
    }
    let v = imm(b, v as u128);
    cmp(b, Cmp::Eq, false, x, v)
}

/// `x c y`, a predicate, ordered as signed or unsigned 128-bit values
pub(crate) fn cmp(b: &mut Body, c: Cmp, signed: bool, x: Wide, y: Wide) -> Reg {
    match c {
        Cmp::Eq | Cmp::Ne => {
            let l = b.setp(c, It::U64, x.lo, y.lo);
            let h = b.setp(c, It::U64, x.hi, y.hi);
            b.plogic(
                if c == Cmp::Eq {
                    PLogic::And
                } else {
                    PLogic::Or
                },
                l,
                h,
            )
        }
        _ => {
            // the high halves decide unless they are equal, then the low halves do
            let strict = match c {
                Cmp::Lt | Cmp::Le => Cmp::Lt,
                _ => Cmp::Gt,
            };
            let hs = b.setp(strict, It::of(true, signed), x.hi, y.hi);
            let he = b.setp(Cmp::Eq, It::U64, x.hi, y.hi);
            let ls = b.setp(c, It::U64, x.lo, y.lo);
            let low = b.plogic(PLogic::And, he, ls);
            b.plogic(PLogic::Or, hs, low)
        }
    }
}

/// Whether `x`, signed, is negative
fn negative(b: &mut Body, x: Wide) -> Reg {
    b.setp(Cmp::Lt, It::S64, x.hi, 0u64)
}

/// The wrapping absolute value of `x`, signed
pub(crate) fn abs(b: &mut Body, x: Wide) -> Wide {
    let n = negative(b, x);
    let nx = neg(b, x);
    select(b, n, nx, x)
}

/// The ones in `x`, a 32-bit result
pub(crate) fn popc(b: &mut Body, x: Wide) -> Reg {
    let l = b.op1(Op1::Popc, It::U64, x.lo);
    let h = b.op1(Op1::Popc, It::U64, x.hi);
    b.op2(Op2::Add, It::U32, l, h)
}

/// The leading zeros of `x`, a 32-bit result
pub(crate) fn clz(b: &mut Body, x: Wide) -> Reg {
    let h = b.op1(Op1::Clz, It::U64, x.hi);
    let l = b.op1(Op1::Clz, It::U64, x.lo);
    let l = b.op2(Op2::Add, It::U32, l, 64u64);
    let z = b.setp(Cmp::Eq, It::U64, x.hi, 0u64);
    b.selp(It::U32, l, h, z)
}

/// The bits of `x` in reverse order: each half reversed, and the halves swapped
pub(crate) fn brev(b: &mut Body, x: Wide) -> Wide {
    let lo = b.op1(Op1::Brev, It::U64, x.hi);
    let hi = b.op1(Op1::Brev, It::U64, x.lo);
    Wide { lo, hi }
}

/// The trailing zeros of `x`, 128 for zero, a 32-bit result
pub(crate) fn ctz(b: &mut Body, x: Wide) -> Reg {
    let ctz64 = |b: &mut Body, v: Reg| {
        let r = b.op1(Op1::Brev, It::U64, v);
        b.op1(Op1::Clz, It::U64, r)
    };
    let l = ctz64(b, x.lo);
    let h = ctz64(b, x.hi);
    let h = b.op2(Op2::Add, It::U32, h, 64u64);
    let z = b.setp(Cmp::Eq, It::U64, x.lo, 0u64);
    b.selp(It::U32, h, l, z)
}

/// `x` by `y`, trapping on what [`Division::trap_tests`] gives, where it divides by 1. The quotient
/// and remainder come from a helper function, added to `helpers` for the module to write
pub(crate) fn divide(
    b: &mut Body,
    helpers: &mut BTreeSet<Helper>,
    division: Division,
    x: Wide,
    mut y: Wide,
    trap: &mut Trap,
) -> Wide {
    for test in division.trap_tests() {
        let dividend = test.dividend.map(|dividend| equals(b, x, dividend));
        let divisor = equals(b, y, test.divisor);
        let p = match dividend {
            Some(dividend) => b.plogic(PLogic::And, dividend, divisor),
            None => divisor,
        };
        trap.when(b, p);
        let one = imm(b, 1);
        y = select(b, p, one, y);
    }
    let signed = division.int.signed();
    helpers.insert(Helper::DivmodU128);
    let f = if signed {
        helpers.insert(Helper::DivmodI128);
        Helper::DivmodI128
    } else {
        Helper::DivmodU128
    };
    let (q, r) = call_divmod(b, f, x, y);
    match (division.op, signed) {
        (DivisionOp::Div, _) | (DivisionOp::DivEuclid, false) => q,
        (DivisionOp::Rem, _) | (DivisionOp::RemEuclid, false) => r,
        (DivisionOp::DivEuclid, true) => {
            // r < 0: q - 1 for a positive divisor, q + 1 for a negative one
            let neg_r = negative(b, r);
            let yneg = negative(b, y);
            let one = imm(b, 1);
            let minus_one = imm(b, u128::MAX);
            let correction = select(b, yneg, one, minus_one);
            let adj = add(b, q, correction);
            select(b, neg_r, adj, q)
        }
        (DivisionOp::RemEuclid, true) => {
            // r < 0: r + |y|, which wraps for |MIN| as Rust's does
            let neg_r = negative(b, r);
            let ay = abs(b, y);
            let fixed = add(b, r, ay);
            select(b, neg_r, fixed, r)
        }
    }
}

/// `(x / y, x % y)` from helper `f`
fn call_divmod(b: &mut Body, f: Helper, x: Wide, y: Wide) -> (Wide, Wide) {
    let rs = b.call_n(f.name(), &[Class::B64; 4], vec![x.lo, x.hi, y.lo, y.hi]);
    (
        Wide {
            lo: rs[0],
            hi: rs[1],
        },
        Wide {
            lo: rs[2],
            hi: rs[3],
        },
    )
}

/// The functions of `helpers`, each after the helpers it calls
pub(crate) fn helper_funcs(helpers: &BTreeSet<Helper>) -> Vec<Function> {
    // the set's order is the dependency order: the unsigned division comes first
    helpers.iter().map(|&h| helper_func(h)).collect()
}

fn helper_func(h: Helper) -> Function {
    let mut b = Body::default();
    let params: Vec<Reg> = (0..4).map(|_| b.reg(Class::B64)).collect();
    let rets: Vec<Reg> = (0..4).map(|_| b.reg(Class::B64)).collect();
    let x = Wide {
        lo: params[0],
        hi: params[1],
    };
    let y = Wide {
        lo: params[2],
        hi: params[3],
    };
    let done = |b: &mut Body, q: Wide, r: Wide| {
        for (d, v) in rets.iter().zip([q.lo, q.hi, r.lo, r.hi]) {
            b.push(Inst::Mov {
                d: *d,
                a: Src::Reg(v),
            });
        }
        b.push(Inst::Ret);
    };
    match h {
        Helper::DivmodU128 => udivmod_body(&mut b, x, y, done),
        Helper::DivmodI128 => {
            // the magnitudes' division, then the quotient negative when the signs differ
            // and the remainder of the dividend's sign; |MIN| is 2^127 unsigned
            let xn = negative(&mut b, x);
            let yn = negative(&mut b, y);
            let ux = abs(&mut b, x);
            let uy = abs(&mut b, y);
            let (q, r) = call_divmod(&mut b, Helper::DivmodU128, ux, uy);
            let qn = b.plogic(PLogic::Xor, xn, yn);
            let nq = neg(&mut b, q);
            let q = select(&mut b, qn, nq, q);
            let nr = neg(&mut b, r);
            let r = select(&mut b, xn, nr, r);
            done(&mut b, q, r);
        }
    }
    Function {
        name: h.name().to_string(),
        kind: Kind::Func { params, rets },
        body: b,
    }
}

/// Unsigned 128-bit `(x / y, x % y)` for `y` not zero: 64-bit division when both fit, else
/// shift-and-subtract from the divisor aligned under the dividend's top bit, one quotient bit
/// a step
fn udivmod_body(b: &mut Body, x: Wide, y: Wide, done: impl Fn(&mut Body, Wide, Wide)) {
    let highs = b.op2(Op2::Or, It::U64, x.hi, y.hi);
    let narrow = b.setp(Cmp::Eq, It::U64, highs, 0u64);
    let general = b.label();
    b.branch(narrow, false, general);
    let q = b.op2(Op2::Div, It::U64, x.lo, y.lo);
    let r = b.op2(Op2::Rem, It::U64, x.lo, y.lo);
    let q = extend(b, q, false);
    let r = extend(b, r, false);
    done(b, q, r);

    b.place(general);
    let below = cmp(b, Cmp::Lt, false, x, y);
    let long = b.label();
    b.branch(below, false, long);
    let zero = imm(b, 0);
    done(b, zero, x);

    b.place(long);
    // x >= y > 0, so y's leading zeros are at least x's and y << s keeps every bit
    let lx = clz(b, x);
    let ly = clz(b, y);
    let s = b.op2(Op2::Sub, It::U32, ly, lx);
    let d0 = shl(b, y, Src::Reg(s));
    let (q, r, d) = (var(b), var(b), var(b));
    let zero = imm(b, 0);
    mov(b, q, zero);
    mov(b, r, x);
    mov(b, d, d0);
    let steps = b.reg(Class::B32);
    b.push(Inst::Op2 {
        op: Op2::Add,
        t: It::U32,
        d: steps,
        a: Src::Reg(s),
        b: Src::Imm(1),
    });
    let top = b.label();
    b.place(top);
    let q2 = shl(b, q, Src::Imm(1));
    let fits = cmp(b, Cmp::Ge, false, r, d);
    let diff = sub(b, r, d);
    let r2 = select(b, fits, diff, r);
    mov(b, r, r2);
    let bit = b.selp(It::U64, 1u64, 0u64, fits);
    let ql = b.op2(Op2::Or, It::U64, q2.lo, bit);
    mov(b, q, Wide { lo: ql, hi: q2.hi });
    let d2 = shr(b, false, d, Src::Imm(1));
    mov(b, d, d2);
    b.push(Inst::Op2 {
        op: Op2::Sub,
        t: It::U32,
        d: steps,
        a: Src::Reg(steps),
        b: Src::Imm(1),
    });
    let more = b.setp(Cmp::Ne, It::U32, steps, 0u64);
    b.branch(more, true, top);
    done(b, q, r);
}
