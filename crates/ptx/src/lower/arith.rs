//! Integer arithmetic, casts, comparisons and intrinsics with Rust's release semantics

use warpspec_lir::analysis::{Division, DivisionOp, Shift, TrapTest};
use warpspec_lir::ir::{BinOp, Expr, Int, Intrinsic, Ty};

use crate::isa::{Class, Cmp, Inst, It, Op1, Op2, PLogic, Reg, Src};
use crate::lower::layout::{is_wide, it, reg_bits};
use crate::lower::value::Val;
use crate::lower::{R, Tr};
use crate::wide::{self, Wide};

impl<'m> Tr<'_, 'm> {
    /// `r`, a result of type `i` computed in its 32-bit register, extended again from its
    /// width as the register's normal form has it
    pub(super) fn normalize(&mut self, i: Int, r: Reg) -> Reg {
        match (i.bits(), i.signed()) {
            (32 | 64, _) => r,
            (bits, true) => {
                let d = self.b.reg(Class::B32);
                self.b.push(Inst::Bfe {
                    t: It::S32,
                    d,
                    a: r,
                    pos: 0,
                    len: bits,
                });
                d
            }
            (bits, false) => self.b.op2(Op2::And, It::U32, r, (1u64 << bits) - 1),
        }
    }

    /// `v` of type `from` converted to `to` as `as` converts, either side maybe 128 bits:
    /// a narrower value extends by its own signedness, a wider one keeps its low bits
    pub(super) fn cast_val(&mut self, v: Val, from: &Ty, to: Int) -> R<Val> {
        let from_wide = matches!(from, Ty::Int(i) if is_wide(*i));
        Ok(match (from_wide, is_wide(to)) {
            (true, true) => v,
            (true, false) => Val::S(self.cast(v.w()?.lo, &Ty::Int(Int::U64), to)?),
            (false, true) => {
                let signed = matches!(from, Ty::Int(i) if i.signed());
                let via = if signed { Int::I64 } else { Int::U64 };
                let v64 = self.cast(v.s()?, from, via)?;
                Val::W(wide::extend(self.b, v64, signed))
            }
            (false, false) => Val::S(self.cast(v.s()?, from, to)?),
        })
    }

    /// `v` of type `from` converted to `to` as `as` converts, both at most 64 bits
    fn cast(&mut self, v: Reg, from: &Ty, to: Int) -> R<Reg> {
        let to_wide = to.bits() == 64;
        let from = match from {
            Ty::Bool => {
                return Ok(self.b.selp(It::of(to_wide, false), 1, 0, v));
            }
            Ty::Int(i) => *i,
            t => return Err(format!("a cast from {t:?}")),
        };
        Ok(match (from.bits() == 64, to_wide) {
            (true, true) => v,
            (false, true) => {
                // the 32-bit register already holds the value extended by its signedness
                let src = if from.signed() { It::S32 } else { It::U32 };
                let dst = if from.signed() { It::S64 } else { It::U64 };
                self.b.cvt(dst, src, v)
            }
            (true, false) => {
                let r = self.b.cvt(It::U32, It::U64, v);
                self.normalize(to, r)
            }
            (false, false) => self.normalize(to, v),
        })
    }

    pub(super) fn select_val(&mut self, c: Reg, x: &Val, y: &Val) -> R<Val> {
        Ok(match (x, y) {
            (Val::S(a), Val::S(b)) => Val::S(self.select(c, *a, *b)?),
            (Val::W(a), Val::W(b)) => Val::W(wide::select(self.b, c, *a, *b)),
            (Val::Agg(xs), Val::Agg(ys)) if xs.len() == ys.len() => Val::Agg(
                xs.iter()
                    .zip(ys)
                    .map(|(a, b)| self.select_val(c, a, b))
                    .collect::<R<_>>()?,
            ),
            (Val::Unit, Val::Unit) => Val::Unit,
            _ => return Err("a select between values of different shapes".into()),
        })
    }

    fn select(&mut self, c: Reg, a: Reg, b: Reg) -> R<Reg> {
        if a.class != b.class {
            return Err("a select between registers of different classes".into());
        }
        Ok(match a.class {
            Class::Pred => {
                let ya = self.b.plogic(PLogic::And, c, a);
                let nc = self.b.pnot(c);
                let nb = self.b.plogic(PLogic::And, nc, b);
                self.b.plogic(PLogic::Or, ya, nb)
            }
            Class::B32 => self.b.selp(It::U32, a, b, c),
            Class::B64 => self.b.selp(It::U64, a, b, c),
        })
    }

    /// `x op y` of 128-bit integers of type `i`
    pub(super) fn wide_binary(&mut self, op: BinOp, i: Int, x: Wide, y: Wide) -> R<Wide> {
        let b = &mut *self.b;
        if let Some(division) = Division::of_binary(op, i) {
            return Ok(wide::divide(
                b,
                &mut self.data.helpers,
                division,
                x,
                y,
                &mut self.trap,
            ));
        }
        Ok(match op {
            BinOp::Add => wide::add(b, x, y),
            BinOp::Sub => wide::sub(b, x, y),
            BinOp::Mul => wide::mul(b, x, y),
            BinOp::BitAnd => wide::bitwise(b, Op2::And, x, y),
            BinOp::BitOr => wide::bitwise(b, Op2::Or, x, y),
            BinOp::BitXor => wide::bitwise(b, Op2::Xor, x, y),
            _ => return Err(format!("{op:?} of 128-bit integers")),
        })
    }

    /// The amount of a shift of a value of type `i`, masked to the width as [`Shift`] has it: an
    /// immediate when it is a literal
    pub(super) fn shift_amount(&mut self, i: Int, n: &'m Expr) -> R<Src> {
        // the direction does not change which bits of the amount count
        let shift = Shift::left(i);
        if let Some(places) = shift.literal_places(n) {
            return Ok(Src::Imm(places.into()));
        }
        // only the amount's low bits count, as for a 128-bit amount's low half
        let v = match self.eval(n)? {
            Val::W(w) => w.lo,
            v => v.s()?,
        };
        let v = match v.class {
            Class::B64 => self.b.cvt(It::U32, It::U64, v),
            Class::B32 => v,
            Class::Pred => return Err("a shift by a bool".into()),
        };
        Ok(Src::Reg(self.b.op2(
            Op2::And,
            It::U32,
            v,
            u64::from(shift.mask()),
        )))
    }

    /// `x << n` or `x >> n` of type `i`, the amount from [`Self::shift_amount`]
    pub(super) fn shift_val(&mut self, right: bool, i: Int, x: Val, n: Src) -> R<Val> {
        if is_wide(i) {
            let x = x.w()?;
            return Ok(Val::W(if right {
                wide::shr(self.b, i.signed(), x, n)
            } else {
                wide::shl(self.b, x, n)
            }));
        }
        Ok(Val::S(self.shift(right, i, x.s()?, n)))
    }

    fn shift(&mut self, right: bool, i: Int, x: Reg, n: Src) -> Reg {
        if right {
            // the register's normal form extends by the type's signedness, as the shift does
            self.b.op2(Op2::Shr, it(i), x, n)
        } else {
            let r = self.b.op2(Op2::Shl, it(i), x, n);
            self.normalize(i, r)
        }
    }

    /// `x op y` of scalars of type `t`, 128-bit integers among them
    pub(super) fn compare_val(&mut self, op: BinOp, t: &Ty, x: &Val, y: &Val) -> R<Reg> {
        match (x, y) {
            (Val::W(x), Val::W(y)) => {
                let i = t.int().ok_or_else(|| format!("a comparison of {t:?}"))?;
                Ok(wide::cmp(self.b, cmp(op), i.signed(), *x, *y))
            }
            _ => self.compare(op, t, x.s()?, y.s()?),
        }
    }

    /// `x op y` of scalars of type `t` that fit a register
    fn compare(&mut self, op: BinOp, t: &Ty, x: Reg, y: Reg) -> R<Reg> {
        if *t == Ty::Bool {
            // false < true, as Rust orders bools
            let b = &mut *self.b;
            return Ok(match op {
                BinOp::Eq => {
                    let d = b.plogic(PLogic::Xor, x, y);
                    b.pnot(d)
                }
                BinOp::Ne => b.plogic(PLogic::Xor, x, y),
                BinOp::Lt => {
                    let nx = b.pnot(x);
                    b.plogic(PLogic::And, nx, y)
                }
                BinOp::Gt => {
                    let ny = b.pnot(y);
                    b.plogic(PLogic::And, x, ny)
                }
                BinOp::Le => {
                    let nx = b.pnot(x);
                    b.plogic(PLogic::Or, nx, y)
                }
                _ => {
                    let ny = b.pnot(y);
                    b.plogic(PLogic::Or, x, ny)
                }
            });
        }
        let i = t.int().ok_or_else(|| format!("a comparison of {t:?}"))?;
        Ok(self.b.setp(cmp(op), it(i), x, y))
    }

    /// `l op r` on aggregates of type `t`: equality leaf by leaf, order lexicographic, as
    /// Rust compares arrays and tuples
    pub(super) fn compare_agg(&mut self, op: BinOp, t: &Ty, l: &Val, r: &Val) -> R<Reg> {
        let (mut xs, mut ys, mut tys) = (Vec::new(), Vec::new(), Vec::new());
        l.scalars(&mut xs);
        r.scalars(&mut ys);
        leaf_types(t, &mut tys);
        if xs.len() != ys.len() || xs.len() != tys.len() {
            return Err("a comparison of values of different shapes".into());
        }
        let eq = |me: &mut Self| -> R<Reg> {
            let mut acc = me.bool_const(true);
            for ((x, y), t) in xs.iter().zip(&ys).zip(&tys) {
                let e = me.compare_val(BinOp::Eq, t, x, y)?;
                acc = me.b.plogic(PLogic::And, acc, e);
            }
            Ok(acc)
        };
        // a < b: the first unequal leaf decides
        let lt = |me: &mut Self, a: &[Val], b: &[Val]| -> R<Reg> {
            let mut acc = me.bool_const(false);
            for k in (0..a.len()).rev() {
                let less = me.compare_val(BinOp::Lt, &tys[k], &a[k], &b[k])?;
                let same = me.compare_val(BinOp::Eq, &tys[k], &a[k], &b[k])?;
                acc = me.select(same, acc, less)?;
            }
            Ok(acc)
        };
        Ok(match op {
            BinOp::Eq => eq(self)?,
            BinOp::Ne => {
                let v = eq(self)?;
                self.b.pnot(v)
            }
            BinOp::Lt => lt(self, &xs, &ys)?,
            BinOp::Gt => lt(self, &ys, &xs)?,
            BinOp::Le => {
                let v = lt(self, &ys, &xs)?;
                self.b.pnot(v)
            }
            BinOp::Ge => {
                let v = lt(self, &xs, &ys)?;
                self.b.pnot(v)
            }
            _ => return Err(format!("{op:?} on aggregates")),
        })
    }

    /// `x` by `y`, trapping on what [`Division::trap_tests`] gives, where it divides by 1
    pub(super) fn divide(&mut self, division: Division, x: Reg, mut y: Reg) -> Reg {
        let Division { op, int } = division;
        let t = it(int);
        for test in division.trap_tests() {
            let traps = self.trap_on(int, test, x, y);
            y = self.b.selp(t, 1u64, y, traps);
        }
        match (op, int.signed()) {
            (DivisionOp::Div, _) | (DivisionOp::DivEuclid, false) => self.b.op2(Op2::Div, t, x, y),
            (DivisionOp::Rem, _) | (DivisionOp::RemEuclid, false) => self.b.op2(Op2::Rem, t, x, y),
            (DivisionOp::DivEuclid, true) => {
                let r = self.b.op2(Op2::Rem, t, x, y);
                let neg = self.b.setp(Cmp::Lt, t, r, 0);
                // r < 0: q - 1 for a positive divisor, q + 1 for a negative one
                let q = self.b.op2(Op2::Div, t, x, y);
                let ypos = self.b.setp(Cmp::Gt, t, y, 0);
                let down = self.b.op2(Op2::Sub, t, q, 1);
                let up = self.b.op2(Op2::Add, t, q, 1);
                let adj = self.b.selp(t, down, up, ypos);
                self.b.selp(t, adj, q, neg)
            }
            (DivisionOp::RemEuclid, true) => {
                let r = self.b.op2(Op2::Rem, t, x, y);
                let neg = self.b.setp(Cmp::Lt, t, r, 0);
                // r < 0: r + |y|, in range for the type, so no normalizing
                let ny = self.b.op1(Op1::Neg, t, y);
                let yneg = self.b.setp(Cmp::Lt, t, y, 0);
                let abs = self.b.selp(t, ny, y, yneg);
                let fixed = self.b.op2(Op2::Add, t, r, abs);
                self.b.selp(t, fixed, r, neg)
            }
        }
    }

    /// Traps where `test` holds of `x` by `y`, of type `int`, which the predicate it gives says
    fn trap_on(&mut self, int: Int, test: TrapTest, x: Reg, y: Reg) -> Reg {
        let mut equals = |r, v| self.b.setp(Cmp::Eq, it(int), r, reg_bits(int, v));
        let dividend = test.dividend.map(|dividend| equals(x, dividend));
        let divisor = equals(y, test.divisor);
        let p = match dividend {
            Some(dividend) => self.b.plogic(PLogic::And, dividend, divisor),
            None => divisor,
        };
        self.trap.when(self.b, p);
        p
    }

    pub(super) fn intrinsic(&mut self, k: Intrinsic, args: &'m [Expr]) -> R<Val> {
        let arity = match k {
            Intrinsic::Abs
            | Intrinsic::CountOnes
            | Intrinsic::TrailingZeros
            | Intrinsic::LeadingZeros
            | Intrinsic::ReverseBits => 1,
            _ => 2,
        };
        if args.len() != arity {
            return Err(format!("{k:?} with {} arguments", args.len()));
        }
        let i = args[0]
            .ty
            .int()
            .ok_or("an integer method of a non-integer")?;
        let x = self.eval(&args[0])?;
        if let Intrinsic::WrappingShl | Intrinsic::WrappingShr = k {
            let n = self.shift_amount(i, &args[1])?;
            return self.shift_val(k == Intrinsic::WrappingShr, i, x, n);
        }
        let y = if arity == 2 {
            Some(self.eval(&args[1])?)
        } else {
            None
        };
        if is_wide(i) {
            let y = y.map(|y| y.w()).transpose()?;
            return self.wide_intrinsic(k, i, x.w()?, y);
        }
        let t = it(i);
        let x = x.s()?;
        let y = y.map(|y| y.s()).transpose()?;
        let y2 = || y.ok_or_else(|| "a missing argument".to_string());
        if let Some(division) = Division::of_intrinsic(k, i) {
            return Ok(Val::S(self.divide(division, x, y2()?)));
        }
        Ok(Val::S(match k {
            Intrinsic::WrappingShl
            | Intrinsic::WrappingShr
            | Intrinsic::DivEuclid
            | Intrinsic::RemEuclid => unreachable!("handled above"),
            Intrinsic::Min => self.b.op2(Op2::Min, t, x, y2()?),
            Intrinsic::Max => self.b.op2(Op2::Max, t, x, y2()?),
            Intrinsic::Abs if !i.signed() => x,
            Intrinsic::Abs => {
                let neg = self.b.setp(Cmp::Lt, t, x, 0);
                let nx = self.b.op1(Op1::Neg, t, x);
                let r = self.b.selp(t, nx, x, neg);
                // the absolute value of MIN wraps back to MIN
                self.normalize(i, r)
            }
            Intrinsic::ReverseBits => {
                let bits = i.bits();
                let r = self.b.op1(Op1::Brev, It::of(bits == 64, false), x);
                if bits < 32 {
                    // a narrow value's own bits end up at the top of its 32-bit register
                    let low = self.b.op2(Op2::Shr, It::U32, r, u64::from(32 - bits));
                    self.normalize(i, low)
                } else {
                    r
                }
            }
            Intrinsic::CountOnes | Intrinsic::TrailingZeros | Intrinsic::LeadingZeros => {
                let bits = i.bits();
                // a narrow value's own bits, zero-extended to 32
                let w = if bits < 32 && i.signed() {
                    self.b.op2(Op2::And, It::U32, x, (1u64 << bits) - 1)
                } else {
                    x
                };
                let ut = It::of(bits == 64, false);
                match k {
                    Intrinsic::CountOnes => self.b.op1(Op1::Popc, ut, w),
                    Intrinsic::LeadingZeros => {
                        let c = self.b.op1(Op1::Clz, ut, w);
                        if bits < 32 {
                            self.b.op2(Op2::Sub, It::U32, c, u64::from(32 - bits))
                        } else {
                            c
                        }
                    }
                    _ => {
                        // a bit just above a narrow width stops the count there
                        let w = if bits < 32 {
                            self.b.op2(Op2::Or, It::U32, w, 1u64 << bits)
                        } else {
                            w
                        };
                        let r = self.b.op1(Op1::Brev, ut, w);
                        self.b.op1(Op1::Clz, ut, r)
                    }
                }
            }
        }))
    }

    /// An intrinsic of a 128-bit integer `x` of type `i`, with `y` when it takes two
    fn wide_intrinsic(&mut self, k: Intrinsic, i: Int, x: Wide, y: Option<Wide>) -> R<Val> {
        let y2 = || y.ok_or_else(|| "a missing argument".to_string());
        let b = &mut *self.b;
        if let Some(division) = Division::of_intrinsic(k, i) {
            let helpers = &mut self.data.helpers;
            return Ok(Val::W(wide::divide(
                b,
                helpers,
                division,
                x,
                y2()?,
                &mut self.trap,
            )));
        }
        Ok(match k {
            Intrinsic::WrappingShl
            | Intrinsic::WrappingShr
            | Intrinsic::DivEuclid
            | Intrinsic::RemEuclid => unreachable!("handled above"),
            Intrinsic::Min | Intrinsic::Max => {
                let y = y2()?;
                // y when it orders strictly before (min) or after (max), else x, as Rust picks
                let c = if k == Intrinsic::Min {
                    Cmp::Lt
                } else {
                    Cmp::Gt
                };
                let pick_y = wide::cmp(b, c, i.signed(), y, x);
                Val::W(wide::select(b, pick_y, y, x))
            }
            Intrinsic::Abs if !i.signed() => Val::W(x),
            Intrinsic::Abs => Val::W(wide::abs(b, x)),
            Intrinsic::CountOnes => Val::S(wide::popc(b, x)),
            Intrinsic::LeadingZeros => Val::S(wide::clz(b, x)),
            Intrinsic::TrailingZeros => Val::S(wide::ctz(b, x)),
            Intrinsic::ReverseBits => Val::W(wide::brev(b, x)),
        })
    }
}

/// Each scalar leaf's type, in memory order
fn leaf_types(t: &Ty, out: &mut Vec<Ty>) {
    match t {
        Ty::Bool | Ty::Int(_) => out.push(t.clone()),
        Ty::Unit => {}
        Ty::Array(e, n) => {
            for _ in 0..*n {
                leaf_types(e, out);
            }
        }
        Ty::Tuple(ts) => ts.iter().for_each(|t| leaf_types(t, out)),
    }
}

pub(super) fn cmp(op: BinOp) -> Cmp {
    match op {
        BinOp::Eq => Cmp::Eq,
        BinOp::Ne => Cmp::Ne,
        BinOp::Lt => Cmp::Lt,
        BinOp::Le => Cmp::Le,
        BinOp::Gt => Cmp::Gt,
        _ => Cmp::Ge,
    }
}
