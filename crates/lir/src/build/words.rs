//! Wide carriers: the value a packed sequence lives in, and its bitwise operations
//!
//! A carrier of `n` 64-bit words is a `u64` for one word, a `u128` for two, and a `[u64; n]`,
//! low word first, past that, as the generator holds a packed sequence. Every operation has
//! the semantics of the generator's own helpers (`w{n}_and`, `w{n}_shl`, `w{f}_to{t}`, ...):
//! a shift of a wide carrier by its width or more leaves nothing, while a `u64` or `u128`
//! shifted by a dynamic amount wraps it as `wrapping_shl` does
//!
//! Operations that read an operand more than once bind it to a local first
//! ([`BlockBuilder::once`]), so an operand that calls is evaluated exactly once, operands in
//! left-to-right order. A binding lives in a value block at the operation's own position,
//! so the operand runs only where the operation's value is evaluated: a carrier operation
//! behind a short-circuit or in a select branch runs its operands only when that is taken.
//! Every word count, width, offset and literal shift is checked against the carrier and
//! refused with [`BuildError`] instead of being masked or truncated

use super::{BlockBuilder, BuildError, BuildResult, StagedVal, all_pure, lit_int};
use crate::ir::{Int, Intrinsic, Ty};

/// The low `width` bits set, all of them from 64 up
pub fn mask(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

const _: () = assert!(warpspec_abi::MAX_WORDS <= u32::MAX as usize / 64);

/// The most words a carrier or state may have, the widest state the ABI supports
pub const MAX_WORDS: u32 = warpspec_abi::MAX_WORDS as u32;

/// A carrier of `n` 64-bit words, `1 <= n <= MAX_WORDS`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Carrier {
    n: u32,
}

fn u64_ty() -> Ty {
    Ty::Int(Int::U64)
}

impl Carrier {
    /// The carrier of `n` words
    pub fn new(n: u32) -> BuildResult<Self> {
        if n == 0 || n > MAX_WORDS {
            return Err(BuildError::InvalidLayout(format!(
                "a carrier needs 1 to {MAX_WORDS} words, not {n}"
            )));
        }
        Ok(Self { n })
    }

    /// The carrier a value of `bits` bits lives in: one word at least
    pub fn for_bits(bits: u32) -> BuildResult<Self> {
        Self::new(bits.div_ceil(64).max(1))
    }

    /// Its number of 64-bit words
    pub fn words(self) -> u32 {
        self.n
    }

    /// Its width in bits, the most a sequence in it may grow to
    pub fn room(self) -> u32 {
        64 * self.n
    }

    /// Its IR type: `u64`, `u128` or `[u64; n]`
    pub fn ty(self) -> Ty {
        match self.n {
            1 => u64_ty(),
            2 => Ty::Int(Int::U128),
            n => Ty::Array(Box::new(u64_ty()), u64::from(n)),
        }
    }

    fn big(self) -> bool {
        self.n > 2
    }

    fn check(self, context: &'static str, v: &StagedVal) -> BuildResult<()> {
        let want = self.ty();
        if v.ty() != &want {
            return Err(BuildError::TypeMismatch {
                context,
                expected: format!("{want:?}"),
                found: v.ty().clone(),
            });
        }
        Ok(())
    }

    fn check_int(context: &'static str, v: &StagedVal, want: Int) -> BuildResult<()> {
        if v.ty() != &Ty::Int(want) {
            return Err(BuildError::TypeMismatch {
                context,
                expected: format!("Int({want:?})"),
                found: v.ty().clone(),
            });
        }
        Ok(())
    }

    fn check_width(self, context: &str, width: u32) -> BuildResult<()> {
        if width == 0 || width > 64 {
            return Err(BuildError::InvalidLayout(format!(
                "{context}: a width of {width} bits is outside 1..=64"
            )));
        }
        Ok(())
    }

    /// The literal array of words `f(0), f(1), ..`
    fn words_lit(self, f: impl Fn(u32) -> u64) -> BuildResult<StagedVal> {
        StagedVal::array(
            u64_ty(),
            (0..self.n).map(|i| StagedVal::u64(f(i))).collect(),
        )
    }

    /// Word `i` of the pure carrier value `x`
    fn word(x: &StagedVal, i: u32) -> BuildResult<StagedVal> {
        x.clone().index(StagedVal::u64(u64::from(i)))
    }

    /// Zero in this carrier
    pub fn zero(self) -> StagedVal {
        match self.n {
            1 => StagedVal::u64(0),
            2 => StagedVal::u128(0),
            n => StagedVal::fill(StagedVal::u64(0), u64::from(n)),
        }
    }

    /// The literal `v` in this carrier
    pub fn lit(self, v: u64) -> BuildResult<StagedVal> {
        match self.n {
            1 => Ok(StagedVal::u64(v)),
            2 => Ok(StagedVal::u128(u128::from(v))),
            _ => self.words_lit(|i| if i == 0 { v } else { 0 }),
        }
    }

    /// The low `width` bits set, `width <= room`
    pub fn mask(self, width: u32) -> BuildResult<StagedVal> {
        self.check_room("mask", width)?;
        match self.n {
            1 => Ok(StagedVal::u64(mask(width))),
            2 => Ok(StagedVal::u128(mask128(width))),
            _ => self.words_lit(|i| mask(width.saturating_sub(64 * i).min(64))),
        }
    }

    /// Every bit but the low `width` set, `width <= room`
    pub fn not_mask(self, width: u32) -> BuildResult<StagedVal> {
        self.check_room("not_mask", width)?;
        match self.n {
            1 => Ok(StagedVal::u64(!mask(width))),
            2 => Ok(StagedVal::u128(!mask128(width))),
            _ => self.words_lit(|i| !mask(width.saturating_sub(64 * i).min(64))),
        }
    }

    fn check_room(self, context: &str, width: u32) -> BuildResult<()> {
        if width > self.room() {
            return Err(BuildError::InvalidLayout(format!(
                "{context}: {width} bits exceed a {}-bit carrier",
                self.room()
            )));
        }
        Ok(())
    }

    /// The `u64` `e` in this carrier
    pub fn up(self, e: impl Into<StagedVal>) -> BuildResult<StagedVal> {
        let e = e.into();
        Self::check_int("carrier up", &e, Int::U64)?;
        match self.n {
            1 => Ok(e),
            2 => e.cast(Int::U128),
            n => {
                let mut ws = vec![e];
                ws.extend((1..n).map(|_| StagedVal::u64(0)));
                StagedVal::array(u64_ty(), ws)
            }
        }
    }

    /// The low 64 bits of `e`, of this carrier, as a `u64`
    pub fn down(self, e: impl Into<StagedVal>) -> BuildResult<StagedVal> {
        let e = e.into();
        self.check("carrier down", &e)?;
        match self.n {
            1 => Ok(e),
            2 => e.cast(Int::U64),
            _ => e.index(StagedVal::u64(0)),
        }
    }

    /// The low `bits` bits of `e`, `1 <= bits <= 64`, as a `u64`
    pub fn low(self, e: impl Into<StagedVal>, bits: u32) -> BuildResult<StagedVal> {
        let e = e.into();
        self.check("carrier low", &e)?;
        self.check_width("carrier low", bits)?;
        match self.n {
            1 if bits == 64 => Ok(e),
            1 => e.bit_and(StagedVal::u64(mask(bits))),
            2 => e.bit_and(StagedVal::u128(mask128(bits)))?.cast(Int::U64),
            _ => e
                .index(StagedVal::u64(0))?
                .bit_and(StagedVal::u64(mask(bits))),
        }
    }

    /// The `width` bits of `e` from bit `at`, as a `u64`: `1 <= width <= 64` and the field
    /// inside the carrier; a field of a wide carrier may straddle two words
    pub fn field(
        self,
        b: &mut BlockBuilder<'_, '_>,
        e: impl Into<StagedVal>,
        at: u32,
        width: u32,
    ) -> BuildResult<StagedVal> {
        let e = e.into();
        self.check("carrier field", &e)?;
        self.check_width("carrier field", width)?;
        let end = at.checked_add(width).ok_or_else(|| {
            BuildError::InvalidLayout(format!("field at bit {at} of {width} bits overflows"))
        })?;
        self.check_room("carrier field", end)?;
        let m = mask(width);
        if !self.big() {
            let shifted = if at == 0 {
                e
            } else {
                e.shift_right(StagedVal::u32(at))?
            };
            let masked = match self.n {
                1 if width == 64 => shifted,
                1 => shifted.bit_and(StagedVal::u64(m))?,
                _ => shifted.bit_and(StagedVal::u128(u128::from(m)))?,
            };
            return self.down(masked);
        }
        let (i, off) = (at / 64, at % 64);
        if off + width <= 64 {
            let w = e.index(StagedVal::u64(u64::from(i)))?;
            let w = if off == 0 {
                w
            } else {
                w.shift_right(StagedVal::u32(off))?
            };
            return if width == 64 {
                Ok(w)
            } else {
                w.bit_and(StagedVal::u64(m))
            };
        }
        // the field runs past word i into word i + 1, which the room check keeps inside
        let pure = all_pure(&[&e]);
        b.in_place(u64_ty(), pure, |b| {
            let x = b.once("ws_wf", e)?;
            let lo = Self::word(&x, i)?.shift_right(StagedVal::u32(off))?;
            let hi = Self::word(&x, i + 1)?.shift_left(StagedVal::u32(64 - off))?;
            lo.bit_or(hi)?.bit_and(StagedVal::u64(m))
        })
    }

    /// The `width` bits of `e` from bit `at`, a `u32` value, as a `u64`, `1 <= width <= 64`;
    /// bits past the carrier read as zero in a wide carrier, and `at` wraps in a `u64` or
    /// `u128` as `wrapping_shr` does
    pub fn field_dyn(
        self,
        b: &mut BlockBuilder<'_, '_>,
        e: impl Into<StagedVal>,
        at: impl Into<StagedVal>,
        width: u32,
    ) -> BuildResult<StagedVal> {
        let (e, at) = (e.into(), at.into());
        self.check("carrier field_dyn", &e)?;
        Self::check_int("carrier field_dyn offset", &at, Int::U32)?;
        self.check_width("carrier field_dyn", width)?;
        let m = mask(width);
        if !self.big() {
            let shifted = StagedVal::intrinsic(Intrinsic::WrappingShr, vec![e, at])?;
            let masked = match self.n {
                1 => shifted.bit_and(StagedVal::u64(m))?,
                _ => shifted.bit_and(StagedVal::u128(u128::from(m)))?,
            };
            return self.down(masked);
        }
        self.shr_dyn(b, e, at)?
            .index(StagedVal::u64(0))?
            .bit_and(StagedVal::u64(m))
    }

    /// `x & y`
    pub fn and(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: impl Into<StagedVal>,
        y: impl Into<StagedVal>,
    ) -> BuildResult<StagedVal> {
        self.zip(b, x.into(), y.into(), StagedVal::bit_and)
    }

    /// `x | y`
    pub fn or(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: impl Into<StagedVal>,
        y: impl Into<StagedVal>,
    ) -> BuildResult<StagedVal> {
        self.zip(b, x.into(), y.into(), StagedVal::bit_or)
    }

    /// `x ^ y`
    pub fn xor(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: impl Into<StagedVal>,
        y: impl Into<StagedVal>,
    ) -> BuildResult<StagedVal> {
        self.zip(b, x.into(), y.into(), StagedVal::bit_xor)
    }

    fn zip(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: StagedVal,
        y: StagedVal,
        op: fn(StagedVal, StagedVal) -> BuildResult<StagedVal>,
    ) -> BuildResult<StagedVal> {
        self.check("carrier lhs", &x)?;
        self.check("carrier rhs", &y)?;
        if !self.big() {
            return op(x, y);
        }
        let pure = all_pure(&[&x, &y]);
        b.in_place(self.ty(), pure, |b| {
            let x = b.once_before("ws_wx", x, &[&y])?;
            let y = b.once("ws_wy", y)?;
            let ws = (0..self.n)
                .map(|i| op(Self::word(&x, i)?, Self::word(&y, i)?))
                .collect::<BuildResult<Vec<_>>>()?;
            StagedVal::array(u64_ty(), ws)
        })
    }

    /// Every bit of `x` flipped
    pub fn not(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: impl Into<StagedVal>,
    ) -> BuildResult<StagedVal> {
        let x = x.into();
        self.check("carrier not", &x)?;
        if !self.big() {
            return x.bit_not();
        }
        let pure = all_pure(&[&x]);
        b.in_place(self.ty(), pure, |b| {
            let x = b.once("ws_wn", x)?;
            let ws = (0..self.n)
                .map(|i| Self::word(&x, i)?.bit_not())
                .collect::<BuildResult<Vec<_>>>()?;
            StagedVal::array(u64_ty(), ws)
        })
    }

    /// Every part OR-ed together left to right, zero for none
    pub fn or_all(
        self,
        b: &mut BlockBuilder<'_, '_>,
        parts: Vec<StagedVal>,
    ) -> BuildResult<StagedVal> {
        let mut it = parts.into_iter();
        let Some(first) = it.next() else {
            return Ok(self.zero());
        };
        self.check("carrier or_all", &first)?;
        it.try_fold(first, |acc, p| self.or(b, acc, p))
    }

    /// `x` shifted left by the constant `k`, which must stay inside the carrier (`k < room`)
    pub fn shl(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: impl Into<StagedVal>,
        k: u32,
    ) -> BuildResult<StagedVal> {
        self.const_shift(b, x.into(), k, true)
    }

    /// `x` shifted right by the constant `k`, which must stay inside the carrier (`k < room`)
    pub fn shr(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: impl Into<StagedVal>,
        k: u32,
    ) -> BuildResult<StagedVal> {
        self.const_shift(b, x.into(), k, false)
    }

    fn const_shift(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: StagedVal,
        k: u32,
        left: bool,
    ) -> BuildResult<StagedVal> {
        self.check("carrier shift", &x)?;
        if k >= self.room() {
            return Err(BuildError::ShiftOutOfRange {
                amount: i128::from(k),
                bits: self.room(),
            });
        }
        if k == 0 {
            return Ok(x);
        }
        if !self.big() {
            let amount = StagedVal::u32(k);
            return if left {
                x.shift_left(amount)
            } else {
                x.shift_right(amount)
            };
        }
        // whole words move by k / 64, then bits by k % 64, as the dynamic shift does
        let pure = all_pure(&[&x]);
        b.in_place(self.ty(), pure, |b| self.word_shift(b, x, k, left))
    }

    fn word_shift(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: StagedVal,
        k: u32,
        left: bool,
    ) -> BuildResult<StagedVal> {
        let x = b.once("ws_wk", x)?;
        let (q, r) = (k / 64, k % 64);
        let mut ws = Vec::with_capacity(self.n as usize);
        for i in 0..self.n {
            let w = if left {
                match i.checked_sub(q) {
                    None => StagedVal::u64(0),
                    Some(src) if r == 0 => Self::word(&x, src)?,
                    Some(src) => {
                        let main = Self::word(&x, src)?.shift_left(StagedVal::u32(r))?;
                        match src.checked_sub(1) {
                            Some(prev) => main.bit_or(
                                Self::word(&x, prev)?.shift_right(StagedVal::u32(64 - r))?,
                            )?,
                            None => main,
                        }
                    }
                }
            } else {
                let src = i + q;
                if src >= self.n {
                    StagedVal::u64(0)
                } else if r == 0 {
                    Self::word(&x, src)?
                } else {
                    let main = Self::word(&x, src)?.shift_right(StagedVal::u32(r))?;
                    if src + 1 < self.n {
                        main.bit_or(Self::word(&x, src + 1)?.shift_left(StagedVal::u32(64 - r))?)?
                    } else {
                        main
                    }
                }
            };
            ws.push(w);
        }
        StagedVal::array(u64_ty(), ws)
    }

    /// `x` shifted left by `s`, a `u32` value: past a `u64` or `u128` the amount wraps as
    /// `wrapping_shl` does, and past a wide carrier the shift leaves nothing
    pub fn shl_dyn(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: impl Into<StagedVal>,
        s: impl Into<StagedVal>,
    ) -> BuildResult<StagedVal> {
        self.dyn_shift(b, x.into(), s.into(), true)
    }

    /// `x` shifted right by `s`, a `u32` value, as [`Self::shl_dyn`] shifts left
    pub fn shr_dyn(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: impl Into<StagedVal>,
        s: impl Into<StagedVal>,
    ) -> BuildResult<StagedVal> {
        self.dyn_shift(b, x.into(), s.into(), false)
    }

    fn dyn_shift(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: StagedVal,
        s: StagedVal,
        left: bool,
    ) -> BuildResult<StagedVal> {
        self.check("carrier shift", &x)?;
        Self::check_int("carrier shift amount", &s, Int::U32)?;
        if !self.big() {
            let k = if left {
                Intrinsic::WrappingShl
            } else {
                Intrinsic::WrappingShr
            };
            return StagedVal::intrinsic(k, vec![x, s]);
        }
        let pure = all_pure(&[&x, &s]);
        b.in_place(self.ty(), pure, |b| self.cascade(b, x, s, left))
    }

    /// The wide dynamic shift: zero past the carrier, else whole words by each set bit of
    /// `s / 64` and then bits by `s % 64`
    fn cascade(
        self,
        b: &mut BlockBuilder<'_, '_>,
        x: StagedVal,
        s: StagedVal,
        left: bool,
    ) -> BuildResult<StagedVal> {
        let n = self.n;
        let x = b.once_before("ws_wa", x, &[&s])?;
        let s = b.once("ws_ws", s)?;
        let past = s.clone().ge(StagedVal::u32(self.room()))?;
        let zero = self.zero();
        b.if_val(
            self.ty(),
            past,
            |_| Ok(zero),
            |eb| {
                let q = eb.let_val("ws_q", s.clone().div_trunc(StagedVal::u32(64))?)?;
                let r = eb.let_val("ws_r", s.clone().rem_trunc(StagedVal::u32(64))?)?;
                // whole words move by each set bit of q, then bits move by r
                let mut a = x.clone();
                let mut d: u32 = 1;
                while d < n {
                    let mut moved = Vec::with_capacity(n as usize);
                    for i in 0..n {
                        let src = if left {
                            i.checked_sub(d)
                        } else {
                            i.checked_add(d)
                        };
                        moved.push(match src {
                            Some(j) if j < n => Self::word(&a, j)?,
                            _ => StagedVal::u64(0),
                        });
                    }
                    let moved = StagedVal::array(u64_ty(), moved)?;
                    let take = q.get().bit_and(StagedVal::u32(d))?.ne(StagedVal::u32(0))?;
                    a = eb
                        .let_val("ws_a", StagedVal::select(take, moved, a)?)?
                        .get();
                    d = d.saturating_mul(2);
                }
                // `(w >> 1) >> (63 - r)` is `w >> (64 - r)` without a shift by 64 where r is 0
                let back = StagedVal::u32(63).wrapping_sub(r.get())?;
                let mut ws = Vec::with_capacity(n as usize);
                for i in 0..n {
                    let w = if left {
                        let main = Self::word(&a, i)?.shift_left(r.get())?;
                        match i.checked_sub(1) {
                            Some(p) => main.bit_or(
                                Self::word(&a, p)?
                                    .shift_right(StagedVal::u32(1))?
                                    .shift_right(back.clone())?,
                            )?,
                            None => main,
                        }
                    } else {
                        let main = Self::word(&a, i)?.shift_right(r.get())?;
                        if i + 1 < n {
                            main.bit_or(
                                Self::word(&a, i + 1)?
                                    .shift_left(StagedVal::u32(1))?
                                    .shift_left(back.clone())?,
                            )?
                        } else {
                            main
                        }
                    };
                    ws.push(w);
                }
                StagedVal::array(u64_ty(), ws)
            },
        )
    }

    /// The low `bits` bits set, for `bits` a `u32` value that may reach or pass the width
    pub fn mask_dyn(
        self,
        b: &mut BlockBuilder<'_, '_>,
        bits: impl Into<StagedVal>,
    ) -> BuildResult<StagedVal> {
        let bits = bits.into();
        Self::check_int("carrier mask_dyn", &bits, Int::U32)?;
        if lit_int(&bits.expr).is_some_and(|n| n >= i128::from(self.room())) {
            return self.mask(self.room());
        }
        if self.big() {
            let ones = StagedVal::fill(StagedVal::u64(u64::MAX), u64::from(self.n));
            let shifted = self.shl_dyn(b, ones, bits)?;
            return self.not(b, shifted);
        }
        let pure = all_pure(&[&bits]);
        b.in_place(self.ty(), pure, |b| {
            let bits = b.once("ws_mb", bits)?;
            let (one, max) = match self.n {
                1 => (StagedVal::u64(1), StagedVal::u64(u64::MAX)),
                _ => (StagedVal::u128(1), StagedVal::u128(u128::MAX)),
            };
            let low = one.clone().shift_left(bits.clone())?.wrapping_sub(one)?;
            StagedVal::select(bits.ge(StagedVal::u32(self.room()))?, max, low)
        })
    }

    /// `x`, held in carrier `from`, in carrier `to`: widening fills with zero words and
    /// narrowing keeps the low words
    pub fn conv(
        from: Carrier,
        to: Carrier,
        b: &mut BlockBuilder<'_, '_>,
        x: impl Into<StagedVal>,
    ) -> BuildResult<StagedVal> {
        let x = x.into();
        from.check("carrier conv", &x)?;
        match (from.n, to.n) {
            (f, t) if f == t => Ok(x),
            (1, _) => to.up(x),
            (_, 1) => from.down(x),
            (f, t) => {
                let pure = all_pure(&[&x]);
                b.in_place(to.ty(), pure, |b| Self::regroup(f, t, b, x))
            }
        }
    }

    /// `x`, a carrier of `f` words, as one of `t` words, both past one word
    fn regroup(
        f: u32,
        t: u32,
        b: &mut BlockBuilder<'_, '_>,
        x: StagedVal,
    ) -> BuildResult<StagedVal> {
        let x = b.once("ws_wc", x)?;
        let ws = (0..t)
            .map(|i| match f {
                2 if i == 0 => x.clone().cast(Int::U64),
                2 if i == 1 => x.clone().shift_right(StagedVal::u32(64))?.cast(Int::U64),
                _ if i < f => Self::word(&x, i),
                _ => Ok(StagedVal::u64(0)),
            })
            .collect::<BuildResult<Vec<_>>>()?;
        if t == 2 {
            let mut it = ws.into_iter();
            let (Some(lo), Some(hi)) = (it.next(), it.next()) else {
                return Err(BuildError::InvalidLayout(
                    "a two-word carrier needs two words".into(),
                ));
            };
            return lo
                .cast(Int::U128)?
                .bit_or(hi.cast(Int::U128)?.shift_left(StagedVal::u32(64))?);
        }
        StagedVal::array(u64_ty(), ws)
    }
}

fn mask128(width: u32) -> u128 {
    if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    }
}
