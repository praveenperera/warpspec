//! Register forms shared by state, operations and trace visitors
//!
//! Sets with small finite member domains use masks in TLC order. Other sets hold
//! their count and ordered members, with room sized from producers and operands.

#![deny(clippy::wildcard_enum_match_arm)]

pub(super) mod join;

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use warpspec_lir::budget::NodeBudget;
use warpspec_lir::build::{
    BlockBuilder, BuildError, BuildResult, StagedLocal, StagedVal, TypedVal,
};
use warpspec_lir::ir::{ConstVal, Int, Ty};
use warpspec_sema::hir::VarId;
use warpspec_value::canon::{CanonValue, CheckError, Node, OpError, Tree, ops};

use super::compare::Compared;
use super::mask::{Universe, UniverseId, words};
use super::stop::LR;
use super::walk::u64v;
use crate::pipeline::analysis::MAX_SET_BITS;
use crate::pipeline::core_ir::{
    Action, Block, Collect, CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal, Def, Domain,
    Effect, End, FoldPlan, FoldSource, Generated, IterPlan, Judge, SetSource, Sort, Stmt, TempId,
};
use crate::pipeline::specialize::{Registers, sorts};
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::{DeclineReason, INT_SET, LayoutPlan, VarRepr};

/// The most keys a represented function may have, or atoms a one-word set: one mask word
pub const MAX_UNIVERSE: usize = 64;

/// The most 64-bit data words a bit-packed temporary sequence holds
const MAX_PACK_WORDS: u32 = 4;

/// Index into [`Universes::packed_seqs`] naming one bit-packed sequence layout
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PackId(pub(super) u32);

/// Capacity and storage form of a sequence register
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SeqSpec {
    pub cap: u32,
    pub pack: Option<PackId>,
}

impl SeqSpec {
    /// An unpacked array-backed sequence register of at most `cap` elements
    pub const fn unpacked(cap: u32) -> Self {
        Self { cap, pack: None }
    }

    /// A bit-packed sequence register of at most `cap` elements
    pub const fn packed(cap: u32, id: PackId) -> Self {
        Self {
            cap,
            pack: Some(id),
        }
    }
}

/// Bit coding of one element inside a packed sequence word
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PackedElem {
    Bool,
    /// `value - min` in `bits` bits (`0..=32`); `bits == 0` when `min == max`
    Int {
        min: i64,
        max: i64,
        bits: u32,
    },
    /// Universe index of kind `kind` in `bits` bits (`0..=32`)
    Atom {
        kind: Kind,
        bits: u32,
        count: u32,
    },
    /// Subset of `kind` atoms packed densely in `bits` bits by strictly increasing rank (`< 64`)
    Enum {
        kind: Kind,
        bits: u32,
        ranks: Vec<u32>,
        rank_mask: u64,
    },
    /// Product of fields packed contiguously at `(bit_offset, elem)`
    Tuple(Vec<(u32, PackedElem)>),
    /// Record fields in `Rep::Record` name order, packed at `(bit_offset, elem)`
    Record(Vec<(u32, PackedElem)>),
}

impl PackedElem {
    /// Total bit width of one encoded element
    pub fn bits(&self) -> u32 {
        match self {
            Self::Bool => 1,
            Self::Int { bits, .. } | Self::Atom { bits, .. } | Self::Enum { bits, .. } => *bits,
            Self::Tuple(parts) | Self::Record(parts) => parts
                .last()
                .map_or(0, |(off, elem)| off.saturating_add(elem.bits())),
        }
    }

    /// Whether every register value of the element's `Rep` fits without a range guard
    pub fn always_fits(&self) -> bool {
        match self {
            Self::Bool | Self::Atom { .. } => true,
            Self::Int { .. } | Self::Enum { .. } => false,
            Self::Tuple(parts) | Self::Record(parts) => {
                parts.iter().all(|(_, elem)| elem.always_fits())
            }
        }
    }

    /// Whether the register value `v` fits inside this element's bit coding
    pub fn fits(&self, v: &StagedVal) -> BuildResult<StagedVal> {
        match self {
            Self::Bool | Self::Atom { .. } => Ok(StagedVal::bool(true)),
            Self::Int { min, max, .. } => {
                if min == max {
                    v.clone().eq(StagedVal::i64(*min))
                } else {
                    let lo = v.clone().ge(StagedVal::i64(*min))?;
                    lo.and(v.clone().le(StagedVal::i64(*max))?)
                }
            }
            Self::Enum { rank_mask, .. } => {
                let raw = v.clone().cast(Int::U64)?;
                let inside = raw.clone().lt(u64v(64))?;
                let at = StagedVal::select(inside.clone(), raw, u64v(0))?;
                inside.and(
                    u64v(*rank_mask)
                        .shift_right(at)?
                        .bit_and(u64v(1))?
                        .ne(u64v(0))?,
                )
            }
            Self::Tuple(parts) | Self::Record(parts) => {
                let mut all = StagedVal::bool(true);
                for (i, (_, elem)) in parts.iter().enumerate() {
                    if !elem.always_fits() {
                        all = all.and(elem.fits(&v.clone().field(index(i)?)?)?)?;
                    }
                }
                Ok(all)
            }
        }
    }

    /// Encodes a register value `v` that fits into its low `self.bits()` bits of a `u64`
    pub fn encode(&self, v: &StagedVal) -> BuildResult<StagedVal> {
        match self {
            Self::Bool => StagedVal::select(v.clone(), u64v(1), u64v(0)),
            Self::Int { min, bits, .. } => {
                if *bits == 0 {
                    return Ok(u64v(0));
                }
                let raw = if *min == 0 {
                    v.clone().cast(Int::U64)?
                } else {
                    v.clone()
                        .wrapping_sub(StagedVal::i64(*min))?
                        .cast(Int::U64)?
                };
                raw.bit_and(u64v(bit_mask(*bits)))
            }
            Self::Atom { bits, .. } => {
                if *bits == 0 {
                    return Ok(u64v(0));
                }
                v.clone().cast(Int::U64)?.bit_and(u64v(bit_mask(*bits)))
            }
            Self::Enum {
                bits, rank_mask, ..
            } => {
                if *bits == 0 {
                    return Ok(u64v(0));
                }
                let at = v.clone().cast(Int::U64)?.bit_and(u64v(63))?;
                let below = u64v(1).shift_left(at)?.wrapping_sub(u64v(1))?;
                let dense = TypedVal::<u64>::from_val(u64v(*rank_mask).bit_and(below)?)?
                    .count_ones()
                    .into_val()
                    .cast(Int::U64)?;
                dense.bit_and(u64v(bit_mask(*bits)))
            }
            Self::Tuple(parts) | Self::Record(parts) => {
                let mut acc = u64v(0);
                for (i, (off, elem)) in parts.iter().enumerate() {
                    if elem.bits() == 0 {
                        continue;
                    }
                    let mut code = elem.encode(&v.clone().field(index(i)?)?)?;
                    if *off > 0 {
                        code = code.shift_left(u64v(u64::from(*off)))?;
                    }
                    acc = acc.bit_or(code)?;
                }
                Ok(acc)
            }
        }
    }

    /// Decodes a `u64` carrying an element code in its low `self.bits()` bits into a register value
    pub fn decode(&self, b: &mut BlockBuilder<'_, '_>, code: StagedVal) -> BuildResult<StagedVal> {
        match self {
            Self::Bool => code.bit_and(u64v(1))?.ne(u64v(0)),
            Self::Int { min, bits, .. } => {
                if *bits == 0 {
                    return Ok(StagedVal::i64(*min));
                }
                let base = code.bit_and(u64v(bit_mask(*bits)))?.cast(Int::I64)?;
                if *min == 0 {
                    Ok(base)
                } else {
                    base.wrapping_add(StagedVal::i64(*min))
                }
            }
            Self::Atom { bits, .. } => {
                if *bits == 0 {
                    return Ok(StagedVal::u32(0));
                }
                code.bit_and(u64v(bit_mask(*bits)))?.cast(Int::U32)
            }
            Self::Enum { bits, ranks, .. } => {
                if *bits == 0 {
                    return Ok(StagedVal::u32(ranks[0]));
                }
                let raw = code.bit_and(u64v(bit_mask(*bits)))?;
                let c = if ranks.len() > 2 {
                    b.share("tag", raw)?
                } else {
                    raw
                };
                let mut out = StagedVal::u32(ranks[0]);
                for (i, &r) in ranks.iter().enumerate().skip(1) {
                    out = StagedVal::select(c.clone().eq(u64v(i as u64))?, StagedVal::u32(r), out)?;
                }
                Ok(out)
            }
            Self::Tuple(parts) | Self::Record(parts) => {
                let code = if parts.len() > 1 {
                    b.share("code", code)?
                } else {
                    code
                };
                let mut decoded = Vec::with_capacity(parts.len());
                for (off, elem) in parts {
                    let slice = if elem.bits() == 0 {
                        u64v(0)
                    } else if *off > 0 {
                        code.clone().shift_right(u64v(u64::from(*off)))?
                    } else {
                        code.clone()
                    };
                    decoded.push(elem.decode(b, slice)?);
                }
                Ok(StagedVal::tuple(decoded))
            }
        }
    }

    /// Encodes a static canonical value into its packed `u64` code, or `None` if incompatible
    pub fn encode_const(&self, v: &CanonValue, u: &Universes) -> Option<u64> {
        match (self, v.node()) {
            (Self::Bool, Node::Bool(b)) => Some(u64::from(b)),
            (Self::Int { min, max, bits }, Node::Int(i)) => {
                let n = i64::from(i);
                (n >= *min && n <= *max).then(|| {
                    if *bits == 0 {
                        0
                    } else {
                        n.abs_diff(*min) & bit_mask(*bits)
                    }
                })
            }
            (Self::Atom { kind, bits, .. }, _) => {
                let pos = u.values(*kind).iter().position(|x| x == v)?;
                Some(if *bits == 0 {
                    0
                } else {
                    (pos as u64) & bit_mask(*bits)
                })
            }
            (
                Self::Enum {
                    kind, bits, ranks, ..
                },
                _,
            ) => {
                let pos = u32::try_from(u.values(*kind).iter().position(|x| x == v)?).ok()?;
                let dense = ranks.iter().position(|&r| r == pos)? as u64;
                Some(if *bits == 0 {
                    0
                } else {
                    dense & bit_mask(*bits)
                })
            }
            (Self::Tuple(parts), Node::Seq(xs)) if parts.len() == xs.len() => {
                let mut acc = 0u64;
                for ((off, elem), x) in parts.iter().zip(xs) {
                    let code = elem.encode_const(x, u)?;
                    if elem.bits() > 0 {
                        acc |= code << *off;
                    }
                }
                Some(acc)
            }
            (Self::Record(parts), Node::Rec(xs)) if parts.len() == xs.len() => {
                // `CanonValue` records store fields sorted by field name, matching `Rep::Record`
                let mut sorted: Vec<_> = xs.iter().collect();
                sorted.sort_by(|(a, _), (b, _)| a.as_str().cmp(b.as_str()));
                let mut acc = 0u64;
                for ((off, elem), (_, x)) in parts.iter().zip(sorted) {
                    let code = elem.encode_const(x, u)?;
                    if elem.bits() > 0 {
                        acc |= code << *off;
                    }
                }
                Some(acc)
            }
            _ => None,
        }
    }
}

/// Low `bits` mask (`bits` in `0..=64`)
pub(super) const fn bit_mask(bits: u32) -> u64 {
    if bits == 0 {
        0
    } else if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

/// Bit width needed to hold every integer in `min..=max` when the span fits in 32 bits
fn bits_for_span(min: i64, max: i64) -> Option<u32> {
    if max < min {
        return None;
    }
    let span = i128::from(max) - i128::from(min);
    if span > i128::from(u32::MAX) {
        return None;
    }
    let bits = if span == 0 {
        0
    } else {
        64 - (span as u64).leading_zeros()
    };
    (bits <= 32).then_some(bits)
}

/// Bit width needed to hold `0..count` (`count >= 1`)
fn bits_for_count(count: usize) -> Option<u32> {
    if count == 0 {
        return None;
    }
    let max = u64::try_from(count - 1).ok()?;
    let bits = if max == 0 {
        0
    } else {
        64 - max.leading_zeros()
    };
    (bits <= 32).then_some(bits)
}

/// Physical word layout of a bit-packed sequence register
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PackLayout {
    /// Single `u64`: length in high `len_bits` bits (`len_shift = 64 - len_bits`), elements in low bits
    Inline { len_bits: u32, len_shift: u32 },
    /// Two scalars `(len: u64, data: u64)` when `cap * elem_bits <= 64`
    Word,
    /// Flat `(len: u64, w0: u64, ...)` (`2 <= w <= MAX_PACK_WORDS`) with `per_word = 64 / elem_bits` elements per word
    Words(u32),
}

/// Descriptor of one bit-packed temporary sequence representation
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SeqPack {
    pub cap: u32,
    pub elem_bits: u32,
    pub per_word: u32,
    pub layout: PackLayout,
    pub elem: PackedElem,
}

impl SeqPack {
    /// Builds a packed layout for `cap` elements of `elem`, or `None` when it does not fit
    fn new(cap: u32, elem: PackedElem) -> Option<Self> {
        let elem_bits = elem.bits();
        if cap == 0 || elem_bits == 0 || elem_bits > 32 {
            return None;
        }
        let per_word = 64 / elem_bits;
        debug_assert!(per_word >= 2);
        let words = cap.div_ceil(per_word);
        if words == 0 || words > MAX_PACK_WORDS {
            return None;
        }
        let len_bits = 64 - u64::from(cap).leading_zeros();
        let data_bits = cap.checked_mul(elem_bits)?;
        let layout = if words == 1 && len_bits.checked_add(data_bits).is_some_and(|t| t <= 64) {
            PackLayout::Inline {
                len_bits,
                len_shift: 64 - len_bits,
            }
        } else if words == 1 {
            PackLayout::Word
        } else {
            PackLayout::Words(words)
        };
        Some(Self {
            cap,
            elem_bits,
            per_word,
            layout,
            elem,
        })
    }

    /// Number of `u64` data words (`1..=MAX_PACK_WORDS`)
    pub const fn data_words(&self) -> usize {
        match self.layout {
            PackLayout::Inline { .. } | PackLayout::Word => 1,
            PackLayout::Words(w) => w as usize,
        }
    }

    /// Number of scalar `u64` leaves (`1` for `Inline`, `2` for `Word`, `1 + w` for `Words(w)`)
    pub const fn leaf_count(&self) -> usize {
        match self.layout {
            PackLayout::Inline { .. } => 1,
            PackLayout::Word => 2,
            PackLayout::Words(w) => 1 + w as usize,
        }
    }

    /// Low-bit mask of one packed element
    pub const fn elem_mask(&self) -> u64 {
        bit_mask(self.elem_bits)
    }

    /// LIR type of a packed sequence register
    pub fn ty(&self) -> Ty {
        match self.layout {
            PackLayout::Inline { .. } => Ty::Int(Int::U64),
            PackLayout::Word => Ty::Tuple(vec![Ty::Int(Int::U64), Ty::Int(Int::U64)]),
            PackLayout::Words(w) => Ty::Tuple(vec![Ty::Int(Int::U64); 1 + w as usize]),
        }
    }

    /// Empty sequence register value (canonical zero bits)
    pub fn zero(&self) -> StagedVal {
        match self.layout {
            PackLayout::Inline { .. } => u64v(0),
            PackLayout::Word => StagedVal::tuple(vec![u64v(0), u64v(0)]),
            PackLayout::Words(w) => StagedVal::tuple(vec![u64v(0); 1 + w as usize]),
        }
    }

    /// Current length as a `u64`
    pub fn len(&self, s: &StagedVal) -> BuildResult<StagedVal> {
        match self.layout {
            PackLayout::Inline { len_shift, .. } => {
                s.clone().shift_right(u64v(u64::from(len_shift)))
            }
            PackLayout::Word | PackLayout::Words(_) => s.clone().field(0),
        }
    }

    /// Raw packed data word `w` (`0..self.data_words()`) with canonical zero padding above live bits
    pub fn data_word(&self, s: &StagedVal, w: usize) -> BuildResult<StagedVal> {
        match self.layout {
            PackLayout::Inline { len_shift, .. } => {
                debug_assert_eq!(w, 0);
                s.clone().bit_and(u64v(bit_mask(len_shift)))
            }
            PackLayout::Word => {
                debug_assert_eq!(w, 0);
                s.clone().field(1)
            }
            PackLayout::Words(_) => s.clone().field(1 + w as u32),
        }
    }

    /// Builds a packed sequence register from a `u64` length and `data_words()` canonical data words
    pub fn assemble_words(
        &self,
        len: StagedVal,
        mut words: Vec<StagedVal>,
    ) -> BuildResult<StagedVal> {
        match self.layout {
            PackLayout::Inline { len_shift, .. } => {
                let data = words.pop().unwrap_or_else(|| u64v(0));
                len.shift_left(u64v(u64::from(len_shift)))?.bit_or(data)
            }
            PackLayout::Word => {
                let data = words.pop().unwrap_or_else(|| u64v(0));
                Ok(StagedVal::tuple(vec![len, data]))
            }
            PackLayout::Words(_) => {
                let mut fields = Vec::with_capacity(1 + words.len());
                fields.push(len);
                fields.extend(words);
                Ok(StagedVal::tuple(fields))
            }
        }
    }

    /// First element (`Head`), assuming length > 0 was checked beforehand
    pub fn head(&self, b: &mut BlockBuilder<'_, '_>, s: &StagedVal) -> BuildResult<StagedVal> {
        let low = match self.layout {
            // element 0 sits in bits 0..elem_bits, below len_shift
            PackLayout::Inline { .. } => s.clone(),
            PackLayout::Word | PackLayout::Words(_) => s.clone().field(1)?,
        };
        self.elem.decode(b, low.bit_and(u64v(self.elem_mask()))?)
    }

    /// Sequence with first element removed (`Tail`), leaving zero bits in every vacated slot
    pub fn tail(&self, b: &mut BlockBuilder<'_, '_>, s: &StagedVal) -> BuildResult<StagedVal> {
        let s = b.share("tail_src", s.clone())?;
        let n = b.share("len", self.len(&s)?)?;
        let non_empty = n.clone().gt(u64v(0))?;
        let next_len = StagedVal::select(non_empty.clone(), n.wrapping_sub(u64v(1))?, u64v(0))?;
        match self.layout {
            PackLayout::Inline { len_shift, .. } => {
                let shifted = s
                    .clone()
                    .bit_and(u64v(bit_mask(len_shift)))?
                    .shift_right(u64v(u64::from(self.elem_bits)))?;
                let out = next_len
                    .shift_left(u64v(u64::from(len_shift)))?
                    .bit_or(shifted)?;
                StagedVal::select(non_empty, out, s)
            }
            PackLayout::Word => {
                let shifted = s
                    .clone()
                    .field(1)?
                    .shift_right(u64v(u64::from(self.elem_bits)))?;
                let out = StagedVal::tuple(vec![next_len, shifted]);
                StagedVal::select(non_empty, out, s)
            }
            PackLayout::Words(w) => {
                let top_shift = (self.per_word - 1) * self.elem_bits;
                let mask = self.elem_mask();
                let mut fields = Vec::with_capacity(1 + w as usize);
                fields.push(next_len);
                for k in 0..w as usize {
                    let cur = s.clone().field(1 + k as u32)?;
                    let mut shifted = cur.shift_right(u64v(u64::from(self.elem_bits)))?;
                    if k + 1 < w as usize {
                        let carry_in = s
                            .clone()
                            .field(2 + k as u32)?
                            .bit_and(u64v(mask))?
                            .shift_left(u64v(u64::from(top_shift)))?;
                        shifted = shifted.bit_or(carry_in)?;
                    }
                    fields.push(shifted);
                }
                let out = StagedVal::tuple(fields);
                StagedVal::select(non_empty, out, s)
            }
        }
    }

    /// Raw packed code at constant 0-based index `idx` (`idx < self.cap`)
    pub fn raw_at_const(&self, s: &StagedVal, idx: usize) -> BuildResult<StagedVal> {
        let w = idx / self.per_word as usize;
        let off = (idx % self.per_word as usize) as u64 * u64::from(self.elem_bits);
        let word = match self.layout {
            // idx < cap ensures off + elem_bits <= len_shift, so elem_mask drops the high length bits
            PackLayout::Inline { .. } => s.clone(),
            PackLayout::Word => s.clone().field(1)?,
            PackLayout::Words(_) => s.clone().field(1 + w as u32)?,
        };
        let shifted = if off > 0 {
            word.shift_right(u64v(off))?
        } else {
            word
        };
        shifted.bit_and(u64v(self.elem_mask()))
    }

    /// Decoded element at constant 0-based index `idx` (`idx < self.cap`)
    pub fn get_const(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedVal,
        idx: usize,
    ) -> BuildResult<StagedVal> {
        self.elem.decode(b, self.raw_at_const(s, idx)?)
    }

    /// Raw packed code at runtime 0-based `idx` (clamped to `0..self.cap`, shift always `< 64`)
    pub fn raw_at(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedVal,
        idx: StagedVal,
    ) -> BuildResult<StagedVal> {
        let safe = b.share(
            "idx",
            StagedVal::select(idx.clone().lt(u64v(u64::from(self.cap)))?, idx, u64v(0))?,
        )?;
        match self.layout {
            PackLayout::Inline { .. } | PackLayout::Word => {
                let word = match self.layout {
                    PackLayout::Inline { .. } => s.clone(),
                    PackLayout::Word => s.clone().field(1)?,
                    PackLayout::Words(_) => unreachable!(),
                };
                let shift = safe.wrapping_mul(u64v(u64::from(self.elem_bits)))?;
                word.shift_right(shift)?.bit_and(u64v(self.elem_mask()))
            }
            PackLayout::Words(w) => {
                let pw = u64::from(self.per_word);
                let mut picked_word = s.clone().field(1)?;
                let mut local = safe.clone();
                for k in 1..w as usize {
                    let base = (k as u64) * pw;
                    let ge = safe.clone().ge(u64v(base))?;
                    picked_word =
                        StagedVal::select(ge.clone(), s.clone().field(1 + k as u32)?, picked_word)?;
                    local = StagedVal::select(ge, safe.clone().wrapping_sub(u64v(base))?, local)?;
                }
                let shift = local.wrapping_mul(u64v(u64::from(self.elem_bits)))?;
                picked_word
                    .shift_right(shift)?
                    .bit_and(u64v(self.elem_mask()))
            }
        }
    }

    /// Decoded element at runtime 0-based `idx` (clamped to `0..self.cap`)
    pub fn get(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedVal,
        idx: StagedVal,
    ) -> BuildResult<StagedVal> {
        let code = self.raw_at(b, s, idx)?;
        self.elem.decode(b, code)
    }

    /// Appends raw packed `code` (already masked to `elem_bits`) at `len` (already checked `< cap`)
    pub fn push_raw(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedVal,
        len: &StagedVal,
        code: StagedVal,
    ) -> BuildResult<StagedVal> {
        let code = b.share("code", code)?;
        match self.layout {
            PackLayout::Inline { len_shift, .. } => {
                let shift = len.clone().wrapping_mul(u64v(u64::from(self.elem_bits)))?;
                let bumped = s.clone().wrapping_add(u64v(1u64 << len_shift))?;
                bumped.bit_or(code.shift_left(shift)?)
            }
            PackLayout::Word => {
                let shift = len.clone().wrapping_mul(u64v(u64::from(self.elem_bits)))?;
                let data = s.clone().field(1)?.bit_or(code.shift_left(shift)?)?;
                Ok(StagedVal::tuple(vec![
                    len.clone().wrapping_add(u64v(1))?,
                    data,
                ]))
            }
            PackLayout::Words(w) => {
                let pw = u64::from(self.per_word);
                let mut fields = Vec::with_capacity(1 + w as usize);
                fields.push(len.clone().wrapping_add(u64v(1))?);
                for k in 0..w as usize {
                    let lo = (k as u64) * pw;
                    let hi = ((k + 1) as u64) * pw;
                    let cur = s.clone().field(1 + k as u32)?;
                    let here = if k == 0 {
                        len.clone().lt(u64v(hi))?
                    } else if k + 1 == w as usize {
                        len.clone().ge(u64v(lo))?
                    } else {
                        len.clone().ge(u64v(lo))?.and(len.clone().lt(u64v(hi))?)?
                    };
                    let local = StagedVal::select(
                        here.clone(),
                        if lo == 0 {
                            len.clone()
                        } else {
                            len.clone().wrapping_sub(u64v(lo))?
                        },
                        u64v(0),
                    )?;
                    let shift = local.wrapping_mul(u64v(u64::from(self.elem_bits)))?;
                    let updated = cur.clone().bit_or(code.clone().shift_left(shift)?)?;
                    fields.push(StagedVal::select(here, updated, cur)?);
                }
                Ok(StagedVal::tuple(fields))
            }
        }
    }

    /// Replaces slot `idx` (`0..len`, checked `< cap`) with `code` (already masked to `elem_bits`)
    pub fn set_raw(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedVal,
        idx: StagedVal,
        code: StagedVal,
    ) -> BuildResult<StagedVal> {
        let safe = b.share(
            "idx",
            StagedVal::select(idx.clone().lt(u64v(u64::from(self.cap)))?, idx, u64v(0))?,
        )?;
        let code = b.share("code", code)?;
        let emask = self.elem_mask();
        match self.layout {
            PackLayout::Inline { .. } => {
                let shift =
                    b.share("shift", safe.wrapping_mul(u64v(u64::from(self.elem_bits)))?)?;
                let clear = u64v(emask).shift_left(shift.clone())?.bit_not()?;
                s.clone().bit_and(clear)?.bit_or(code.shift_left(shift)?)
            }
            PackLayout::Word => {
                let shift =
                    b.share("shift", safe.wrapping_mul(u64v(u64::from(self.elem_bits)))?)?;
                let clear = u64v(emask).shift_left(shift.clone())?.bit_not()?;
                let data = s
                    .clone()
                    .field(1)?
                    .bit_and(clear)?
                    .bit_or(code.shift_left(shift)?)?;
                Ok(StagedVal::tuple(vec![s.clone().field(0)?, data]))
            }
            PackLayout::Words(w) => {
                let pw = u64::from(self.per_word);
                let mut fields = Vec::with_capacity(1 + w as usize);
                fields.push(s.clone().field(0)?);
                for k in 0..w as usize {
                    let lo = (k as u64) * pw;
                    let hi = ((k + 1) as u64) * pw;
                    let cur = s.clone().field(1 + k as u32)?;
                    let here = if k == 0 {
                        safe.clone().lt(u64v(hi))?
                    } else if k + 1 == w as usize {
                        safe.clone().ge(u64v(lo))?
                    } else {
                        safe.clone().ge(u64v(lo))?.and(safe.clone().lt(u64v(hi))?)?
                    };
                    let local = StagedVal::select(
                        here.clone(),
                        if lo == 0 {
                            safe.clone()
                        } else {
                            safe.clone().wrapping_sub(u64v(lo))?
                        },
                        u64v(0),
                    )?;
                    let shift = b.share(
                        "shift",
                        local.wrapping_mul(u64v(u64::from(self.elem_bits)))?,
                    )?;
                    let clear = u64v(emask).shift_left(shift.clone())?.bit_not()?;
                    let updated = cur
                        .clone()
                        .bit_and(clear)?
                        .bit_or(code.clone().shift_left(shift)?)?;
                    fields.push(StagedVal::select(here, updated, cur)?);
                }
                Ok(StagedVal::tuple(fields))
            }
        }
    }

    /// Appends one element `v`, guarding capacity and element range through `guard`
    pub fn append(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedVal,
        v: &StagedVal,
        guard: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal) -> LR<()>,
    ) -> LR<StagedVal> {
        let s = b.share("app_src", s.clone())?;
        let n = b.share("len", self.len(&s)?)?;
        guard(b, n.clone().lt(u64v(u64::from(self.cap)))?)?;
        if !self.elem.always_fits() {
            guard(b, self.elem.fits(v)?)?;
        }
        let code = self.elem.encode(v)?;
        Ok(self.push_raw(b, &s, &n, code)?)
    }

    /// Concatenates two packed sequences of the same layout, guarding total length `<= cap`
    pub fn concat(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        left: &StagedVal,
        right: &StagedVal,
        guard: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal) -> LR<()>,
    ) -> LR<StagedVal> {
        let left = b.share("cat_l", left.clone())?;
        let right = b.share("cat_r", right.clone())?;
        let m = b.share("len_l", self.len(&left)?)?;
        let n = b.share("len_r", self.len(&right)?)?;
        let total = b.share("total", m.clone().wrapping_add(n.clone())?)?;
        guard(b, total.clone().le(u64v(u64::from(self.cap)))?)?;
        match self.layout {
            PackLayout::Inline { len_shift, .. } => {
                let dmask = u64v(bit_mask(len_shift));
                let ldata = left.bit_and(dmask.clone())?;
                let rdata = right.bit_and(dmask)?;
                // when n > 0 and m + n <= cap, m < cap so m * elem_bits < len_shift < 64
                let shift = StagedVal::select(
                    n.gt(u64v(0))?,
                    m.wrapping_mul(u64v(u64::from(self.elem_bits)))?,
                    u64v(0),
                )?;
                let data = ldata.bit_or(rdata.shift_left(shift)?)?;
                Ok(total.shift_left(u64v(u64::from(len_shift)))?.bit_or(data)?)
            }
            PackLayout::Word => {
                // when n > 0 and m + n <= cap, m < cap so m * elem_bits <= (cap - 1) * elem_bits < 64
                let shift = StagedVal::select(
                    n.gt(u64v(0))?,
                    m.wrapping_mul(u64v(u64::from(self.elem_bits)))?,
                    u64v(0),
                )?;
                let data = left.field(1)?.bit_or(right.field(1)?.shift_left(shift)?)?;
                Ok(StagedVal::tuple(vec![total, data]))
            }
            PackLayout::Words(_) => {
                let out: StagedLocal = b.let_val("cat_out", left)?;
                b.for_range_val("i", u64v(0), n, |b, i| {
                    let code = self.raw_at(b, &right, i.clone())?;
                    let pos = m.clone().wrapping_add(i)?;
                    let updated = self.push_raw(b, &out.get(), &pos, code)?;
                    b.assign_local(&out, updated)
                })?;
                Ok(out.get())
            }
        }
    }

    /// Packs a fixed list of register elements (`elems.len() <= self.cap`), checking element ranges
    pub fn pack_elems(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        elems: &[StagedVal],
        guard: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal) -> LR<()>,
    ) -> LR<StagedVal> {
        let mut words = vec![u64v(0); self.data_words()];
        for (i, v) in elems.iter().enumerate() {
            let v = b.share("elem", v.clone())?;
            if !self.elem.always_fits() {
                guard(b, self.elem.fits(&v)?)?;
            }
            let code = self.elem.encode(&v)?;
            let w = i / self.per_word as usize;
            let off = (i % self.per_word as usize) as u64 * u64::from(self.elem_bits);
            let shifted = if off > 0 {
                code.shift_left(u64v(off))?
            } else {
                code
            };
            words[w] = words[w].clone().bit_or(shifted)?;
        }
        Ok(self.assemble_words(u64v(elems.len() as u64), words)?)
    }

    /// Pure packing of register elements when `self.elem.always_fits()` is true
    pub fn pack_elems_pure(&self, elems: &[StagedVal]) -> BuildResult<StagedVal> {
        debug_assert!(self.elem.always_fits());
        let mut words = vec![u64v(0); self.data_words()];
        for (i, v) in elems.iter().enumerate() {
            let code = self.elem.encode(v)?;
            let w = i / self.per_word as usize;
            let off = (i % self.per_word as usize) as u64 * u64::from(self.elem_bits);
            let shifted = if off > 0 {
                code.shift_left(u64v(off))?
            } else {
                code
            };
            words[w] = words[w].clone().bit_or(shifted)?;
        }
        self.assemble_words(u64v(elems.len() as u64), words)
    }

    /// Canonical word-level equality of two packed sequences (unused bits are always zero)
    pub fn eq(&self, x: &StagedVal, y: &StagedVal) -> BuildResult<StagedVal> {
        match self.layout {
            PackLayout::Inline { .. } => x.clone().eq(y.clone()),
            PackLayout::Word => {
                let same_len = x.clone().field(0)?.eq(y.clone().field(0)?)?;
                let same_data = x.clone().field(1)?.eq(y.clone().field(1)?)?;
                same_len.and(same_data)
            }
            PackLayout::Words(w) => {
                let mut all = x.clone().field(0)?.eq(y.clone().field(0)?)?;
                for k in 0..w as usize {
                    let a = x.clone().field(1 + k as u32)?;
                    let c = y.clone().field(1 + k as u32)?;
                    all = all.and(a.eq(c)?)?;
                }
                Ok(all)
            }
        }
    }

    /// Encodes a static canonical sequence `xs` into the `leaf_count()` `u64` words of `self`
    pub fn encode_const(&self, xs: &[CanonValue], u: &Universes, out: &mut Vec<i128>) -> bool {
        if xs.len() > self.cap as usize {
            return false;
        }
        let mut words = vec![0u64; self.data_words()];
        for (i, x) in xs.iter().enumerate() {
            let Some(code) = self.elem.encode_const(x, u) else {
                return false;
            };
            let w = i / self.per_word as usize;
            let off = (i % self.per_word as usize) as u32 * self.elem_bits;
            words[w] |= code << off;
        }
        match self.layout {
            PackLayout::Inline { len_shift, .. } => {
                out.push(i128::from(((xs.len() as u64) << len_shift) | words[0]));
            }
            PackLayout::Word | PackLayout::Words(_) => {
                out.push(xs.len() as i128);
                for w in words {
                    out.push(i128::from(w));
                }
            }
        }
        true
    }
}

/// Element value bounds collected from state layouts and static constants for one sequence sort
#[derive(Clone, Debug, PartialEq, Eq)]
enum ElemBounds {
    Bool,
    Atom(Option<Vec<CanonValue>>),
    Int { min: i64, max: i64 },
    Tuple(Vec<ElemBounds>),
    Record(BTreeMap<String, ElemBounds>),
    Unsupported,
}

impl ElemBounds {
    fn from_repr(sort: &Sort, repr: &VarRepr) -> Self {
        match (sort, repr) {
            (Sort::Bool, VarRepr::Bool) => Self::Bool,
            (Sort::Str | Sort::Model | Sort::Symbol, VarRepr::Enum { values, .. }) => {
                if values.is_empty() {
                    Self::Atom(None)
                } else {
                    Self::Atom(Some(values.clone()))
                }
            }
            (Sort::Int, VarRepr::Int { min, max, .. }) => Self::Int {
                min: *min,
                max: *max,
            },
            (Sort::Int, VarRepr::Enum { values, .. }) => {
                let mut bounds: Option<(i64, i64)> = None;
                for v in values {
                    let Node::Int(i) = v.node() else {
                        return Self::Unsupported;
                    };
                    let n = i64::from(i);
                    bounds = Some(match bounds {
                        Some((lo, hi)) => (lo.min(n), hi.max(n)),
                        None => (n, n),
                    });
                }
                match bounds {
                    Some((min, max)) => Self::Int { min, max },
                    None => Self::Unsupported,
                }
            }
            (Sort::Tuple(ss), VarRepr::Tuple(rs)) if ss.len() == rs.len() => Self::Tuple(
                ss.iter()
                    .zip(rs)
                    .map(|(s, r)| Self::from_repr(s, r))
                    .collect(),
            ),
            (Sort::Record(fs), VarRepr::Record(rs)) if fs.len() == rs.len() => {
                let mut map = BTreeMap::new();
                for (name, s) in fs {
                    let Some((_, r)) = rs.iter().find(|(n, _)| n == name) else {
                        return Self::Unsupported;
                    };
                    map.insert(name.clone(), Self::from_repr(s, r));
                }
                Self::Record(map)
            }
            _ => Self::Unsupported,
        }
    }

    /// Bounds for sorts that need no layout integer range (`Bool` and `Atom` trees)
    fn default_for_sort(sort: &Sort) -> Option<Self> {
        match sort {
            Sort::Bool => Some(Self::Bool),
            Sort::Str | Sort::Model | Sort::Symbol => Some(Self::Atom(None)),
            Sort::Tuple(xs) if !xs.is_empty() => Some(Self::Tuple(
                xs.iter()
                    .map(Self::default_for_sort)
                    .collect::<Option<_>>()?,
            )),
            Sort::Record(fs) if !fs.is_empty() => Some(Self::Record(
                fs.iter()
                    .map(|(n, s)| Some((n.clone(), Self::default_for_sort(s)?)))
                    .collect::<Option<_>>()?,
            )),
            Sort::Bottom
            | Sort::Int
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. }
            | Sort::Dynamic => None,
        }
    }

    fn union(&mut self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bool, Self::Bool) => false,
            (Self::Atom(a), Self::Atom(b)) => match (a, b) {
                (None, _) => false,
                (slot @ Some(_), None) => {
                    *slot = None;
                    true
                }
                (slot @ Some(_), Some(bs)) => {
                    let Some(xs) = slot.as_mut() else {
                        return false;
                    };
                    let before = xs.len();
                    for v in bs {
                        if !xs.contains(v) {
                            xs.push(v.clone());
                        }
                    }
                    if xs.len() > 16 {
                        *slot = None;
                        true
                    } else {
                        xs.len() != before
                    }
                }
            },
            (
                Self::Int {
                    min: a_lo,
                    max: a_hi,
                },
                Self::Int {
                    min: b_lo,
                    max: b_hi,
                },
            ) => {
                let lo = (*a_lo).min(*b_lo);
                let hi = (*a_hi).max(*b_hi);
                let changed = lo != *a_lo || hi != *a_hi;
                *a_lo = lo;
                *a_hi = hi;
                changed
            }
            (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => {
                let mut changed = false;
                for (x, y) in xs.iter_mut().zip(ys) {
                    changed |= x.union(y);
                }
                changed
            }
            (Self::Record(fs), Self::Record(gs))
                if fs.len() == gs.len() && fs.keys().eq(gs.keys()) =>
            {
                let mut changed = false;
                for (x, y) in fs.values_mut().zip(gs.values()) {
                    changed |= x.union(y);
                }
                changed
            }
            (Self::Unsupported, _) => false,
            (slot, _) => {
                *slot = Self::Unsupported;
                true
            }
        }
    }

    fn from_val_info(sort: &Sort, info: &ValInfo) -> Self {
        match (sort, info) {
            (Sort::Bool, _) => Self::Bool,
            (Sort::Str | Sort::Model | Sort::Symbol, ValInfo::Atom(subset)) => {
                Self::Atom(subset.clone())
            }
            (Sort::Str | Sort::Model | Sort::Symbol, _) => Self::Atom(None),
            (Sort::Int, ValInfo::Int { min, max }) => Self::Int {
                min: *min,
                max: *max,
            },
            (Sort::Int, _) => Self::Unsupported,
            (Sort::Tuple(ss), ValInfo::Tuple(vs)) if ss.len() == vs.len() => Self::Tuple(
                ss.iter()
                    .zip(vs)
                    .map(|(s, v)| Self::from_val_info(s, v))
                    .collect(),
            ),
            (Sort::Tuple(ss), _) => Self::Tuple(
                ss.iter()
                    .map(|s| Self::from_val_info(s, &ValInfo::Unknown))
                    .collect(),
            ),
            (Sort::Record(fs), ValInfo::Record(vs)) if fs.len() == vs.len() => {
                let mut map = BTreeMap::new();
                for (name, s) in fs {
                    let v = vs.get(name).unwrap_or(&ValInfo::Unknown);
                    map.insert(name.clone(), Self::from_val_info(s, v));
                }
                Self::Record(map)
            }
            (Sort::Record(fs), _) => Self::Record(
                fs.iter()
                    .map(|(name, s)| (name.clone(), Self::from_val_info(s, &ValInfo::Unknown)))
                    .collect(),
            ),
            _ => Self::Unsupported,
        }
    }

    fn build_packed(&self, sort: &Sort, u: &Universes) -> Option<PackedElem> {
        let elem = match (self, sort) {
            (Self::Bool, Sort::Bool) => PackedElem::Bool,
            (Self::Atom(subset), Sort::Str | Sort::Model | Sort::Symbol) => {
                let kind = match sort {
                    Sort::Str => Kind::Str,
                    Sort::Model => Kind::Model,
                    Sort::Symbol => Kind::Symbol,
                    Sort::Bottom
                    | Sort::Bool
                    | Sort::Int
                    | Sort::Set(_)
                    | Sort::Seq(_)
                    | Sort::Tuple(_)
                    | Sort::Record(_)
                    | Sort::Variants(_)
                    | Sort::Function { .. }
                    | Sort::Dynamic => return None,
                };
                let all = u.values(kind);
                let enum_elem = subset
                    .as_ref()
                    .filter(|vals| !vals.is_empty() && vals.len() <= 16)
                    .and_then(|vals| {
                        let mut ranks: Vec<u32> = vals
                            .iter()
                            .map(|v| {
                                all.iter()
                                    .position(|x| x == v)
                                    .and_then(|p| u32::try_from(p).ok())
                            })
                            .collect::<Option<_>>()?;
                        ranks.sort_unstable();
                        ranks.dedup();
                        if ranks.len() >= all.len() || !ranks.iter().all(|&r| r < 64) {
                            return None;
                        }
                        let bits = bits_for_count(ranks.len())?;
                        let rank_mask = ranks.iter().fold(0u64, |acc, &r| acc | (1u64 << r));
                        Some(PackedElem::Enum {
                            kind,
                            bits,
                            ranks,
                            rank_mask,
                        })
                    });
                match enum_elem {
                    Some(pe) => pe,
                    None => {
                        let count = all.len();
                        let bits = bits_for_count(count)?;
                        PackedElem::Atom {
                            kind,
                            bits,
                            count: u32::try_from(count).ok()?,
                        }
                    }
                }
            }
            (Self::Int { min, max }, Sort::Int) => {
                let bits = bits_for_span(*min, *max)?;
                PackedElem::Int {
                    min: *min,
                    max: *max,
                    bits,
                }
            }
            (Self::Tuple(bs), Sort::Tuple(ss)) if bs.len() == ss.len() && !ss.is_empty() => {
                let mut parts = Vec::with_capacity(bs.len());
                let mut off = 0u32;
                for (b, s) in bs.iter().zip(ss) {
                    let pe = b.build_packed(s, u)?;
                    let w = pe.bits();
                    parts.push((off, pe));
                    off = off.checked_add(w)?;
                }
                if off > 32 {
                    return None;
                }
                PackedElem::Tuple(parts)
            }
            (Self::Record(bs), Sort::Record(ss))
                if bs.len() == ss.len() && !ss.is_empty() && bs.keys().eq(ss.keys()) =>
            {
                let mut parts = Vec::with_capacity(bs.len());
                let mut off = 0u32;
                for (b, s) in bs.values().zip(ss.values()) {
                    let pe = b.build_packed(s, u)?;
                    let w = pe.bits();
                    parts.push((off, pe));
                    off = off.checked_add(w)?;
                }
                if off > 32 {
                    return None;
                }
                PackedElem::Record(parts)
            }
            _ => return None,
        };
        (elem.bits() <= 32).then_some(elem)
    }
}

/// Per-sort sequence capacities and element bounds
#[derive(Default)]
struct SeqRooms {
    caps: Vec<(Sort, u32)>,
    layout_caps: Vec<(Sort, u32)>,
    flows: Vec<(Sort, Sort)>,
    elem_bounds: Vec<(Sort, ElemBounds)>,
}

impl SeqRooms {
    fn get(&self, sort: &Sort) -> u32 {
        (self.caps.iter())
            .find(|(s, _)| s == sort)
            .map_or(0, |(_, n)| *n)
    }

    fn layout_cap(&self, sort: &Sort) -> u32 {
        (self.layout_caps.iter())
            .find(|(s, _)| s == sort)
            .map_or(0, |(_, n)| *n)
    }

    fn reserve(&mut self, sort: &Sort, cap: u32) {
        if cap == 0 {
            return;
        }
        match self.caps.iter_mut().find(|(s, _)| s == sort) {
            Some((_, n)) => *n = (*n).max(cap),
            None => self.caps.push((sort.clone(), cap)),
        }
    }

    fn reserve_layout(&mut self, sort: &Sort, cap: u32) {
        self.reserve(sort, cap);
        if cap == 0 {
            return;
        }
        match self.layout_caps.iter_mut().find(|(s, _)| s == sort) {
            Some((_, n)) => *n = (*n).max(cap),
            None => self.layout_caps.push((sort.clone(), cap)),
        }
    }

    fn record_bounds(&mut self, sort: &Sort, bounds: ElemBounds) -> bool {
        if matches!(sort, Sort::Seq(e) if **e == Sort::Bottom) {
            return false;
        }
        match self.elem_bounds.iter_mut().find(|(s, _)| s == sort) {
            Some((_, existing)) => existing.union(&bounds),
            None => {
                self.elem_bounds.push((sort.clone(), bounds));
                true
            }
        }
    }

    fn widen_elem_const(&mut self, sort: &Sort, c: &CanonValue) {
        if let Sort::Seq(elem) = sort {
            let info = ValInfo::from_const_as(elem, c);
            if info != ValInfo::Bottom {
                self.record_bounds(sort, ElemBounds::from_val_info(elem, &info));
            }
        }
    }

    fn widen_from_info(&mut self, sort: &Sort, info: &ValInfo) {
        if *info == ValInfo::Bottom {
            return;
        }
        match (sort, info) {
            (Sort::Seq(elem), ValInfo::Seq { elem: ve, .. }) => {
                if **ve != ValInfo::Bottom {
                    self.record_bounds(sort, ElemBounds::from_val_info(elem, ve));
                    self.widen_from_info(elem, ve);
                }
            }
            (Sort::Seq(elem), ValInfo::Tuple(xs)) => {
                for x in xs {
                    if *x != ValInfo::Bottom {
                        self.record_bounds(sort, ElemBounds::from_val_info(elem, x));
                        self.widen_from_info(elem, x);
                    }
                }
            }
            (Sort::Seq(elem), ValInfo::Fun(vr)) => {
                if **vr != ValInfo::Bottom {
                    self.record_bounds(sort, ElemBounds::from_val_info(elem, vr));
                    self.widen_from_info(elem, vr);
                }
            }
            (Sort::Seq(elem), _) => {
                self.record_bounds(sort, ElemBounds::from_val_info(elem, &ValInfo::Unknown));
                self.widen_from_info(elem, &ValInfo::Unknown);
            }
            (Sort::Tuple(ss), ValInfo::Tuple(vs)) if ss.len() == vs.len() => {
                ss.iter()
                    .zip(vs)
                    .for_each(|(s, v)| self.widen_from_info(s, v));
            }
            (Sort::Tuple(ss), ValInfo::Fun(vr)) => {
                ss.iter().for_each(|s| self.widen_from_info(s, vr));
            }
            (Sort::Tuple(ss), ValInfo::Seq { elem, .. }) => {
                ss.iter().for_each(|s| self.widen_from_info(s, elem));
            }
            (Sort::Record(fs), ValInfo::Record(vs)) => {
                for (name, s) in fs {
                    let v = vs.get(name).unwrap_or(&ValInfo::Unknown);
                    self.widen_from_info(s, v);
                }
            }
            (Sort::Variants(rows), ValInfo::Record(vs)) => {
                if let Some(fs) = rows
                    .iter()
                    .find(|fs| fs.len() == vs.len() && fs.keys().all(|k| vs.contains_key(k)))
                {
                    for (name, s) in fs {
                        if let Some(v) = vs.get(name) {
                            self.widen_from_info(s, v);
                        }
                    }
                } else {
                    for fs in rows {
                        fs.values()
                            .for_each(|s| self.widen_from_info(s, &ValInfo::Unknown));
                    }
                }
            }
            (Sort::Set(elem), ValInfo::Set(ve)) => self.widen_from_info(elem, ve),
            (Sort::Function { range, .. }, ValInfo::Fun(vr)) => self.widen_from_info(range, vr),
            (Sort::Function { range, .. }, ValInfo::Tuple(vs)) => {
                vs.iter().for_each(|v| self.widen_from_info(range, v));
            }
            (Sort::Function { range, .. }, ValInfo::Seq { elem, .. }) => {
                self.widen_from_info(range, elem);
            }
            (Sort::Function { range, .. }, ValInfo::Record(vs)) => {
                vs.values().for_each(|v| self.widen_from_info(range, v));
            }
            (Sort::Tuple(ss), _) => {
                ss.iter()
                    .for_each(|s| self.widen_from_info(s, &ValInfo::Unknown));
            }
            (Sort::Record(fs), _) => {
                fs.values()
                    .for_each(|s| self.widen_from_info(s, &ValInfo::Unknown));
            }
            (Sort::Variants(rows), _) => {
                for fs in rows {
                    fs.values()
                        .for_each(|s| self.widen_from_info(s, &ValInfo::Unknown));
                }
            }
            (Sort::Set(elem), _) => self.widen_from_info(elem, &ValInfo::Unknown),
            (Sort::Function { range, .. }, _) => self.widen_from_info(range, &ValInfo::Unknown),
            (
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Dynamic,
                _,
            ) => {}
        }
    }

    fn flow_tail(&mut self, from: &Sort, to: &Sort) {
        if let (Sort::Tuple(xs), Sort::Seq(te)) = (from, to) {
            self.reserve(
                to,
                u32::try_from(xs.len().saturating_sub(1)).unwrap_or(u32::MAX),
            );
            xs.iter().skip(1).for_each(|x| self.flow(x, te));
        } else {
            self.flow(from, to);
        }
    }

    fn bounds(&self, sort: &Sort) -> Option<&ElemBounds> {
        self.elem_bounds
            .iter()
            .find(|(s, _)| s == sort)
            .map(|(_, b)| b)
    }

    fn flow(&mut self, from: &Sort, to: &Sort) {
        if from == to || matches!(from, Sort::Bottom) || matches!(to, Sort::Dynamic) {
            return;
        }
        match (from, to) {
            (Sort::Seq(fe), Sort::Seq(te)) => {
                let edge = (from.clone(), to.clone());
                if !self.flows.contains(&edge) {
                    self.flows.push(edge);
                }
                self.flow(fe, te);
            }
            (Sort::Tuple(xs), Sort::Seq(te)) => {
                self.reserve(to, u32::try_from(xs.len()).unwrap_or(u32::MAX));
                xs.iter().for_each(|x| self.flow(x, te));
            }
            (Sort::Seq(fe), Sort::Tuple(ys)) => {
                ys.iter().for_each(|y| self.flow(fe, y));
            }
            (Sort::Set(fe), Sort::Set(te)) => self.flow(fe, te),
            (Sort::Tuple(xs), Sort::Tuple(ys)) if xs.len() == ys.len() => {
                xs.iter().zip(ys).for_each(|(x, y)| self.flow(x, y));
            }
            (Sort::Record(fs), Sort::Record(gs))
                if fs.len() == gs.len() && fs.keys().eq(gs.keys()) =>
            {
                fs.values()
                    .zip(gs.values())
                    .for_each(|(x, y)| self.flow(x, y));
            }
            (Sort::Record(fs), Sort::Variants(rows)) => {
                if let Some(gs) = rows
                    .iter()
                    .find(|gs| gs.len() == fs.len() && gs.keys().eq(fs.keys()))
                {
                    fs.values()
                        .zip(gs.values())
                        .for_each(|(x, y)| self.flow(x, y));
                }
            }
            (Sort::Variants(frows), Sort::Variants(trows)) => {
                for fs in frows {
                    if let Some(gs) = trows
                        .iter()
                        .find(|gs| gs.len() == fs.len() && gs.keys().eq(fs.keys()))
                    {
                        fs.values()
                            .zip(gs.values())
                            .for_each(|(x, y)| self.flow(x, y));
                    }
                }
            }
            (Sort::Tuple(xs), Sort::Function { range, .. }) => {
                xs.iter().for_each(|x| self.flow(x, range));
            }
            (Sort::Record(fs), Sort::Function { range, .. }) => {
                fs.values().for_each(|x| self.flow(x, range));
            }
            (Sort::Function { range: fr, .. }, Sort::Function { range: tr, .. }) => {
                self.flow(fr, tr);
            }
            (Sort::Function { range: fr, .. }, Sort::Tuple(ys)) => {
                ys.iter().for_each(|y| self.flow(fr, y));
            }
            (Sort::Function { range: fr, .. }, Sort::Seq(te)) => {
                self.flow(fr, te);
            }
            _ => {}
        }
    }

    fn propagate(&mut self) {
        let flows = self.flows.clone();
        loop {
            let mut changed = false;
            for (from, to) in &flows {
                let cap = self.get(from);
                if cap > self.get(to) {
                    self.reserve(to, cap);
                    changed = true;
                }
                if let Some(fb) = self.bounds(from).cloned()
                    && self.record_bounds(to, fb)
                {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn constant(&mut self, c: &CanonValue) {
        let sort = sorts::of_value(c);
        self.constant_as(&sort, c);
    }

    fn constant_as(&mut self, sort: &Sort, c: &CanonValue) {
        held_parts(sort, c, &mut |sort, v| {
            if let (Sort::Seq(_), Node::Seq(xs)) = (sort, v.node()) {
                self.reserve(sort, u32::try_from(xs.len()).unwrap_or(u32::MAX));
                xs.iter().for_each(|x| self.widen_elem_const(sort, x));
            }
        });
    }

    fn layout(&mut self, s: &Sort, r: &VarRepr) {
        stored_parts(s, r, &mut |sort, part| match part {
            Stored::Value(v) => self.constant_as(sort, v),
            Stored::Elements { max_len, elem } => {
                self.reserve_layout(sort, max_len);
                if let Sort::Seq(e) = sort
                    && max_len > 0
                {
                    self.record_bounds(sort, ElemBounds::from_repr(e, elem));
                }
            }
            Stored::Members(_) => {}
        });
    }
}

/// Whether `sort` holds a value that `SYMMETRY` may permute (`Model`, `Symbol`, or `Dynamic`)
fn holds_sym_sort(sort: &Sort) -> bool {
    match sort {
        Sort::Model | Sort::Symbol | Sort::Dynamic => true,
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str => false,
        Sort::Set(e) | Sort::Seq(e) => holds_sym_sort(e),
        Sort::Tuple(xs) => xs.iter().any(holds_sym_sort),
        Sort::Record(fs) => fs.values().any(holds_sym_sort),
        Sort::Variants(rows) => rows.iter().any(|fs| fs.values().any(holds_sym_sort)),
        Sort::Function { dom, range } => holds_sym_sort(dom) || holds_sym_sort(range),
    }
}

/// Collects sequence and set sorts nested anywhere inside `sort`
fn collection_sorts(sort: &Sort, out: &mut Vec<Sort>) {
    match sort {
        Sort::Seq(e) | Sort::Set(e) => {
            if !out.contains(sort) {
                out.push(sort.clone());
            }
            collection_sorts(e, out);
        }
        Sort::Tuple(xs) => xs.iter().for_each(|x| collection_sorts(x, out)),
        Sort::Record(fs) => fs.values().for_each(|x| collection_sorts(x, out)),
        Sort::Variants(rows) => rows
            .iter()
            .flat_map(|fs| fs.values())
            .for_each(|x| collection_sorts(x, out)),
        Sort::Function { dom, range } => {
            collection_sorts(dom, out);
            collection_sorts(range, out);
        }
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => {}
    }
}

/// Sound abstract value bounds used to size temporary sequence capacities and element ranges
#[derive(Clone, Debug, PartialEq, Eq)]
enum ValInfo {
    /// Empty container (`<<>>`, `{}`): identity element for [`Self::join`]
    Bottom,
    /// Value whose length or integer range is not statically bounded
    Unknown,
    Bool,
    Int {
        min: i64,
        max: i64,
    },
    Atom(Option<Vec<CanonValue>>),
    Seq {
        max_len: Option<u32>,
        elem: Box<ValInfo>,
    },
    Tuple(Vec<ValInfo>),
    Record(BTreeMap<String, ValInfo>),
    Set(Box<ValInfo>),
    Fun(Box<ValInfo>),
}

impl ValInfo {
    fn from_repr(sort: &Sort, repr: &VarRepr) -> Self {
        match repr {
            VarRepr::Bool => Self::Bool,
            VarRepr::Int { min, max, .. } => Self::Int {
                min: *min,
                max: *max,
            },
            VarRepr::Enum { values, .. } => {
                if values.is_empty() {
                    Self::Unknown
                } else {
                    values.iter().fold(Self::Bottom, |acc, v| {
                        acc.join(&Self::from_const_as(sort, v))
                    })
                }
            }
            VarRepr::BitSet { universe, .. } => {
                let elem_sort = sorts::elem(sort);
                let elem = universe.iter().fold(Self::Bottom, |acc, v| {
                    acc.join(&Self::from_const_as(&elem_sort, v))
                });
                Self::Set(Box::new(elem))
            }
            VarRepr::SparseSet { elem, .. } => {
                Self::Set(Box::new(Self::from_repr(&sorts::elem(sort), elem)))
            }
            VarRepr::Seq { max_len, elem, .. } => {
                let elem_sort = sorts::apply(sort);
                let elem_info = if *max_len == 0 || elem_sort == Sort::Bottom {
                    Self::Bottom
                } else {
                    Self::from_repr(&elem_sort, elem)
                };
                Self::Seq {
                    max_len: Some(*max_len),
                    elem: Box::new(elem_info),
                }
            }
            VarRepr::Tuple(rs) => match sort {
                Sort::Tuple(ts) if ts.len() == rs.len() => Self::Tuple(
                    ts.iter()
                        .zip(rs)
                        .map(|(t, r)| Self::from_repr(t, r))
                        .collect(),
                ),
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. }
                | Sort::Dynamic => {
                    let elem = sorts::apply(sort);
                    Self::Tuple(rs.iter().map(|r| Self::from_repr(&elem, r)).collect())
                }
            },
            VarRepr::Record(rs) => match sort {
                Sort::Record(fs) => {
                    let mut map = BTreeMap::new();
                    for (name, r) in rs {
                        let v = fs
                            .get(name)
                            .map_or(Self::Unknown, |s| Self::from_repr(s, r));
                        map.insert(name.clone(), v);
                    }
                    Self::Record(map)
                }
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Variants(_)
                | Sort::Function { .. }
                | Sort::Dynamic => {
                    let elem = sorts::apply(sort);
                    let mut map = BTreeMap::new();
                    for (name, r) in rs {
                        map.insert(name.clone(), Self::from_repr(&elem, r));
                    }
                    Self::Record(map)
                }
            },
            VarRepr::Function { range, .. } | VarRepr::Map { range, .. } => {
                Self::Fun(Box::new(Self::from_repr(&sorts::apply(sort), range)))
            }
            VarRepr::Interned => Self::Unknown,
        }
    }

    fn from_const_as(sort: &Sort, c: &CanonValue) -> Self {
        match (sort, c.node()) {
            (_, Node::Bool(_)) => Self::Bool,
            (_, Node::Int(i)) => Self::Int {
                min: i64::from(i),
                max: i64::from(i),
            },
            (_, Node::Str(_) | Node::Model(_)) => Self::Atom(Some(vec![c.clone()])),
            (Sort::Tuple(ts), Node::Seq(xs)) if ts.len() == xs.len() => Self::Tuple(
                ts.iter()
                    .zip(xs)
                    .map(|(t, x)| Self::from_const_as(t, x))
                    .collect(),
            ),
            (Sort::Seq(elem), Node::Seq(xs)) => {
                let joined = xs.iter().fold(Self::Bottom, |acc, x| {
                    acc.join(&Self::from_const_as(elem, x))
                });
                Self::Seq {
                    max_len: Some(u32::try_from(xs.len()).unwrap_or(u32::MAX)),
                    elem: Box::new(joined),
                }
            }
            (_, Node::Seq(xs)) => Self::Tuple(
                xs.iter()
                    .map(|x| Self::from_const_as(&sorts::of_value(x), x))
                    .collect(),
            ),
            (Sort::Record(fs), Node::Rec(xs)) => {
                let mut map = BTreeMap::new();
                for (name, x) in xs {
                    let s = fs
                        .get(name.as_str())
                        .cloned()
                        .unwrap_or_else(|| sorts::of_value(x));
                    map.insert(name.as_str().to_owned(), Self::from_const_as(&s, x));
                }
                Self::Record(map)
            }
            (_, Node::Rec(xs)) => Self::Record(
                xs.iter()
                    .map(|(name, x)| {
                        (
                            name.as_str().to_owned(),
                            Self::from_const_as(&sorts::of_value(x), x),
                        )
                    })
                    .collect(),
            ),
            (Sort::Set(elem), Node::Set(xs)) => {
                let joined = xs.iter().fold(Self::Bottom, |acc, x| {
                    acc.join(&Self::from_const_as(elem, x))
                });
                Self::Set(Box::new(joined))
            }
            (_, Node::Set(xs)) => {
                let joined = xs.iter().fold(Self::Bottom, |acc, x| {
                    acc.join(&Self::from_const_as(&sorts::of_value(x), x))
                });
                Self::Set(Box::new(joined))
            }
            (Sort::Function { range, .. }, Node::Fun(kvs)) => {
                let joined = kvs.iter().fold(Self::Bottom, |acc, (_, v)| {
                    acc.join(&Self::from_const_as(range, v))
                });
                Self::Fun(Box::new(joined))
            }
            (_, Node::Fun(kvs)) => {
                let joined = kvs.iter().fold(Self::Bottom, |acc, (_, v)| {
                    acc.join(&Self::from_const_as(&sorts::of_value(v), v))
                });
                Self::Fun(Box::new(joined))
            }
        }
    }

    fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Bottom, x) | (x, Self::Bottom) => x.clone(),
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Bool, Self::Bool) => Self::Bool,
            (
                Self::Int {
                    min: a_lo,
                    max: a_hi,
                },
                Self::Int {
                    min: b_lo,
                    max: b_hi,
                },
            ) => Self::Int {
                min: (*a_lo).min(*b_lo),
                max: (*a_hi).max(*b_hi),
            },
            (Self::Atom(Some(a)), Self::Atom(Some(b))) => {
                let mut merged = a.clone();
                for v in b {
                    if !merged.contains(v) {
                        merged.push(v.clone());
                    }
                }
                if merged.len() <= 16 {
                    Self::Atom(Some(merged))
                } else {
                    Self::Atom(None)
                }
            }
            (Self::Atom(_), Self::Atom(_)) => Self::Atom(None),
            (
                Self::Seq {
                    max_len: la,
                    elem: ea,
                },
                Self::Seq {
                    max_len: lb,
                    elem: eb,
                },
            ) => Self::Seq {
                max_len: la.zip(*lb).map(|(a, b)| a.max(b)),
                elem: Box::new(ea.join(eb)),
            },
            (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => {
                Self::Tuple(xs.iter().zip(ys).map(|(x, y)| x.join(y)).collect())
            }
            (Self::Tuple(xs), Self::Tuple(ys)) => {
                let max_len = u32::try_from(xs.len().max(ys.len())).unwrap_or(u32::MAX);
                let joined = xs
                    .iter()
                    .chain(ys.iter())
                    .fold(Self::Bottom, |acc, x| acc.join(x));
                Self::Seq {
                    max_len: Some(max_len),
                    elem: Box::new(joined),
                }
            }
            (Self::Tuple(xs), Self::Seq { max_len, elem })
            | (Self::Seq { max_len, elem }, Self::Tuple(xs)) => {
                let tlen = u32::try_from(xs.len()).unwrap_or(u32::MAX);
                let joined_elem = xs.iter().fold((**elem).clone(), |acc, x| acc.join(x));
                Self::Seq {
                    max_len: max_len.map(|n| n.max(tlen)),
                    elem: Box::new(joined_elem),
                }
            }
            (Self::Tuple(xs), Self::Fun(r)) | (Self::Fun(r), Self::Tuple(xs)) => {
                let joined = xs.iter().fold((**r).clone(), |acc, x| acc.join(x));
                Self::Fun(Box::new(joined))
            }
            (Self::Seq { elem, .. }, Self::Fun(r)) | (Self::Fun(r), Self::Seq { elem, .. }) => {
                Self::Fun(Box::new(elem.join(r)))
            }
            (Self::Record(fs), Self::Record(gs)) => {
                // A successful field read draws only from rows that have the field.
                let mut fields = fs.clone();
                for (key, value) in gs {
                    let entry = fields.entry(key.clone()).or_insert(Self::Bottom);
                    *entry = entry.join(value);
                }
                Self::Record(fields)
            }
            (Self::Set(a), Self::Set(b)) => Self::Set(Box::new(a.join(b))),
            (Self::Fun(a), Self::Fun(b)) => Self::Fun(Box::new(a.join(b))),
            _ => Self::Unknown,
        }
    }

    /// Enumerate a bounded superset. Every runtime insertion still checks its position.
    fn finite(&self, sort: &Sort, u: &Universes, tree: &Tree) -> Option<Vec<CanonValue>> {
        fn product(
            columns: &[Vec<CanonValue>],
        ) -> Option<impl Iterator<Item = Vec<CanonValue>> + '_> {
            let factors = columns.iter().map(Vec::as_slice).collect();
            ops::product_rows(factors, INT_SET, "a temporary set universe").ok()
        }
        match (sort, self) {
            (_, Self::Bottom) => Some(Vec::new()),
            (Sort::Bool, _) => Some(u.bools.clone()),
            (Sort::Int, Self::Int { min, max }) => {
                let lo = i32::try_from(*min).ok()?;
                let hi = i32::try_from(*max).ok()?;
                (lo <= hi && hi.abs_diff(lo) < INT_SET as u32)
                    .then(|| (lo..=hi).map(|i| tree.int(i)).collect())
            }
            (Sort::Model | Sort::Str, Self::Atom(Some(values))) => Some(values.clone()),
            (Sort::Model | Sort::Str, _) => {
                let values = u.values(Kind::of(sort)?);
                (values.len() <= INT_SET).then(|| values.to_vec())
            }
            (Sort::Seq(t), Self::Tuple(xs)) => {
                let columns = xs
                    .iter()
                    .map(|x| x.finite(t, u, tree))
                    .collect::<Option<Vec<_>>>()?;
                product(&columns)?.map(|row| tree.seq(row).ok()).collect()
            }
            (Sort::Tuple(ts), Self::Tuple(xs)) if ts.len() == xs.len() => {
                let columns = ts
                    .iter()
                    .zip(xs)
                    .map(|(t, x)| x.finite(t, u, tree))
                    .collect::<Option<Vec<_>>>()?;
                product(&columns)?.map(|row| tree.seq(row).ok()).collect()
            }
            (Sort::Record(fs), Self::Record(xs)) => {
                let names = fs
                    .keys()
                    .map(|n| tree.names().get(n))
                    .collect::<Option<Vec<_>>>()?;
                let columns = fs
                    .iter()
                    .map(|(n, t)| xs.get(n)?.finite(t, u, tree))
                    .collect::<Option<Vec<_>>>()?;
                product(&columns)?
                    .map(|row| tree.record(names.iter().cloned().zip(row).collect()).ok())
                    .collect()
            }
            (Sort::Variants(rows), Self::Record(_)) => {
                let mut values = Vec::new();
                for row in rows {
                    values.extend(self.finite(&Sort::Record(row.clone()), u, tree)?);
                    if values.len() > INT_SET {
                        return None;
                    }
                }
                Some(values)
            }
            (
                Sort::Seq(t),
                Self::Seq {
                    max_len: Some(n),
                    elem,
                },
            ) if (*n as usize) < INT_SET => {
                let elems = elem.finite(t, u, tree)?;
                let mut values = Vec::new();
                for len in 0..=*n as usize {
                    let rows = ops::product_rows(
                        vec![elems.as_slice(); len],
                        INT_SET - values.len(),
                        "a temporary sequence universe",
                    )
                    .ok()?;
                    for row in rows {
                        values.push(tree.seq(row).ok()?);
                    }
                }
                Some(values)
            }
            (Sort::Set(t), Self::Set(elem)) => {
                let members = elem.finite(t, u, tree)?;
                if members.len() > INT_SET.ilog2() as usize {
                    return None;
                }
                let base = tree.set(members).ok()?;
                let subsets = ops::subset::<_, OpError>(tree, &base).ok()?;
                let Node::Set(values) = subsets.node() else {
                    return None;
                };
                Some(values.to_vec())
            }
            (Sort::Function { dom, range }, Self::Fun(info)) => {
                let keys = u.keys(u.keys_of(dom)?);
                if keys.len() > MAX_UNIVERSE {
                    return None;
                }
                let mut cells = vec![None];
                cells.extend(info.finite(range, u, tree)?.into_iter().map(Some));
                let rows = ops::product_rows(
                    vec![cells.as_slice(); keys.len()],
                    INT_SET,
                    "a temporary function universe",
                )
                .ok()?;
                rows.map(|row| {
                    let entries = keys
                        .iter()
                        .zip(row)
                        .filter_map(|(k, v)| v.map(|v| (k.clone(), v)))
                        .collect();
                    tree.function(entries).ok()
                })
                .collect()
            }
            _ => None,
        }
    }

    fn seq_len(&self) -> Option<u32> {
        match self {
            Self::Bottom => Some(0),
            Self::Seq { max_len, .. } => *max_len,
            Self::Tuple(xs) => Some(u32::try_from(xs.len()).unwrap_or(u32::MAX)),
            Self::Unknown
            | Self::Bool
            | Self::Int { .. }
            | Self::Atom(_)
            | Self::Record(_)
            | Self::Set(_)
            | Self::Fun(_) => None,
        }
    }

    fn seq_elem(&self) -> Self {
        match self {
            Self::Bottom => Self::Bottom,
            Self::Seq { elem, .. } => (**elem).clone(),
            Self::Tuple(xs) => xs.iter().fold(Self::Bottom, |acc, x| acc.join(x)),
            Self::Unknown
            | Self::Bool
            | Self::Int { .. }
            | Self::Atom(_)
            | Self::Record(_)
            | Self::Set(_)
            | Self::Fun(_) => Self::Unknown,
        }
    }

    fn set_elem(&self) -> Self {
        match self {
            Self::Bottom => Self::Bottom,
            Self::Set(e) => (**e).clone(),
            Self::Unknown
            | Self::Bool
            | Self::Int { .. }
            | Self::Atom(_)
            | Self::Seq { .. }
            | Self::Tuple(_)
            | Self::Record(_)
            | Self::Fun(_) => Self::Unknown,
        }
    }
}

/// Computes sequence capacities and joins the member bounds of all sets sharing a form.
fn collect_bounds(
    p: &CoreProgram,
    layout: &LayoutPlan,
    seq_rooms: &mut SeqRooms,
    joined: u32,
) -> Vec<(Sort, ValInfo)> {
    let vars: HashMap<VarId, ValInfo> = layout
        .schema
        .vars
        .iter()
        .map(|v| (v.var, ValInfo::from_repr(&v.sort, &v.repr)))
        .collect();
    let mut infos = HashMap::<TempId, ValInfo>::new();
    for s in &p.next {
        seq_ops_action(&s.body, &vars, seq_rooms, joined, &mut infos);
    }
    for inv in &p.invariants {
        seq_ops_block(&inv.body, &vars, seq_rooms, joined, &mut infos);
    }
    if let Some(v) = &p.view {
        let out = seq_ops_block(v, &vars, seq_rooms, joined, &mut infos);
        if let Some(view) = &layout.view {
            for var in &view.vars {
                if matches!(var.sort, Sort::Seq(_))
                    && let Some(n) = out.seq_len()
                {
                    seq_rooms.reserve(&var.sort, n);
                }
                seq_rooms.widen_from_info(&var.sort, &out);
            }
        }
    }
    if let Some(live) = &p.live {
        for body in live.blocks() {
            seq_ops_block(body, &vars, seq_rooms, joined, &mut infos);
        }
    }
    let mut stored = Vec::new();
    for var in layout
        .schema
        .vars
        .iter()
        .chain(layout.view.iter().flat_map(|v| &v.vars))
    {
        collection_sorts(&var.sort, &mut stored);
    }
    let mut sets: Vec<(Sort, ValInfo)> = Vec::new();
    for (id, sort) in (0..).zip(&p.temps) {
        let Sort::Set(elem) = sort else { continue };
        if sorts::has_dynamic(elem) || stored.contains(sort) {
            continue;
        }
        let info = infos
            .remove(&TempId(id))
            .unwrap_or(ValInfo::Unknown)
            .set_elem();
        if let Some((_, prev)) = sets.iter_mut().find(|(s, _)| s == elem.as_ref()) {
            *prev = prev.join(&info);
        } else {
            sets.push(((**elem).clone(), info));
        }
    }
    sets
}

fn val_info(v: &CoreVal, infos: &HashMap<TempId, ValInfo>) -> ValInfo {
    match v {
        CoreVal::Static(c) => ValInfo::from_const_as(&sorts::of_value(c), c),
        CoreVal::Dynamic(t, sort) => infos.get(t).cloned().unwrap_or_else(|| match sort {
            Sort::Bottom => ValInfo::Bottom,
            Sort::Seq(e) if **e == Sort::Bottom => ValInfo::Seq {
                max_len: Some(0),
                elem: Box::new(ValInfo::Bottom),
            },
            Sort::Bool => ValInfo::Bool,
            Sort::Str | Sort::Model | Sort::Symbol => ValInfo::Atom(None),
            Sort::Tuple(xs) => ValInfo::Tuple(vec![ValInfo::Unknown; xs.len()]),
            Sort::Int
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. }
            | Sort::Dynamic => ValInfo::Unknown,
        }),
    }
}

fn bind_iter_plan(plan: &IterPlan, infos: &mut HashMap<TempId, ValInfo>) {
    for b in &plan.bounds {
        let bound_info = match &b.domain {
            Domain::Interval { lo, hi } => match (val_info(lo, infos), val_info(hi, infos)) {
                (ValInfo::Int { min: lo_min, .. }, ValInfo::Int { max: hi_max, .. }) => {
                    if lo_min <= hi_max {
                        ValInfo::Int {
                            min: lo_min,
                            max: hi_max,
                        }
                    } else {
                        ValInfo::Bottom
                    }
                }
                _ => ValInfo::Unknown,
            },
            Domain::Set(s) => val_info(s, infos).set_elem(),
        };
        infos.insert(b.elem, bound_info);
    }
}

fn seq_ops_action(
    a: &Action,
    vars: &HashMap<VarId, ValInfo>,
    seq_rooms: &mut SeqRooms,
    joined: u32,
    infos: &mut HashMap<TempId, ValInfo>,
) {
    match a {
        Action::Disabled | Action::Raise(_) | Action::Found => {}
        Action::Do(stmts, rest) => {
            seq_ops_stmts(stmts, vars, seq_rooms, joined, infos);
            seq_ops_action(rest, vars, seq_rooms, joined, infos);
        }
        Action::Choose(xs) => xs
            .iter()
            .for_each(|x| seq_ops_action(x, vars, seq_rooms, joined, infos)),
        Action::If { then, els, .. } => {
            seq_ops_action(then, vars, seq_rooms, joined, infos);
            seq_ops_action(els, vars, seq_rooms, joined, infos);
        }
        Action::ForEach { plan, body } => {
            bind_iter_plan(plan, infos);
            seq_ops_action(body, vars, seq_rooms, joined, infos);
        }
        Action::Generate(Generated::Intermediate | Generated::Incomplete { .. }) => {}
        Action::Generate(Generated::Complete { judge, .. }) => {
            seq_ops_judge(judge, vars, seq_rooms, joined, infos);
        }
    }
}

fn seq_ops_judge(
    j: &Judge,
    vars: &HashMap<VarId, ValInfo>,
    seq_rooms: &mut SeqRooms,
    joined: u32,
    infos: &mut HashMap<TempId, ValInfo>,
) {
    match j {
        Judge::Constraint { check, .. } => seq_ops_judge(check, vars, seq_rooms, joined, infos),
        Judge::Keep | Judge::Prune | Judge::Raise(_) => {}
        Judge::Do(stmts, rest) => {
            seq_ops_stmts(stmts, vars, seq_rooms, joined, infos);
            seq_ops_judge(rest, vars, seq_rooms, joined, infos);
        }
        Judge::If { then, els, .. } => {
            seq_ops_judge(then, vars, seq_rooms, joined, infos);
            seq_ops_judge(els, vars, seq_rooms, joined, infos);
        }
    }
}

fn seq_ops_block(
    b: &Block,
    vars: &HashMap<VarId, ValInfo>,
    seq_rooms: &mut SeqRooms,
    joined: u32,
    infos: &mut HashMap<TempId, ValInfo>,
) -> ValInfo {
    seq_ops_stmts(&b.stmts, vars, seq_rooms, joined, infos);
    match &b.end {
        End::Yield(v) => val_info(v, infos),
        End::Raise(_) => ValInfo::Bottom,
        End::If { then, els, .. } => {
            let a = seq_ops_block(then, vars, seq_rooms, joined, infos);
            let c = seq_ops_block(els, vars, seq_rooms, joined, infos);
            a.join(&c)
        }
    }
}

fn seq_ops_stmts(
    stmts: &[Stmt],
    vars: &HashMap<VarId, ValInfo>,
    seq_rooms: &mut SeqRooms,
    joined: u32,
    infos: &mut HashMap<TempId, ValInfo>,
) {
    for s in stmts {
        match s {
            Stmt::Let { dst, sort, def } => match def {
                Def::Expr(expr) => {
                    let info = match expr {
                        CoreExpr::ReadVar(var) | CoreExpr::ReadPrime(var) => {
                            vars.get(var).cloned().unwrap_or(ValInfo::Unknown)
                        }
                        CoreExpr::Val(v) | CoreExpr::Convert { value: v, .. } => val_info(v, infos),
                        CoreExpr::MakeSeq(vs) => {
                            let elem_infos: Vec<ValInfo> =
                                vs.iter().map(|v| val_info(v, infos)).collect();
                            let len = u32::try_from(vs.len()).unwrap_or(u32::MAX);
                            if matches!(sort, Sort::Seq(_)) {
                                seq_rooms.reserve(sort, len);
                                let joined_elem = elem_infos
                                    .into_iter()
                                    .fold(ValInfo::Bottom, |acc, x| acc.join(&x));
                                ValInfo::Seq {
                                    max_len: Some(len),
                                    elem: Box::new(joined_elem),
                                }
                            } else {
                                ValInfo::Tuple(elem_infos)
                            }
                        }
                        CoreExpr::MakeRecord(fs) => ValInfo::Record(
                            fs.iter()
                                .map(|(n, v)| (n.clone(), val_info(v, infos)))
                                .collect(),
                        ),
                        CoreExpr::Unary(CoreUnOp::Tail, v) => {
                            let vinfo = val_info(v, infos);
                            match vinfo {
                                ValInfo::Tuple(xs) => {
                                    let len = u32::try_from(xs.len().saturating_sub(1))
                                        .unwrap_or(u32::MAX);
                                    seq_rooms.reserve(sort, len);
                                    let joined_elem = xs
                                        .into_iter()
                                        .skip(1)
                                        .fold(ValInfo::Bottom, |acc, x| acc.join(&x));
                                    ValInfo::Seq {
                                        max_len: Some(len),
                                        elem: Box::new(joined_elem),
                                    }
                                }
                                ValInfo::Seq { max_len, elem } => {
                                    let len = max_len.map(|n| n.saturating_sub(1));
                                    if let Some(n) = len {
                                        seq_rooms.reserve(sort, n);
                                    }
                                    ValInfo::Seq { max_len: len, elem }
                                }
                                ValInfo::Bottom => ValInfo::Seq {
                                    max_len: Some(0),
                                    elem: Box::new(ValInfo::Bottom),
                                },
                                ValInfo::Unknown
                                | ValInfo::Bool
                                | ValInfo::Int { .. }
                                | ValInfo::Atom(_)
                                | ValInfo::Record(_)
                                | ValInfo::Set(_)
                                | ValInfo::Fun(_) => ValInfo::Seq {
                                    max_len: None,
                                    elem: Box::new(ValInfo::Unknown),
                                },
                            }
                        }
                        CoreExpr::Unary(CoreUnOp::Head, v) => match val_info(v, infos) {
                            ValInfo::Tuple(xs) if !xs.is_empty() => xs[0].clone(),
                            ValInfo::Seq { elem, .. } => *elem,
                            ValInfo::Bottom => ValInfo::Bottom,
                            ValInfo::Unknown
                            | ValInfo::Bool
                            | ValInfo::Int { .. }
                            | ValInfo::Atom(_)
                            | ValInfo::Tuple(_)
                            | ValInfo::Record(_)
                            | ValInfo::Set(_)
                            | ValInfo::Fun(_) => ValInfo::Unknown,
                        },
                        CoreExpr::Unary(CoreUnOp::Len, v) => match val_info(v, infos) {
                            ValInfo::Tuple(xs) => {
                                let n = i64::try_from(xs.len()).unwrap_or(i64::MAX);
                                ValInfo::Int { min: n, max: n }
                            }
                            ValInfo::Seq {
                                max_len: Some(m), ..
                            } => ValInfo::Int {
                                min: 0,
                                max: i64::from(m),
                            },
                            ValInfo::Bottom => ValInfo::Int { min: 0, max: 0 },
                            ValInfo::Unknown
                            | ValInfo::Bool
                            | ValInfo::Int { .. }
                            | ValInfo::Atom(_)
                            | ValInfo::Seq { max_len: None, .. }
                            | ValInfo::Record(_)
                            | ValInfo::Set(_)
                            | ValInfo::Fun(_) => ValInfo::Unknown,
                        },
                        CoreExpr::Unary(CoreUnOp::Not, _) => ValInfo::Bool,
                        CoreExpr::Unary(CoreUnOp::Neg, x) => match val_info(x, infos) {
                            ValInfo::Int { min, max } => {
                                match (max.checked_neg(), min.checked_neg()) {
                                    (Some(lo), Some(hi)) => ValInfo::Int { min: lo, max: hi },
                                    _ => ValInfo::Unknown,
                                }
                            }
                            ValInfo::Bottom => ValInfo::Bottom,
                            ValInfo::Unknown
                            | ValInfo::Bool
                            | ValInfo::Atom(_)
                            | ValInfo::Seq { .. }
                            | ValInfo::Tuple(_)
                            | ValInfo::Record(_)
                            | ValInfo::Set(_)
                            | ValInfo::Fun(_) => ValInfo::Unknown,
                        },
                        CoreExpr::Unary(
                            CoreUnOp::BitNot | CoreUnOp::Card | CoreUnOp::Domain,
                            _,
                        ) => ValInfo::Unknown,
                        CoreExpr::Except { base, key, value } => {
                            let binfo = val_info(base, infos);
                            let vinfo = val_info(value, infos);
                            match binfo {
                                ValInfo::Seq { max_len, elem } => ValInfo::Seq {
                                    max_len,
                                    elem: Box::new(elem.join(&vinfo)),
                                },
                                ValInfo::Tuple(mut xs) => {
                                    if let CoreVal::Static(c) = key
                                        && let Node::Int(i) = c.node()
                                        && i >= 1
                                        && (i as usize) <= xs.len()
                                    {
                                        xs[i as usize - 1] = vinfo;
                                    } else {
                                        for x in &mut xs {
                                            *x = x.join(&vinfo);
                                        }
                                    }
                                    ValInfo::Tuple(xs)
                                }
                                ValInfo::Record(mut fs) => {
                                    if let CoreVal::Static(c) = key
                                        && let Node::Str(n) = c.node()
                                    {
                                        if let Some(slot) = fs.get_mut(n.as_str()) {
                                            *slot = vinfo;
                                        }
                                    } else {
                                        for f in fs.values_mut() {
                                            *f = f.join(&vinfo);
                                        }
                                    }
                                    ValInfo::Record(fs)
                                }
                                ValInfo::Fun(r) => ValInfo::Fun(Box::new(r.join(&vinfo))),
                                ValInfo::Bottom
                                | ValInfo::Unknown
                                | ValInfo::Bool
                                | ValInfo::Int { .. }
                                | ValInfo::Atom(_)
                                | ValInfo::Set(_) => ValInfo::Unknown,
                            }
                        }
                        CoreExpr::Insert { base, value, .. } => {
                            let vinfo = val_info(value, infos);
                            match val_info(base, infos) {
                                ValInfo::Bottom => ValInfo::Fun(Box::new(vinfo)),
                                ValInfo::Fun(r) => ValInfo::Fun(Box::new(r.join(&vinfo))),
                                ValInfo::Tuple(xs) => {
                                    let r =
                                        xs.into_iter().fold(ValInfo::Bottom, |acc, x| acc.join(&x));
                                    ValInfo::Fun(Box::new(r.join(&vinfo)))
                                }
                                ValInfo::Seq { elem, .. } => {
                                    ValInfo::Fun(Box::new(elem.join(&vinfo)))
                                }
                                ValInfo::Unknown
                                | ValInfo::Bool
                                | ValInfo::Int { .. }
                                | ValInfo::Atom(_)
                                | ValInfo::Record(_)
                                | ValInfo::Set(_) => ValInfo::Unknown,
                            }
                        }
                        CoreExpr::Select {
                            then_val, else_val, ..
                        } => val_info(then_val, infos).join(&val_info(else_val, infos)),
                        CoreExpr::First(set) => val_info(set, infos).set_elem(),
                        CoreExpr::Binary(CoreBinOp::Apply, f, k) => match val_info(f, infos) {
                            ValInfo::Fun(r) => *r,
                            ValInfo::Seq { elem, .. } => *elem,
                            ValInfo::Tuple(xs) => {
                                if let CoreVal::Static(c) = k
                                    && let Node::Int(i) = c.node()
                                    && i >= 1
                                    && (i as usize) <= xs.len()
                                {
                                    xs[i as usize - 1].clone()
                                } else {
                                    xs.into_iter().fold(ValInfo::Bottom, |acc, x| acc.join(&x))
                                }
                            }
                            ValInfo::Record(fs) => {
                                if let CoreVal::Static(c) = k
                                    && let Node::Str(n) = c.node()
                                {
                                    fs.get(n.as_str()).cloned().unwrap_or(ValInfo::Unknown)
                                } else {
                                    fs.into_values()
                                        .fold(ValInfo::Bottom, |acc, x| acc.join(&x))
                                }
                            }
                            ValInfo::Bottom
                            | ValInfo::Unknown
                            | ValInfo::Bool
                            | ValInfo::Int { .. }
                            | ValInfo::Atom(_)
                            | ValInfo::Set(_) => ValInfo::Unknown,
                        },
                        CoreExpr::Binary(CoreBinOp::Append, x, y) => {
                            let xinfo = val_info(x, infos);
                            let yinfo = val_info(y, infos);
                            let cap_limit = joined
                                .max(seq_rooms.layout_cap(sort))
                                .max(seq_rooms.get(sort));
                            let bound = xinfo.seq_len().map(|n| n.saturating_add(1));
                            let reserve = bound.map_or(cap_limit, |b| b.min(cap_limit));
                            seq_rooms.reserve(sort, reserve);
                            ValInfo::Seq {
                                max_len: bound.map(|b| b.min(cap_limit)),
                                elem: Box::new(xinfo.seq_elem().join(&yinfo)),
                            }
                        }
                        CoreExpr::Binary(CoreBinOp::Concat, x, y) => {
                            let xinfo = val_info(x, infos);
                            let yinfo = val_info(y, infos);
                            let cap_limit = joined
                                .max(seq_rooms.layout_cap(sort))
                                .max(seq_rooms.get(sort));
                            let bound = xinfo
                                .seq_len()
                                .zip(yinfo.seq_len())
                                .map(|(a, b)| a.saturating_add(b));
                            let reserve = bound.map_or(cap_limit, |b| b.min(cap_limit));
                            seq_rooms.reserve(sort, reserve);
                            ValInfo::Seq {
                                max_len: bound.map(|b| b.min(cap_limit)),
                                elem: Box::new(xinfo.seq_elem().join(&yinfo.seq_elem())),
                            }
                        }
                        CoreExpr::Binary(CoreBinOp::Range, lo, hi) => {
                            match (val_info(lo, infos), val_info(hi, infos)) {
                                (
                                    ValInfo::Int { min: lo_min, .. },
                                    ValInfo::Int { max: hi_max, .. },
                                ) => {
                                    if lo_min <= hi_max {
                                        ValInfo::Set(Box::new(ValInfo::Int {
                                            min: lo_min,
                                            max: hi_max,
                                        }))
                                    } else {
                                        ValInfo::Set(Box::new(ValInfo::Bottom))
                                    }
                                }
                                _ => ValInfo::Set(Box::new(ValInfo::Unknown)),
                            }
                        }
                        CoreExpr::Binary(
                            CoreBinOp::Eq
                            | CoreBinOp::Ne
                            | CoreBinOp::Lt
                            | CoreBinOp::Le
                            | CoreBinOp::Gt
                            | CoreBinOp::Ge
                            | CoreBinOp::In
                            | CoreBinOp::SubsetEq
                            | CoreBinOp::And
                            | CoreBinOp::Or,
                            _,
                            _,
                        ) => ValInfo::Bool,
                        CoreExpr::Binary(CoreBinOp::Add, x, y) => {
                            match (val_info(x, infos), val_info(y, infos)) {
                                (
                                    ValInfo::Int { min: a0, max: a1 },
                                    ValInfo::Int { min: b0, max: b1 },
                                ) => match (a0.checked_add(b0), a1.checked_add(b1)) {
                                    (Some(min), Some(max)) => ValInfo::Int { min, max },
                                    _ => ValInfo::Unknown,
                                },
                                (ValInfo::Bottom, _) | (_, ValInfo::Bottom) => ValInfo::Bottom,
                                _ => ValInfo::Unknown,
                            }
                        }
                        CoreExpr::Binary(CoreBinOp::Sub, x, y) => {
                            match (val_info(x, infos), val_info(y, infos)) {
                                (
                                    ValInfo::Int { min: a0, max: a1 },
                                    ValInfo::Int { min: b0, max: b1 },
                                ) => match (a0.checked_sub(b1), a1.checked_sub(b0)) {
                                    (Some(min), Some(max)) => ValInfo::Int { min, max },
                                    _ => ValInfo::Unknown,
                                },
                                (ValInfo::Bottom, _) | (_, ValInfo::Bottom) => ValInfo::Bottom,
                                _ => ValInfo::Unknown,
                            }
                        }
                        CoreExpr::Binary(CoreBinOp::Mul, x, y) => {
                            match (val_info(x, infos), val_info(y, infos)) {
                                (
                                    ValInfo::Int { min: a0, max: a1 },
                                    ValInfo::Int { min: b0, max: b1 },
                                ) => {
                                    let corners = [
                                        a0.checked_mul(b0),
                                        a0.checked_mul(b1),
                                        a1.checked_mul(b0),
                                        a1.checked_mul(b1),
                                    ];
                                    match corners.into_iter().collect::<Option<Vec<_>>>() {
                                        Some(ps) => ValInfo::Int {
                                            min: *ps.iter().min().expect("4 corners"),
                                            max: *ps.iter().max().expect("4 corners"),
                                        },
                                        None => ValInfo::Unknown,
                                    }
                                }
                                (ValInfo::Bottom, _) | (_, ValInfo::Bottom) => ValInfo::Bottom,
                                _ => ValInfo::Unknown,
                            }
                        }
                        CoreExpr::Binary(CoreBinOp::Mod, x, y) => {
                            match (val_info(x, infos), val_info(y, infos)) {
                                (ValInfo::Int { .. }, ValInfo::Int { min: b0, max: b1 })
                                    if b0 > 0 =>
                                {
                                    ValInfo::Int {
                                        min: 0,
                                        max: b1 - 1,
                                    }
                                }
                                (ValInfo::Bottom, _) | (_, ValInfo::Bottom) => ValInfo::Bottom,
                                _ => ValInfo::Unknown,
                            }
                        }
                        CoreExpr::Binary(
                            CoreBinOp::Bit(_) | CoreBinOp::Div | CoreBinOp::Pow,
                            _,
                            _,
                        ) => ValInfo::Unknown,
                        CoreExpr::Set(set) => match &set.source {
                            SetSource::Listed(xs) => {
                                let elem = xs
                                    .iter()
                                    .fold(ValInfo::Bottom, |acc, x| acc.join(&val_info(x, infos)));
                                ValInfo::Set(Box::new(elem))
                            }
                            SetSource::Combine(op, x, y) => {
                                let xe = val_info(x, infos).set_elem();
                                let elem = match op {
                                    crate::pipeline::core_ir::SetOp::Union => {
                                        xe.join(&val_info(y, infos).set_elem())
                                    }
                                    crate::pipeline::core_ir::SetOp::Intersect
                                    | crate::pipeline::core_ir::SetOp::Difference => xe,
                                };
                                ValInfo::Set(Box::new(elem))
                            }
                            SetSource::Flatten(v) => {
                                ValInfo::Set(Box::new(val_info(v, infos).set_elem().set_elem()))
                            }
                            SetSource::Power(v) => ValInfo::Set(Box::new(val_info(v, infos))),
                            SetSource::Image { graph, .. } => {
                                let elem = graph.iter().fold(ValInfo::Bottom, |acc, (_, y)| {
                                    acc.join(&val_info(&CoreVal::Static(y.clone()), infos))
                                });
                                ValInfo::Set(Box::new(elem))
                            }
                            SetSource::Comprehension { kind, plan, body } => {
                                bind_iter_plan(plan, infos);
                                let body_info = seq_ops_block(body, vars, seq_rooms, joined, infos);
                                let elem = match kind {
                                    Collect::Filter => {
                                        if let [b] = plan.bounds.as_slice() {
                                            infos.get(&b.elem).cloned().unwrap_or(ValInfo::Unknown)
                                        } else {
                                            ValInfo::Unknown
                                        }
                                    }
                                    Collect::Map => body_info,
                                };
                                ValInfo::Set(Box::new(elem))
                            }
                        },
                        CoreExpr::Arena { .. } => ValInfo::Unknown,
                    };
                    seq_rooms.widen_from_info(sort, &info);
                    infos.insert(*dst, info);
                }
                Def::ReadRegister { .. } => {
                    seq_rooms.widen_from_info(sort, &ValInfo::Unknown);
                    infos.insert(*dst, ValInfo::Unknown);
                }
            },
            Stmt::If {
                join,
                sort,
                then,
                els,
                ..
            } => {
                let a = seq_ops_block(then, vars, seq_rooms, joined, infos);
                let c = seq_ops_block(els, vars, seq_rooms, joined, infos);
                let out = a.join(&c);
                seq_rooms.widen_from_info(sort, &out);
                infos.insert(*join, out);
            }
            Stmt::Fold { acc, plan, body } => match plan {
                FoldPlan::Quantifier { plan, .. } => {
                    bind_iter_plan(plan, infos);
                    seq_ops_block(body, vars, seq_rooms, joined, infos);
                }
                FoldPlan::Value {
                    seed, sort, source, ..
                } => {
                    if let FoldSource::Members(plan) = source {
                        bind_iter_plan(plan, infos);
                    }
                    let seed_info = val_info(seed, infos);
                    if matches!(sort, Sort::Seq(_)) {
                        // inside a fold, the accumulator grows across iterations so its length is
                        // unknown; iterate until element bounds reach a fixpoint, or widen to
                        // Unknown and walk the body once more so body temporaries are widened too
                        let mut acc_elem = seed_info.seq_elem();
                        let mut converged = false;
                        for _ in 0..2 {
                            infos.insert(
                                *acc,
                                ValInfo::Seq {
                                    max_len: None,
                                    elem: Box::new(acc_elem.clone()),
                                },
                            );
                            let body_info = seq_ops_block(body, vars, seq_rooms, joined, infos);
                            let next_elem = acc_elem.join(&body_info.seq_elem());
                            if next_elem == acc_elem {
                                converged = true;
                                break;
                            }
                            acc_elem = next_elem;
                        }
                        if !converged {
                            acc_elem = ValInfo::Unknown;
                            infos.insert(
                                *acc,
                                ValInfo::Seq {
                                    max_len: None,
                                    elem: Box::new(ValInfo::Unknown),
                                },
                            );
                            seq_ops_block(body, vars, seq_rooms, joined, infos);
                        }
                        let cap_limit = joined
                            .max(seq_rooms.layout_cap(sort))
                            .max(seq_rooms.get(sort));
                        seq_rooms.reserve(sort, cap_limit);
                        let out = ValInfo::Seq {
                            max_len: None,
                            elem: Box::new(acc_elem),
                        };
                        seq_rooms.widen_from_info(sort, &out);
                        infos.insert(*acc, out);
                    } else {
                        let mut acc_info = seed_info;
                        let mut converged = false;
                        for _ in 0..2 {
                            infos.insert(*acc, acc_info.clone());
                            let body_info = seq_ops_block(body, vars, seq_rooms, joined, infos);
                            let next = acc_info.join(&body_info);
                            if next == acc_info {
                                converged = true;
                                break;
                            }
                            acc_info = next;
                        }
                        if !converged {
                            acc_info = ValInfo::Unknown;
                            infos.insert(*acc, ValInfo::Unknown);
                            seq_ops_block(body, vars, seq_rooms, joined, infos);
                        }
                        seq_rooms.widen_from_info(sort, &acc_info);
                        infos.insert(*acc, acc_info);
                    }
                }
            },
            Stmt::Witness { dst, search } => {
                seq_ops_action(&search.body, vars, seq_rooms, joined, infos);
                infos.insert(*dst, ValInfo::Unknown);
            }
            Stmt::Check { .. } | Stmt::Effect { .. } => {}
        }
    }
}

fn check_universe(len: usize) -> Result<(), DeclineReason> {
    if len <= MAX_UNIVERSE {
        Ok(())
    } else {
        Err(unsupported(format!(
            "a function over more than {MAX_UNIVERSE} values of one kind"
        )))
    }
}

/// The kind of a scalar a set or function domain holds
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Bool,
    Int,
    Str,
    Model,
    Symbol,
}

impl Kind {
    /// The kind of a scalar sort
    pub fn of(sort: &Sort) -> Option<Kind> {
        match sort {
            Sort::Bool => Some(Kind::Bool),
            Sort::Int => Some(Kind::Int),
            Sort::Str => Some(Kind::Str),
            Sort::Model => Some(Kind::Model),
            Sort::Symbol
            | Sort::Bottom
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Variants(_)
            | Sort::Record(_)
            | Sort::Function { .. }
            | Sort::Dynamic => None,
        }
    }

    /// The kind of a scalar value
    pub fn of_value(v: &CanonValue) -> Option<Kind> {
        match v.node() {
            Node::Bool(_) => Some(Kind::Bool),
            Node::Int(_) => Some(Kind::Int),
            Node::Str(_) => Some(Kind::Str),
            Node::Model(_) => Some(Kind::Model),
            Node::Set(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => None,
        }
    }
}

/// The universe the keys of a function register index
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Keys {
    /// Every scalar of one kind the model names, or for integers only those some function has
    /// for a key: a set of integers lists its members, so no mask of one spans the kind
    Scalar(Kind),
    /// The compound values of one sort some function has for a key, by their place among
    /// [`Universes`]' lists
    Compound(usize),
}

/// The compound values of one sort that a layout, a constant or a constructor gives some
/// function for a key, in TLC's order. No register holds a function on any other key of the
/// sort, so a value that is none of them is in no function's domain
struct Compounds {
    sort: Sort,
    keys: Vec<CanonValue>,
}

/// Whether a register may hold a function on tuples, records, sets or functions
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompoundKeys {
    /// By their place among the ones the model gives some function
    Indexed,
    /// On a GPU, where no test runs a search over them
    Refused,
}

/// The values of each scalar kind the model names, in TLC's order, and the longest sequence
/// a register holds
pub struct Universes {
    pub(super) seed: Option<std::cell::RefCell<super::arena::Seed>>,
    rooms: SetRooms,
    seq_rooms: SeqRooms,
    packed_seqs: Vec<SeqPack>,
    seq_packs: HashMap<Sort, PackId>,
    bools: Vec<CanonValue>,
    ints: Vec<CanonValue>,
    int_keys: Vec<CanonValue>,
    strs: Vec<CanonValue>,
    models: Vec<CanonValue>,
    symbols: Vec<CanonValue>,
    compounds: Vec<Compounds>,
    /// The universes sets are held as bits over, each after those its members' forms name
    listed: Vec<Universe>,
    /// The longest sequence whose `DOMAIN` the model takes
    domain_seq_cap: u32,
    /// The forms compared by functions of their own
    pub(super) compared: Compared,
}

impl Universes {
    /// The scalars a represented set or function can hold: every string, model value and
    /// part of a compound constant in `model`, every integer in a key position (a set member,
    /// a membership test, a function key), and a layout's finite domains; with the positions
    /// `1..cap` of a sequence whose domain the model takes
    pub fn collect(
        program: &CoreProgram,
        layout: &LayoutPlan,
        tree: &Tree,
        names: &[String],
        compound: CompoundKeys,
        symmetry: Option<&Group>,
        registers: &Registers,
    ) -> Result<Self, DeclineReason> {
        let mut seen: Vec<CanonValue> = Vec::new();
        // a permutation may move a value the layout holds to one the model never names
        seen.extend(symmetry.into_iter().flat_map(Group::atoms).cloned());
        let mut fields = std::collections::BTreeSet::new();
        let mut rooms = SetRooms::default();
        let mut seq_rooms = SeqRooms::default();
        let mut set_members = Vec::new();
        let mut fun_keys = Vec::new();
        for var in layout
            .schema
            .vars
            .iter()
            .chain(layout.view.iter().flat_map(|v| &v.vars))
        {
            // a value a layout lists (an enumeration's members, a bitset's universe, a
            // function's keys) may hold sequences and sets the runtime must also represent
            repr_values(&var.repr, &mut |v| {
                scalars(v, &mut seen, &mut fields);
                rooms.constant(v);
                seq_rooms.constant(v);
                function_keys(v, &mut fun_keys);
            });
            repr_keys(&var.repr, &mut fun_keys);
            rooms.layout(&var.sort, &var.repr);
            seq_rooms.layout(&var.sort, &var.repr);
            stored_parts(&var.sort, &var.repr, &mut |sort, part| {
                if let Stored::Value(v) = part {
                    held_parts(sort, v, &mut |sort, v| {
                        if let (Sort::Set(elem), Node::Set(xs)) = (sort, v.node()) {
                            set_members.extend(xs.iter().map(|x| ((**elem).clone(), x.clone())));
                        }
                    });
                }
            });
        }
        let mut domain_seq_sorts: Vec<Sort> = Vec::new();
        let mut computes_whole = false;
        let mut static_sorts = Vec::new();
        let mut constant_functions = Vec::new();
        let mut constants = Vec::new();
        visit_program(program, &mut |seen_now| match seen_now {
            Seen::Val(v, keyish) => {
                if let CoreVal::Static(c) = v {
                    let sort = sorts::of_value(c);
                    if !variant_names(&sort).is_empty() {
                        static_sorts.push(sort.clone());
                    }
                    constant_functions.push(sort);
                    constants.push(c.clone());
                    rooms.constant(c);
                    seq_rooms.constant(c);
                    function_keys(c, &mut fun_keys);
                    // a bare integer elsewhere (a bound, an addend) is no member of any set
                    if keyish || !matches!(c.node(), Node::Int(_)) {
                        scalars(c, &mut seen, &mut fields);
                    }
                }
            }
            Seen::Key(c) => {
                rooms.constant(c);
                seq_rooms.constant(c);
                scalars(c, &mut seen, &mut fields);
                function_keys(c, &mut fun_keys);
                fun_keys.push(c.clone());
            }
            Seen::Producer(sort, n) => rooms.reserve(sort, n),
            Seen::Coerce(v, target) => {
                rooms.flow(&sorts::of(v), target);
                seq_rooms.flow(&sorts::of(v), target);
                if let CoreVal::Static(c) = v {
                    seq_rooms.constant_as(target, c);
                }
            }
            Seen::Let(_, sort, expr) => match expr {
                CoreExpr::Val(v) | CoreExpr::Convert { value: v, .. } => {
                    rooms.flow(&sorts::of(v), sort);
                    seq_rooms.flow(&sorts::of(v), sort);
                    if let CoreVal::Static(c) = v {
                        seq_rooms.constant_as(sort, c);
                    }
                }
                CoreExpr::Select {
                    then_val, else_val, ..
                } => {
                    rooms.flow(&sorts::of(then_val), sort);
                    rooms.flow(&sorts::of(else_val), sort);
                    seq_rooms.flow(&sorts::of(then_val), sort);
                    seq_rooms.flow(&sorts::of(else_val), sort);
                    for v in [then_val, else_val] {
                        if let CoreVal::Static(c) = v {
                            seq_rooms.constant_as(sort, c);
                        }
                    }
                }
                CoreExpr::First(v) => {
                    rooms.reserve(&sorts::of(v), 1);
                    let elem = sorts::elem(&sorts::of(v));
                    rooms.flow(&elem, sort);
                    seq_rooms.flow(&elem, sort);
                }
                CoreExpr::Set(s) => match &s.source {
                    SetSource::Power(v) => {
                        rooms.reserve(&sorts::of(v), 1);
                        if let Sort::Set(elem) = sort {
                            seq_rooms.flow(&sorts::of(v), elem);
                        }
                    }
                    SetSource::Flatten(v) => {
                        let elem = sorts::elem(&sorts::of(v));
                        rooms.reserve(&elem, 1);
                        rooms.flow(&elem, sort);
                        seq_rooms.flow(&elem, sort);
                    }
                    SetSource::Combine(_, x, y) => {
                        rooms.flow(&sorts::of(x), sort);
                        rooms.flow(&sorts::of(y), sort);
                        seq_rooms.flow(&sorts::of(x), sort);
                        seq_rooms.flow(&sorts::of(y), sort);
                    }
                    SetSource::Listed(xs) => {
                        if let Sort::Set(elem) = sort {
                            for x in xs {
                                rooms.flow(&sorts::of(x), elem);
                                seq_rooms.flow(&sorts::of(x), elem);
                            }
                        }
                    }
                    SetSource::Image { graph, .. } => {
                        if let Sort::Set(elem) = sort {
                            for (_, y) in graph {
                                rooms.flow(&sorts::of_value(y), elem);
                                seq_rooms.flow(&sorts::of_value(y), elem);
                                seq_rooms.constant_as(elem, y);
                            }
                        }
                    }
                    SetSource::Comprehension { kind, plan, .. } => {
                        if let Sort::Set(elem) = sort
                            && *kind == Collect::Filter
                            && let [b] = plan.bounds.as_slice()
                            && let Domain::Set(s) = &b.domain
                        {
                            rooms.flow(&sorts::elem(&sorts::of(s)), elem);
                            seq_rooms.flow(&sorts::elem(&sorts::of(s)), elem);
                        }
                    }
                },
                CoreExpr::MakeSeq(vs) => {
                    if let Sort::Tuple(ts) = sort {
                        vs.iter().zip(ts).for_each(|(v, t)| {
                            rooms.flow(&sorts::of(v), t);
                            seq_rooms.flow(&sorts::of(v), t);
                        });
                    } else if let Sort::Seq(elem) = sort {
                        seq_rooms.reserve(sort, u32::try_from(vs.len()).unwrap_or(u32::MAX));
                        vs.iter().for_each(|v| {
                            rooms.flow(&sorts::of(v), elem);
                            seq_rooms.flow(&sorts::of(v), elem);
                        });
                    }
                }
                CoreExpr::MakeRecord(fs) => {
                    if let Sort::Record(gs) = sort {
                        for (n, v) in fs {
                            if let Some(t) = gs.get(n) {
                                rooms.flow(&sorts::of(v), t);
                                seq_rooms.flow(&sorts::of(v), t);
                            }
                        }
                    }
                }
                CoreExpr::Except { base, key, value } => {
                    rooms.flow(&sorts::of(base), sort);
                    seq_rooms.flow(&sorts::of(base), sort);
                    if let Sort::Function { range, .. } | Sort::Seq(range) = sort {
                        rooms.flow(&sorts::of(value), range);
                        seq_rooms.flow(&sorts::of(value), range);
                    } else if let Sort::Record(gs) = sort
                        && let CoreVal::Static(k) = key
                        && let Node::Str(n) = k.node()
                        && let Some(t) = gs.get(n.as_str())
                    {
                        rooms.flow(&sorts::of(value), t);
                        seq_rooms.flow(&sorts::of(value), t);
                    }
                }
                CoreExpr::Insert { base, value, .. } => {
                    rooms.flow(&sorts::of(base), sort);
                    seq_rooms.flow(&sorts::of(base), sort);
                    if let Sort::Function { range, .. } = sort {
                        rooms.flow(&sorts::of(value), range);
                        seq_rooms.flow(&sorts::of(value), range);
                    }
                }
                CoreExpr::Binary(CoreBinOp::Append, x, y) => {
                    rooms.flow(&sorts::of(x), sort);
                    seq_rooms.flow(&sorts::of(x), sort);
                    if let Sort::Seq(elem) = sort {
                        rooms.flow(&sorts::of(y), elem);
                        seq_rooms.flow(&sorts::of(y), elem);
                    }
                }
                CoreExpr::Binary(CoreBinOp::Concat, x, y) => {
                    rooms.flow(&sorts::of(x), sort);
                    rooms.flow(&sorts::of(y), sort);
                    seq_rooms.flow(&sorts::of(x), sort);
                    seq_rooms.flow(&sorts::of(y), sort);
                }
                CoreExpr::Binary(CoreBinOp::Apply, f, k) => match sorts::of(f) {
                    Sort::Seq(elem) | Sort::Function { range: elem, .. } => {
                        seq_rooms.flow(&elem, sort);
                    }
                    Sort::Tuple(xs) => {
                        xs.iter().for_each(|x| seq_rooms.flow(x, sort));
                    }
                    Sort::Record(fs) => {
                        if let CoreVal::Static(c) = k
                            && let Node::Str(n) = c.node()
                            && let Some(t) = fs.get(n.as_str())
                        {
                            seq_rooms.flow(t, sort);
                        } else {
                            fs.values().for_each(|t| seq_rooms.flow(t, sort));
                        }
                    }
                    Sort::Variants(rows) => {
                        for fs in &rows {
                            if let CoreVal::Static(c) = k
                                && let Node::Str(n) = c.node()
                            {
                                if let Some(t) = fs.get(n.as_str()) {
                                    seq_rooms.flow(t, sort);
                                }
                            } else {
                                fs.values().for_each(|t| seq_rooms.flow(t, sort));
                            }
                        }
                    }
                    Sort::Bottom
                    | Sort::Bool
                    | Sort::Int
                    | Sort::Str
                    | Sort::Symbol
                    | Sort::Model
                    | Sort::Set(_)
                    | Sort::Dynamic => {}
                },
                CoreExpr::Unary(CoreUnOp::Head, v) => {
                    let elem = sorts::apply(&sorts::of(v));
                    rooms.flow(&elem, sort);
                    seq_rooms.flow(&elem, sort);
                }
                CoreExpr::Unary(CoreUnOp::Tail, v) => {
                    rooms.flow(&sorts::of(v), sort);
                    seq_rooms.flow_tail(&sorts::of(v), sort);
                    if let CoreVal::Static(c) = v
                        && let Node::Seq(xs) = c.node()
                        && !xs.is_empty()
                    {
                        seq_rooms.reserve(sort, u32::try_from(xs.len() - 1).unwrap_or(u32::MAX));
                        for x in &xs[1..] {
                            seq_rooms.widen_elem_const(sort, x);
                        }
                    }
                }
                CoreExpr::Unary(CoreUnOp::Domain, v) => {
                    let s = sorts::of(v);
                    if matches!(s, Sort::Seq(_)) && !domain_seq_sorts.contains(&s) {
                        domain_seq_sorts.push(s);
                    }
                }
                CoreExpr::ReadVar(_)
                | CoreExpr::ReadPrime(_)
                | CoreExpr::Unary(..)
                | CoreExpr::Binary(..) => {}
                CoreExpr::Arena { .. } => computes_whole = true,
            },
            Seen::State(..) => {}
        });
        // DOMAIN lists every key a function of its sort may have in the form of that sort
        for sort in &program.temps {
            if let Sort::Function { dom, .. } = sort {
                for key in &fun_keys {
                    if sorts::join(dom, &sorts::of_value(key)) == **dom {
                        rooms.constant_as(dom, key);
                        seq_rooms.constant_as(dom, key);
                    }
                }
            }
        }
        let bounds = collect_bounds(program, layout, &mut seq_rooms, registers.joined);
        seq_rooms.propagate();
        let domain_seq_cap = domain_seq_sorts
            .iter()
            .map(|s| seq_rooms.get(s))
            .max()
            .unwrap_or(0);
        if !domain_seq_sorts.is_empty() {
            check_universe(domain_seq_cap as usize)?;
            seen.extend(
                (1..=domain_seq_cap).map(|i| tree.int(i32::try_from(i).unwrap_or(i32::MAX))),
            );
        }
        for name in program
            .temps
            .iter()
            .chain(
                layout
                    .schema
                    .vars
                    .iter()
                    .chain(layout.view.iter().flat_map(|v| &v.vars))
                    .map(|v| &v.sort),
            )
            .chain(&static_sorts)
            .flat_map(variant_names)
        {
            if let Some(n) = tree.names().get(name) {
                seen.push(
                    tree.str(n)
                        .map_err(|_| unsupported("unranked record key".into()))?,
                );
            }
        }
        let needs_arena = layout
            .schema
            .vars
            .iter()
            .any(|v| sorts::has_dynamic(&v.sort))
            || layout.schema.uses_intern
            || layout.view.as_ref().is_some_and(|v| v.uses_intern)
            || computes_whole
            || program.temps.iter().any(sorts::has_dynamic);
        // resolved records can be compared as functions, whose keys use startup order
        if needs_arena {
            for key in fields {
                if let Some(n) = tree.names().get(&key) {
                    seen.push(
                        tree.str(n)
                            .map_err(|_| unsupported("unranked record key".into()))?,
                    );
                }
            }
        }
        let mut u = Universes {
            compared: Compared::default(),
            seed: needs_arena.then(|| std::cell::RefCell::new(super::arena::Seed::new(names))),
            bools: vec![tree.bool(false), tree.bool(true)],
            ints: Vec::new(),
            int_keys: canonical(
                fun_keys
                    .iter()
                    .filter(|v| Kind::of_value(v) == Some(Kind::Int))
                    .cloned()
                    .collect(),
                tree,
            )?,
            strs: Vec::new(),
            models: Vec::new(),
            symbols: Vec::new(),
            compounds: Vec::new(),
            listed: Vec::new(),
            rooms,
            seq_rooms,
            packed_seqs: Vec::new(),
            seq_packs: HashMap::new(),
            domain_seq_cap,
        };
        // each kind sorts apart, where TLC's order is total
        for k in [Kind::Int, Kind::Str, Kind::Model] {
            let xs = seen
                .iter()
                .filter(|v| Kind::of_value(v) == Some(k))
                .cloned()
                .collect();
            *u.values_mut(k) = canonical(xs, tree)?;
        }
        if layout
            .schema
            .vars
            .iter()
            .any(|v| sorts::contains(&v.sort, &Sort::Symbol))
        {
            // the register conversion keeps model ranks and offsets string ranks
            let symbols: Vec<_> = u.models.iter().chain(&u.strs).cloned().collect();
            if canonical(symbols.clone(), tree)? != symbols {
                return Err(unsupported("mixed symbols without a common order".into()));
            }
            index(symbols.len()).map_err(|_| unsupported("too many scalar symbols".into()))?;
            u.symbols = symbols;
        }
        let mut domains = Vec::new();
        for sort in program
            .temps
            .iter()
            .chain(
                layout
                    .schema
                    .vars
                    .iter()
                    .chain(layout.view.iter().flat_map(|v| &v.vars))
                    .map(|v| &v.sort),
            )
            .chain(&constant_functions)
        {
            compound_domains(sort, &mut domains);
        }
        match compound {
            CompoundKeys::Indexed => {}
            CompoundKeys::Refused => domains.clear(),
        }
        for sort in domains {
            if sorts::has_dynamic(&sort) {
                return Err(DeclineReason::IdentitySensitive {
                    op: None,
                    expr: None,
                    why: "a function on compound keys TLC may compare by receiver".into(),
                });
            }
            let keys = fun_keys
                .iter()
                .filter(|v| sorts::join(&sort, &sorts::of_value(v)) == sort)
                .cloned()
                .collect();
            let keys = canonical(keys, tree)?;
            u.compounds.push(Compounds { sort, keys });
        }
        // DOMAIN of a function or a variant record yields its whole domain, which a temporary of
        // the domain's set sort must hold even where a smaller listed set placed that sort
        for sort in &program.temps {
            match sort {
                Sort::Function { dom, .. } => {
                    if let Some(k) = u.keys_of(dom)
                        && u.keys(k).len() <= MAX_UNIVERSE
                    {
                        let n = u.keys(k).len() as u32;
                        u.rooms.reserve(&Sort::Set(dom.clone()), n);
                    }
                }
                Sort::Variants(rows) => {
                    let widest = rows.iter().map(|fields| fields.len()).max().unwrap_or(0);
                    let n = u32::try_from(widest).unwrap_or(u32::MAX);
                    u.rooms.reserve(&Sort::Set(Box::new(Sort::Str)), n);
                }
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Dynamic => {}
            }
        }
        if u.domain_seq_cap > 0 {
            u.rooms
                .reserve(&Sort::Set(Box::new(Sort::Int)), u.domain_seq_cap);
        }
        u.rooms.propagate();
        u.build_seq_packs(program, layout, &static_sorts, symmetry);
        // set membership tables do not require compound function keys
        constants.append(&mut fun_keys);
        u.list_sets(
            layout,
            constants,
            &set_members,
            registers.set_integers.as_ref(),
            bounds,
            tree,
        )?;
        Ok(u)
    }

    /// Assigns compact bit-packed representations to every eligible sequence sort
    fn build_seq_packs(
        &mut self,
        program: &CoreProgram,
        layout: &LayoutPlan,
        static_sorts: &[Sort],
        symmetry: Option<&Group>,
    ) {
        let mut all = Vec::new();
        for sort in program
            .temps
            .iter()
            .chain(
                layout
                    .schema
                    .vars
                    .iter()
                    .chain(layout.view.iter().flat_map(|v| &v.vars))
                    .map(|v| &v.sort),
            )
            .chain(static_sorts)
            .chain(self.seq_rooms.caps.iter().map(|(s, _)| s))
            .chain(self.seq_rooms.elem_bounds.iter().map(|(s, _)| s))
        {
            collection_sorts(sort, &mut all);
        }
        for sort in all {
            let Sort::Seq(ref elem) = sort else {
                continue;
            };
            let cap = self.seq_rooms.get(&sort);
            if cap == 0 {
                continue;
            }
            // keep sequences holding permutable model atoms unpacked so symmetry needs no change
            if symmetry.is_some() && holds_sym_sort(elem) {
                continue;
            }
            let Some(bounds) = self
                .seq_rooms
                .bounds(&sort)
                .cloned()
                .or_else(|| ElemBounds::default_for_sort(elem))
            else {
                continue;
            };
            let Some(pe) = bounds.build_packed(elem, self) else {
                continue;
            };
            let Some(pack) = SeqPack::new(cap, pe) else {
                continue;
            };
            let id = PackId(u32::try_from(self.packed_seqs.len()).unwrap_or(u32::MAX));
            self.packed_seqs.push(pack);
            self.seq_packs.insert(sort, id);
        }
    }

    /// Descriptor of the bit-packed sequence representation `id`
    pub fn seq_pack(&self, id: PackId) -> &SeqPack {
        &self.packed_seqs[id.0 as usize]
    }

    /// Capacity and storage form for a sequence of sort `sort`
    pub fn seq_spec_of(&self, sort: &Sort) -> SeqSpec {
        // a sequence of nothing holds no element, so its padding joins any other form
        if matches!(sort, Sort::Seq(elem) if **elem == Sort::Bottom) {
            return SeqSpec::unpacked(0);
        }
        let cap = self.seq_rooms.get(sort);
        match self.seq_packs.get(sort).copied() {
            Some(id) => SeqSpec::packed(cap, id),
            None => SeqSpec::unpacked(cap),
        }
    }

    /// Build one ordered universe per member sort, including compatible constants and every
    /// member, in `held`, of a set inside a value the layout lists
    fn list_sets(
        &mut self,
        layout: &LayoutPlan,
        constants: Vec<CanonValue>,
        held: &[(Sort, CanonValue)],
        integers: Option<&BTreeSet<i32>>,
        bounds: Vec<(Sort, ValInfo)>,
        tree: &Tree,
    ) -> Result<(), DeclineReason> {
        enum Domain {
            Known,
            Inferred,
        }
        let mut domains: Vec<(Sort, Vec<CanonValue>, Domain)> = Vec::new();
        layout.for_each_stored_bitset(&mut |elem, universe| {
            let atoms = Kind::of(elem).map(|k| k != Kind::Int && self.values(k).len() > 64);
            if !atoms.unwrap_or(true) || sorts::has_dynamic(elem) {
                return;
            }
            match domains.iter_mut().find(|(s, ..)| s == elem) {
                Some((_, held, _)) => held.extend_from_slice(universe),
                None => domains.push((elem.clone(), universe.to_vec(), Domain::Known)),
            }
        });
        // sets of integers are lists unless every integer any of them may hold is known
        let allow_ints = layout.view.is_none() && !layout.lists_integers();
        if let Some(ints) = integers.filter(|_| allow_ints) {
            let ints = ints.iter().map(|i| tree.int(*i));
            domains.push((Sort::Int, ints.collect(), Domain::Known));
        }
        for (elem, info) in bounds {
            if (elem == Sort::Int && !allow_ints)
                || domains.iter().any(|(s, ..)| s == &elem)
                || Kind::of(&elem)
                    .is_some_and(|k| k != Kind::Int && self.values(k).len() <= MAX_UNIVERSE)
            {
                continue;
            }
            if let Some(values) = info.finite(&elem, self, tree) {
                domains.push((elem, values, Domain::Inferred));
            }
        }
        if domains.is_empty() {
            return Ok(());
        }
        // a member's own sets are held over a universe of its form, so that one comes first
        domains.sort_by_key(|(s, ..)| depth(s));
        let mut parts = Vec::new();
        if domains.iter().any(|(s, ..)| Kind::of(s).is_none()) {
            constants.iter().for_each(|c| nested(c, &mut parts));
        }
        parts.sort_by_cached_key(|v| format!("{v:?}"));
        parts.dedup();
        let parts: Vec<_> = parts.into_iter().map(|v| (sorts::of_value(v), v)).collect();
        for (sort, mut values, domain) in domains {
            match Kind::of(&sort) {
                Some(Kind::Int) => values.extend_from_slice(&self.ints),
                Some(k) => values = self.values(k).to_vec(),
                None => values.extend(
                    (parts.iter())
                        .filter(|(s, _)| sorts::join(&sort, s) == sort)
                        .map(|(_, v)| (*v).clone())
                        .chain(
                            held.iter()
                                .filter(|(s, _)| *s == sort)
                                .map(|(_, v)| v.clone()),
                        ),
                ),
            }
            // An inferred product can contain incomparable values that never occur together.
            let values = match (domain, canonical(values, tree)) {
                (Domain::Inferred, Err(DeclineReason::IdentitySensitive { .. })) => continue,
                (_, result) => result?,
            };
            if values.is_empty() || values.len() > MAX_SET_BITS {
                continue;
            }
            let rep = Rep::of(&sort, self)?;
            let id = UniverseId(u32::try_from(self.listed.len()).unwrap_or(u32::MAX));
            let universe = Universe::new(id, sort, rep, values, self)
                .map_err(|e| unsupported(format!("a listed universe: {e}")))?;
            self.listed.extend(universe);
        }
        Ok(())
    }

    /// The universe `id` names
    pub fn universe(&self, id: UniverseId) -> &Universe {
        &self.listed[id.0 as usize]
    }

    /// Adds the tables of every listed universe to the module that reads them, and the handles
    /// of every atom and key where the module has an arena
    pub fn declare(&self, out: &mut warpspec_lir::build::ModuleBuilder) -> BuildResult<()> {
        self.listed.iter().try_for_each(|u| u.declare(out))?;
        let Some(seed) = &self.seed else {
            return Ok(());
        };
        seed.borrow().declare_enums(out)?;
        let scalars =
            [Kind::Bool, Kind::Int, Kind::Str, Kind::Model, Kind::Symbol].map(Keys::Scalar);
        for keys in (scalars.into_iter()).chain((0..self.compounds.len()).map(Keys::Compound)) {
            let Some(name) = self.handles(keys) else {
                continue;
            };
            let values = self.keys(keys);
            let ty = Ty::Array(Box::new(Ty::Int(Int::U32)), values.len() as u64);
            let handles = (values.iter())
                .map(|v| Ok(ConstVal::Int(self.handle(v)?.into())))
                .collect::<BuildResult<_>>()?;
            out.add_const(name, ty, ConstVal::Array(handles))?;
        }
        Ok(())
    }

    /// Whether this lowering has an arena and emits handle tables
    pub(super) fn has_arena(&self) -> bool {
        self.seed.is_some()
    }

    /// The table of the handles of the keys `keys`, or `None` where no arena or keys exist
    pub(super) fn handles(&self, keys: Keys) -> Option<String> {
        if self.seed.is_none() || self.keys(keys).is_empty() {
            return None;
        }
        Some(match keys {
            Keys::Scalar(k) => format!("whole_{k:?}").to_lowercase(),
            Keys::Compound(i) => format!("whole_{i}"),
        })
    }

    /// The id the arena knows the record field `name` by
    pub(super) fn field(&self, name: &str) -> BuildResult<u32> {
        self.seeded(|seed| seed.field(name))
    }

    /// Every member of every listed universe
    pub fn listed_values(&self) -> impl Iterator<Item = &CanonValue> {
        self.listed.iter().flat_map(Universe::values)
    }

    pub(super) fn handle(&self, value: &CanonValue) -> BuildResult<u32> {
        self.seeded(|seed| seed.value(value))
    }

    fn seeded(
        &self,
        id: impl FnOnce(&mut super::arena::Seed) -> warpspec_intern::Rt<u32>,
    ) -> BuildResult<u32> {
        let seed = (self.seed.as_ref())
            .ok_or_else(|| BuildError::InvalidLayout("handle without arena".into()))?;
        id(&mut seed.borrow_mut()).map_err(|e| BuildError::InvalidLayout(e.to_string()))
    }

    fn values_mut(&mut self, k: Kind) -> &mut Vec<CanonValue> {
        match k {
            Kind::Bool => &mut self.bools,
            Kind::Int => &mut self.ints,
            Kind::Str => &mut self.strs,
            Kind::Model => &mut self.models,
            Kind::Symbol => &mut self.symbols,
        }
    }

    /// The universe of kind `k`
    pub fn values(&self, k: Kind) -> &[CanonValue] {
        match k {
            Kind::Bool => &self.bools,
            Kind::Int => &self.ints,
            Kind::Str => &self.strs,
            Kind::Model => &self.models,
            Kind::Symbol => &self.symbols,
        }
    }

    /// The universe a function on keys of sort `dom` takes them from
    fn keys_of(&self, dom: &Sort) -> Option<Keys> {
        match Kind::of(dom) {
            Some(k) => Some(Keys::Scalar(k)),
            None => self
                .compounds
                .iter()
                .position(|c| c.sort == *dom)
                .map(Keys::Compound),
        }
    }

    /// The keys a function register over `k` has a slot for, in TLC's order
    pub fn keys(&self, k: Keys) -> &[CanonValue] {
        match k {
            Keys::Scalar(Kind::Int) => &self.int_keys,
            Keys::Scalar(k @ (Kind::Bool | Kind::Str | Kind::Model | Kind::Symbol)) => {
                self.values(k)
            }
            Keys::Compound(i) => &self.compounds[i].keys,
        }
    }

    /// The position of `v` among the keys of `k`, none for a value no function over them has
    /// in its domain
    pub fn key_index(&self, k: Keys, v: &CanonValue) -> Option<usize> {
        self.keys(k).iter().position(|x| x == v)
    }

    /// The compound keys of every function sort the model has
    pub fn compound_keys(&self) -> impl Iterator<Item = &CanonValue> {
        self.compounds.iter().flat_map(|c| &c.keys)
    }

    /// Whether TLC compares a value of sort `key` with the keys of `k`
    pub fn comparable_key(&self, k: Keys, key: &Sort) -> bool {
        match k {
            Keys::Scalar(Kind::Str | Kind::Model) if *key == Sort::Symbol => true,
            Keys::Scalar(k) => Kind::of(key) == Some(k),
            Keys::Compound(i) => !sorts::has_dynamic(&sorts::join(&self.compounds[i].sort, key)),
        }
    }

    /// The position of the scalar `v` in its kind's universe
    pub fn index(&self, v: &CanonValue) -> Option<usize> {
        let k = Kind::of_value(v)?;
        self.values(k).iter().position(|x| x == v)
    }
}

/// The integers among `xs`, in order
pub fn ints(xs: &[CanonValue]) -> Vec<i64> {
    xs.iter()
        .filter_map(|v| match v.node() {
            Node::Int(i) => Some(i64::from(i)),
            Node::Bool(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        })
        .collect()
}

/// Every compound sort a function of `sort`, or inside it, has keys of
fn compound_domains(sort: &Sort, out: &mut Vec<Sort>) {
    match sort {
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => {}
        Sort::Set(e) | Sort::Seq(e) => compound_domains(e, out),
        Sort::Tuple(xs) => xs.iter().for_each(|x| compound_domains(x, out)),
        Sort::Record(fs) => fs.values().for_each(|x| compound_domains(x, out)),
        Sort::Variants(rows) => rows
            .iter()
            .flat_map(|fs| fs.values())
            .for_each(|x| compound_domains(x, out)),
        Sort::Function { dom, range } => {
            // a key's own functions come first, since its form names their universe
            compound_domains(dom, out);
            compound_domains(range, out);
            if Kind::of(dom).is_none() && !matches!(**dom, Sort::Dynamic) && !out.contains(dom) {
                out.push((**dom).clone());
            }
        }
    }
}

/// Every key of a function inside the constant `v`
fn function_keys(v: &CanonValue, out: &mut Vec<CanonValue>) {
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => {}
        Node::Set(xs) | Node::Seq(xs) => xs.iter().for_each(|x| function_keys(x, out)),
        Node::Rec(fs) => fs.iter().for_each(|(_, x)| function_keys(x, out)),
        Node::Fun(kv) => {
            for (k, x) in kv {
                function_keys(k, out);
                function_keys(x, out);
                out.push(k.clone());
            }
        }
    }
}

/// Every value inside the constant `v`, itself included
fn nested<'v>(v: &'v CanonValue, out: &mut Vec<&'v CanonValue>) {
    out.push(v);
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => {}
        Node::Set(xs) | Node::Seq(xs) => xs.iter().for_each(|x| nested(x, out)),
        Node::Rec(fs) => fs.iter().for_each(|(_, x)| nested(x, out)),
        Node::Fun(kv) => kv.iter().for_each(|(k, x)| {
            nested(k, out);
            nested(x, out);
        }),
    }
}

/// How many sorts nest in `sort`
fn depth(sort: &Sort) -> usize {
    let below = match sort {
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => {
            return 0;
        }
        Sort::Set(e) | Sort::Seq(e) => depth(e),
        Sort::Tuple(xs) => xs.iter().map(depth).max().unwrap_or(0),
        Sort::Record(fs) => fs.values().map(depth).max().unwrap_or(0),
        Sort::Variants(rows) => (rows.iter())
            .flat_map(|fs| fs.values().map(depth))
            .max()
            .unwrap_or(0),
        Sort::Function { dom, range } => depth(dom).max(depth(range)),
    };
    below + 1
}

/// Every key a layout's functions may have
fn repr_keys(r: &VarRepr, out: &mut Vec<CanonValue>) {
    match r {
        VarRepr::Function { keys, range }
        | VarRepr::Map {
            universe: keys,
            range,
        } => {
            out.extend(keys.iter().cloned());
            repr_keys(range, out);
        }
        VarRepr::Tuple(xs) => xs.iter().for_each(|x| repr_keys(x, out)),
        VarRepr::Record(fs) => fs.iter().for_each(|(_, x)| repr_keys(x, out)),
        VarRepr::SparseSet { elem, .. } | VarRepr::Seq { elem, .. } => repr_keys(elem, out),
        VarRepr::Bool
        | VarRepr::Int { .. }
        | VarRepr::Enum { .. }
        | VarRepr::BitSet { .. }
        | VarRepr::Interned => {}
    }
}

/// `xs` merge sorted in TLC's order, declined at the first pair it cannot compare. The order is
/// partial until then, which the standard sorts may panic on
fn ordered(mut xs: Vec<CanonValue>, tree: &Tree) -> Result<Vec<CanonValue>, CheckError> {
    if xs.len() <= 1 {
        return Ok(xs);
    }
    let right = ordered(xs.split_off(xs.len() / 2), tree)?;
    let left = ordered(xs, tree)?;
    let mut out = Vec::with_capacity(left.len() + right.len());
    let (mut left, mut right) = (left.into_iter().peekable(), right.into_iter().peekable());
    while let (Some(a), Some(b)) = (left.peek(), right.peek()) {
        let next = match tree.cmp(a, b)? {
            Ordering::Less | Ordering::Equal => left.next(),
            Ordering::Greater => right.next(),
        };
        out.extend(next);
    }
    out.extend(left.chain(right));
    Ok(out)
}

/// Distinct values of one sort in TLC's order, strictly increasing so a position names one
/// value and a mask walk meets each member once; values TLC cannot order decline
fn canonical(xs: Vec<CanonValue>, tree: &Tree) -> Result<Vec<CanonValue>, DeclineReason> {
    let unordered = || DeclineReason::IdentitySensitive {
        op: None,
        expr: None,
        why: "values TLC cannot order against each other".into(),
    };
    // TLC orders model values of two types through no third value, so an untyped one between
    // them would leave the sort without a total order
    let types: std::collections::BTreeSet<char> = xs
        .iter()
        .filter_map(|v| match v.node() {
            Node::Model(m) => m.model_type(),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        })
        .collect();
    if types.len() > 1 {
        return Err(unordered());
    }
    let mut xs = ordered(xs, tree).map_err(|_| unordered())?;
    xs.dedup();
    for w in xs.windows(2) {
        if tree.cmp(&w[0], &w[1]).map_err(|_| unordered())? != Ordering::Less {
            return Err(unordered());
        }
    }
    Ok(xs)
}

/// The most members a register set listing them holds, by sort. All values of one sort share
/// a register form, including conditional arms and converted set-combine operands
#[derive(Default)]
struct SetRooms {
    caps: Vec<(Sort, u32)>,
    flows: Vec<(Sort, Sort)>,
}

impl SetRooms {
    fn get(&self, sort: &Sort) -> u32 {
        (self.caps.iter())
            .find(|(s, _)| s == sort)
            .map_or(0, |(_, n)| *n)
    }

    fn reserve(&mut self, sort: &Sort, cap: u32) {
        match self.caps.iter_mut().find(|(s, _)| s == sort) {
            Some((_, n)) => *n = (*n).max(cap),
            None => self.caps.push((sort.clone(), cap)),
        }
    }

    /// Records that a value of sort `from` is coerced into sort `to`, so any set sort inside
    /// `to` must reserve at least as much room as the corresponding set sort inside `from`
    fn flow(&mut self, from: &Sort, to: &Sort) {
        if from == to || matches!(from, Sort::Bottom) || matches!(to, Sort::Dynamic) {
            return;
        }
        match (from, to) {
            (Sort::Set(fe), Sort::Set(te)) => {
                let edge = (from.clone(), to.clone());
                if !self.flows.contains(&edge) {
                    self.flows.push(edge);
                }
                self.flow(fe, te);
            }
            (Sort::Seq(fe), Sort::Seq(te)) => self.flow(fe, te),
            (Sort::Tuple(xs), Sort::Tuple(ys)) if xs.len() == ys.len() => {
                xs.iter().zip(ys).for_each(|(x, y)| self.flow(x, y));
            }
            (Sort::Tuple(xs), Sort::Seq(te)) => {
                xs.iter().for_each(|x| self.flow(x, te));
            }
            (Sort::Seq(fe), Sort::Tuple(ys)) => {
                ys.iter().for_each(|y| self.flow(fe, y));
            }
            (Sort::Record(fs), Sort::Record(gs))
                if fs.len() == gs.len() && fs.keys().eq(gs.keys()) =>
            {
                fs.values()
                    .zip(gs.values())
                    .for_each(|(x, y)| self.flow(x, y));
            }
            (Sort::Record(fs), Sort::Variants(rows)) => {
                if let Some(gs) = rows
                    .iter()
                    .find(|gs| gs.len() == fs.len() && gs.keys().eq(fs.keys()))
                {
                    fs.values()
                        .zip(gs.values())
                        .for_each(|(x, y)| self.flow(x, y));
                }
            }
            (Sort::Variants(frows), Sort::Variants(trows)) => {
                for fs in frows {
                    if let Some(gs) = trows
                        .iter()
                        .find(|gs| gs.len() == fs.len() && gs.keys().eq(fs.keys()))
                    {
                        fs.values()
                            .zip(gs.values())
                            .for_each(|(x, y)| self.flow(x, y));
                    }
                }
            }
            (Sort::Tuple(xs), Sort::Function { range, .. }) => {
                xs.iter().for_each(|x| self.flow(x, range));
            }
            (Sort::Record(fs), Sort::Function { range, .. }) => {
                fs.values().for_each(|x| self.flow(x, range));
            }
            (Sort::Function { range: fr, .. }, Sort::Function { range: tr, .. }) => {
                self.flow(fr, tr);
            }
            (Sort::Function { range: fr, .. }, Sort::Tuple(ys)) => {
                ys.iter().for_each(|y| self.flow(fr, y));
            }
            (Sort::Function { range: fr, .. }, Sort::Seq(te)) => {
                self.flow(fr, te);
            }
            _ => {}
        }
    }

    /// Propagates capacities along every recorded coercion edge to a fixpoint
    fn propagate(&mut self) {
        let flows = self.flows.clone();
        loop {
            let mut changed = false;
            for (from, to) in &flows {
                let cap = self.get(from);
                if cap > self.get(to) {
                    self.reserve(to, cap);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn constant(&mut self, c: &CanonValue) {
        self.constant_as(&sorts::of_value(c), c);
    }

    fn constant_as(&mut self, sort: &Sort, c: &CanonValue) {
        held_parts(sort, c, &mut |sort, v| {
            if let (Sort::Set(_), Node::Set(xs)) = (sort, v.node()) {
                self.reserve(sort, u32::try_from(xs.len()).unwrap_or(u32::MAX));
            }
        });
    }

    fn layout(&mut self, s: &Sort, r: &VarRepr) {
        stored_parts(s, r, &mut |sort, part| match part {
            Stored::Value(v) => self.constant_as(sort, v),
            Stored::Members(cap) => self.reserve(sort, cap),
            Stored::Elements { .. } => {}
        });
    }
}

/// Calls `f` on `v`, held in the register form of `sort`, and on every part of it with the
/// sort whose form [`Rep::konst`] holds that part in. That is the sort at the part's place in
/// `sort`, which joins every value there and may be wider than the part's own
fn held_parts(sort: &Sort, v: &CanonValue, f: &mut dyn FnMut(&Sort, &CanonValue)) {
    f(sort, v);
    match (sort, v.node()) {
        (_, Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_)) => {}
        (Sort::Set(e), Node::Set(xs)) | (Sort::Seq(e), Node::Seq(xs)) => {
            xs.iter().for_each(|x| held_parts(e, x, f));
        }
        (Sort::Tuple(ts), Node::Seq(xs)) if ts.len() == xs.len() => {
            ts.iter().zip(xs).for_each(|(t, x)| held_parts(t, x, f));
        }
        (Sort::Record(_) | Sort::Variants(_), Node::Rec(xs)) => {
            let row = sorts::rows(sort).iter().find(|row| {
                row.len() == xs.len() && xs.iter().all(|(n, _)| row.contains_key(n.as_str()))
            });
            for (n, x) in xs {
                match row.and_then(|row| row.get(n.as_str())) {
                    Some(t) => held_parts(t, x, f),
                    None => held_parts(&sorts::of_value(x), x, f),
                }
            }
        }
        (Sort::Function { dom, range }, Node::Fun(kvs)) => {
            for (k, x) in kvs {
                held_parts(dom, k, f);
                held_parts(range, x, f);
            }
        }
        // a value of another shape than its sort is held whole, and its parts in their own forms
        (_, Node::Set(xs) | Node::Seq(xs)) => {
            (xs.iter()).for_each(|x| held_parts(&sorts::of_value(x), x, f));
        }
        (_, Node::Rec(fs)) => {
            (fs.iter()).for_each(|(_, x)| held_parts(&sorts::of_value(x), x, f));
        }
        (_, Node::Fun(kvs)) => {
            for (k, x) in kvs {
                held_parts(&sorts::of_value(k), k, f);
                held_parts(&sorts::of_value(x), x, f);
            }
        }
    }
}

/// What a layout stores at one place, whose register form must hold all of it
enum Stored<'r> {
    /// A value the layout lists: an enumeration's, a bit set's possible member or a function's key
    Value(&'r CanonValue),
    /// A set of at most this many members
    Members(u32),
    /// A sequence of at most `max_len` elements stored as `elem`
    Elements { max_len: u32, elem: &'r VarRepr },
}

/// Calls `f` on everything a variable of sort `sort` stored as `repr` holds, with the sort at
/// its place, for which [`super::state::Field::fits_rep`] requires a register form
fn stored_parts(sort: &Sort, repr: &VarRepr, f: &mut dyn FnMut(&Sort, Stored<'_>)) {
    match repr {
        VarRepr::Bool | VarRepr::Int { .. } | VarRepr::Interned => {}
        VarRepr::Enum { values, .. } => values.iter().for_each(|v| f(sort, Stored::Value(v))),
        VarRepr::BitSet { universe, .. } => {
            if let Sort::Set(e) = sort {
                let members = universe.len().try_into().unwrap_or(u32::MAX);
                f(sort, Stored::Members(members));
                universe.iter().for_each(|v| f(e, Stored::Value(v)));
            }
        }
        VarRepr::SparseSet { cap, elem } => {
            if let Sort::Set(e) = sort {
                f(sort, Stored::Members(*cap));
                stored_parts(e, elem, f);
            }
        }
        VarRepr::Seq { max_len, elem, .. } => {
            if let Sort::Seq(e) = sort {
                let max_len = *max_len;
                f(sort, Stored::Elements { max_len, elem });
                if max_len > 0 && **e != Sort::Bottom {
                    stored_parts(e, elem, f);
                }
            }
        }
        VarRepr::Function { keys, range }
        | VarRepr::Map {
            universe: keys,
            range,
        } => {
            if let Sort::Function { dom, range: e } = sort {
                keys.iter().for_each(|k| f(dom, Stored::Value(k)));
                stored_parts(e, range, f);
            } else if let Sort::Tuple(xs) = sort {
                xs.iter().for_each(|x| stored_parts(x, range, f));
            }
        }
        VarRepr::Tuple(rs) => {
            if let Sort::Tuple(xs) = sort {
                xs.iter().zip(rs).for_each(|(x, r)| stored_parts(x, r, f));
            } else if let Sort::Function { range, .. } = sort {
                rs.iter().for_each(|r| stored_parts(range, r, f));
            }
        }
        VarRepr::Record(rs) => {
            if let Sort::Record(fs) = sort {
                for (n, r) in rs {
                    if let Some(x) = fs.get(n) {
                        stored_parts(x, r, f);
                    }
                }
            }
        }
    }
}

fn variant_domain(
    ranks: impl Iterator<Item = Option<u32>>,
) -> Result<(usize, Vec<u32>), DeclineReason> {
    let mut ranks = ranks
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| unsupported("missing variant field rank".into()))?;
    ranks.sort_unstable();
    Ok((ranks.len(), ranks))
}

fn variant_names(sort: &Sort) -> Vec<&String> {
    match sort {
        Sort::Variants(rows) => rows
            .iter()
            .flat_map(|row| row.keys().chain(row.values().flat_map(variant_names)))
            .collect(),
        Sort::Set(s) | Sort::Seq(s) => variant_names(s),
        Sort::Tuple(xs) => xs.iter().flat_map(variant_names).collect(),
        Sort::Record(fs) => fs.values().flat_map(variant_names).collect(),
        Sort::Function { dom, range } => {
            let mut names = variant_names(dom);
            names.extend(variant_names(range));
            names
        }
        Sort::Bottom
        | Sort::Int
        | Sort::Bool
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => Vec::new(),
    }
}

/// Every scalar inside `v` and the field names needed to compare records
fn scalars(
    v: &CanonValue,
    out: &mut Vec<CanonValue>,
    fields: &mut std::collections::BTreeSet<String>,
) {
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => out.push(v.clone()),
        Node::Set(xs) | Node::Seq(xs) => xs.iter().for_each(|x| scalars(x, out, fields)),
        Node::Rec(fs) => fs.iter().for_each(|(key, x)| {
            fields.insert(key.as_str().to_owned());
            scalars(x, out, fields)
        }),
        Node::Fun(kv) => kv.iter().for_each(|(k, x)| {
            scalars(k, out, fields);
            scalars(x, out, fields);
        }),
    }
}

/// Every value a layout representation names
fn repr_values(r: &VarRepr, add: &mut impl FnMut(&CanonValue)) {
    match r {
        VarRepr::Enum { values, .. } => values.iter().for_each(add),
        VarRepr::BitSet { universe, .. } => universe.iter().for_each(add),
        VarRepr::Function { keys, range }
        | VarRepr::Map {
            universe: keys,
            range,
        } => {
            keys.iter().for_each(&mut *add);
            repr_values(range, add);
        }
        VarRepr::Tuple(xs) => xs.iter().for_each(|x| repr_values(x, add)),
        VarRepr::Record(fs) => fs.iter().for_each(|(_, x)| repr_values(x, add)),
        VarRepr::SparseSet { elem, .. } | VarRepr::Seq { elem, .. } => repr_values(elem, add),
        VarRepr::Bool | VarRepr::Int { .. } | VarRepr::Interned => {}
    }
}

/// What a walk over a model's statements meets: a bound expression, or an operand with whether
/// it stands where a set member or function key does
pub enum Seen<'a> {
    /// The temporary a node is bound to, its sort and the node
    Let(TempId, &'a Sort, &'a CoreExpr),
    /// The value a successor gives a variable, which [`Seen::Val`] also visits
    State(usize, &'a CoreVal),
    Producer(&'a Sort, u32),
    /// A value coerced into a target sort (e.g., an `If` arm or `Fold` accumulator)
    Coerce(&'a CoreVal, &'a Sort),
    /// A constant key put into a function
    Key(&'a CanonValue),
    Val(&'a CoreVal, bool),
}

/// Calls `f` on every bound expression and every operand a run evaluates, with whether an
/// operand stands where a set member or function key does. Init's states are packed as the
/// module is built, so no register holds a value of its walk
pub fn visit_program(p: &CoreProgram, f: &mut impl FnMut(Seen<'_>)) {
    for s in &p.next {
        visit_action(&s.body, f);
    }
    for inv in &p.invariants {
        visit_block(&inv.body, f);
    }
    // a VIEW value is stored, so a constant one needs its atoms
    if let Some(v) = &p.view {
        visit_block(v, f);
    }
    if let Some(live) = &p.live {
        for body in live.blocks() {
            visit_block(body, f);
        }
    }
}

impl Rep {
    fn form(&self, u: &Universes) -> join::Form {
        use join::Form;
        match self {
            Rep::Handle => Form::Handle,
            Rep::Bool => Form::Scalar(Kind::Bool),
            Rep::Int => Form::Scalar(Kind::Int),
            Rep::Atom(k) => Form::Scalar(*k),
            Rep::Set(k) => Form::Bits(*k),
            Rep::Mask(id) => Form::Mask(u.universe(*id).len()),
            Rep::Members(_, cap) => Form::Members(*cap),
            Rep::Seq(_, spec) => Form::Sequence(spec.cap),
            Rep::Tuple(_) => Form::Tuple,
            Rep::Record(_) | Rep::Variants(_) => Form::Record,
            Rep::Fun(..) => Form::Function,
        }
    }
}

/// A common register form that can hold either operand without narrowing.
pub(super) fn meet_rep(u: &Universes, tree: &Tree, ra: Rep, rb: Rep) -> LR<Rep> {
    use join::Join;
    let meet = |a, b| meet_rep(u, tree, a, b);
    let incompatible = || unsupported("no common register form for comparison".into());
    let elem = |r| match r {
        Rep::Mask(id) => Ok(u.universe(id).rep().clone()),
        Rep::Members(e, _) | Rep::Seq(e, _) => Ok(*e),
        Rep::Handle
        | Rep::Bool
        | Rep::Int
        | Rep::Atom(_)
        | Rep::Set(_)
        | Rep::Tuple(_)
        | Rep::Record(_)
        | Rep::Variants(_)
        | Rep::Fun(..) => super::stop::bug("missing element form for comparison"),
    };
    let decision = match (&ra, &rb) {
        (Rep::Mask(a), Rep::Mask(b)) if a == b => return Ok(ra),
        (Rep::Mask(a), Rep::Mask(b)) => {
            join::masks(u.universe(*a).values(), u.universe(*b).values())
        }
        _ => join::decide(ra.form(u), rb.form(u), u.has_arena()),
    };
    match decision {
        Join::Left => return Ok(ra),
        Join::Right => return Ok(rb),
        Join::Incompatible => return Err(incompatible().into()),
        _ if ra == rb => return Ok(ra),
        Join::Members(cap) => {
            return Ok(Rep::Members(
                Box::new(meet(elem(ra)?, elem(rb)?)?),
                index(cap)?,
            ));
        }
        Join::Sequence(cap) => {
            return Ok(Rep::Seq(
                Box::new(meet(elem(ra)?, elem(rb)?)?),
                SeqSpec::unpacked(cap),
            ));
        }
        Join::Structural => {}
    }
    Ok(match (ra, rb) {
        (Rep::Fun(k, x), Rep::Fun(l, y)) if k == l => Rep::Fun(k, Box::new(meet(*x, *y)?)),
        (Rep::Tuple(ts), Rep::Seq(e, spec)) | (Rep::Seq(e, spec), Rep::Tuple(ts)) => {
            let cap = spec.cap.max(index(ts.len())?);
            let mut items = ts.into_iter();
            let first = if spec.cap == 0 {
                items.next().ok_or_else(incompatible)?
            } else {
                *e
            };
            let elem = items.try_fold(first, meet)?;
            Rep::Seq(Box::new(elem), SeqSpec::unpacked(cap))
        }
        (Rep::Tuple(xs), Rep::Tuple(ys)) if xs.len() == ys.len() => Rep::Tuple(
            xs.into_iter()
                .zip(ys)
                .map(|(x, y)| meet(x, y))
                .collect::<LR<_>>()?,
        ),
        (Rep::Record(xs), Rep::Record(ys))
            if xs.len() == ys.len() && xs.iter().zip(&ys).all(|((a, _), (b, _))| a == b) =>
        {
            Rep::Record(
                xs.into_iter()
                    .zip(ys)
                    .map(|((n, x), (_, y))| Ok((n, meet(x, y)?)))
                    .collect::<LR<_>>()?,
            )
        }
        (a @ (Rep::Record(_) | Rep::Variants(_)), b @ (Rep::Record(_) | Rep::Variants(_))) => {
            let rows = |r| {
                if let Rep::Variants(rows) = r {
                    rows
                } else {
                    vec![r]
                }
            };
            let mut cases = BTreeMap::new();
            for row in rows(a).into_iter().chain(rows(b)) {
                let Rep::Record(fields) = &row else {
                    return super::stop::bug("a variant without a record");
                };
                let key = variant_domain(
                    fields
                        .iter()
                        .map(|(name, _)| tree.names().get(name).map(|n| n.rank())),
                )?;
                let merged = match cases.remove(&key) {
                    Some(prev) => meet(prev, row)?,
                    None => row,
                };
                cases.insert(key, merged);
            }
            Rep::Variants(cases.into_values().collect())
        }
        _ => return Err(incompatible().into()),
    })
}

/// The temporaries of `p` read only as the set of a membership test
pub fn tested_sets(p: &CoreProgram) -> HashSet<TempId> {
    let mut tests: HashMap<TempId, usize> = HashMap::new();
    let mut reads: HashMap<TempId, usize> = HashMap::new();
    visit_program(p, &mut |seen| match seen {
        Seen::Let(_, _, CoreExpr::Binary(CoreBinOp::In, _, CoreVal::Dynamic(set, _))) => {
            *tests.entry(*set).or_default() += 1;
        }
        Seen::Val(CoreVal::Dynamic(t, _), _) => *reads.entry(*t).or_default() += 1,
        Seen::Let(..)
        | Seen::State(..)
        | Seen::Producer(..)
        | Seen::Coerce(..)
        | Seen::Key(_)
        | Seen::Val(CoreVal::Static(_), _) => {}
    });
    // a test's set is one of the operands read
    tests.retain(|t, n| reads.get(t) == Some(n));
    tests.into_keys().collect()
}

fn visit_plan(plan: &IterPlan, f: &mut impl FnMut(Seen<'_>)) {
    (plan.bounds.iter().flat_map(|b| b.domain.operands())).for_each(|v| f(Seen::Val(v, false)));
}

fn visit_action(a: &Action, f: &mut impl FnMut(Seen<'_>)) {
    match a {
        Action::Disabled | Action::Raise(_) | Action::Found => {}
        Action::Do(stmts, rest) => {
            visit_stmts(stmts, f);
            visit_action(rest, f);
        }
        Action::Choose(xs) => xs.iter().for_each(|x| visit_action(x, f)),
        Action::If { cond, then, els } => {
            f(Seen::Val(cond, false));
            visit_action(then, f);
            visit_action(els, f);
        }
        Action::ForEach { plan, body } => {
            visit_plan(plan, f);
            visit_action(body, f);
        }
        Action::Generate(Generated::Intermediate) => {}
        Action::Generate(Generated::Incomplete { assigned, .. }) => assigned
            .iter()
            .flatten()
            .for_each(|v| f(Seen::Val(v, false))),
        Action::Generate(Generated::Complete { state, judge }) => {
            for (i, v) in state.iter().enumerate() {
                f(Seen::Val(v, false));
                f(Seen::State(i, v));
            }
            visit_judge(judge, f);
        }
    }
}

fn visit_judge(j: &Judge, f: &mut impl FnMut(Seen<'_>)) {
    match j {
        Judge::Constraint { check, .. } => visit_judge(check, f),
        Judge::Keep | Judge::Prune | Judge::Raise(_) => {}
        Judge::Do(stmts, rest) => {
            visit_stmts(stmts, f);
            visit_judge(rest, f);
        }
        Judge::If { cond, then, els } => {
            f(Seen::Val(cond, false));
            visit_judge(then, f);
            visit_judge(els, f);
        }
    }
}

fn visit_block(b: &Block, f: &mut impl FnMut(Seen<'_>)) {
    visit_stmts(&b.stmts, f);
    match &b.end {
        End::Yield(v) => f(Seen::Val(v, false)),
        End::Raise(_) => {}
        End::If { cond, then, els } => {
            f(Seen::Val(cond, false));
            visit_block(then, f);
            visit_block(els, f);
        }
    }
}

fn visit_yields(b: &Block, target: &Sort, f: &mut impl FnMut(Seen<'_>)) {
    match &b.end {
        End::Yield(v) => f(Seen::Coerce(v, target)),
        End::Raise(_) => {}
        End::If { then, els, .. } => {
            visit_yields(then, target, f);
            visit_yields(els, target, f);
        }
    }
}

fn visit_stmts(stmts: &[Stmt], f: &mut impl FnMut(Seen<'_>)) {
    for s in stmts {
        match s {
            Stmt::Let { dst, sort, def } => match def {
                Def::Expr(expr) => {
                    f(Seen::Let(*dst, sort, expr));
                    if let CoreExpr::Set(set) = expr {
                        f(Seen::Producer(sort, set.capacity));
                        if let Sort::Set(elem) = sort
                            && let SetSource::Comprehension {
                                kind: Collect::Map,
                                body,
                                ..
                            } = &set.source
                        {
                            visit_yields(body, elem, f);
                        }
                    }
                    visit_expr(expr, f);
                }
                Def::ReadRegister { .. } => {}
            },
            Stmt::Check { cond, .. } => f(Seen::Val(cond, false)),
            Stmt::Effect { effect, .. } => match effect {
                Effect::Print { value, label } => {
                    f(Seen::Val(value, false));
                    f(Seen::Val(label, false));
                }
                Effect::PrintT { value } | Effect::WriteRegister { value, .. } => {
                    f(Seen::Val(value, false));
                }
            },
            Stmt::If {
                cond,
                sort,
                then,
                els,
                ..
            } => {
                f(Seen::Val(cond, false));
                visit_yields(then, sort, f);
                visit_yields(els, sort, f);
                visit_block(then, f);
                visit_block(els, f);
            }
            Stmt::Fold { plan, body, .. } => {
                match plan {
                    FoldPlan::Quantifier { plan, .. } => visit_plan(plan, f),
                    FoldPlan::Value {
                        seed, sort, source, ..
                    } => {
                        f(Seen::Val(seed, false));
                        f(Seen::Coerce(seed, sort));
                        visit_yields(body, sort, f);
                        match source {
                            FoldSource::Members(plan) => visit_plan(plan, f),
                            FoldSource::Copies { count, .. } => f(Seen::Val(count, false)),
                        }
                    }
                }
                visit_block(body, f);
            }
            Stmt::Witness { search, .. } => visit_action(&search.body, f),
        }
    }
}

fn visit_expr(e: &CoreExpr, f: &mut impl FnMut(Seen<'_>)) {
    match e {
        CoreExpr::Val(v) | CoreExpr::Unary(_, v) => f(Seen::Val(v, false)),
        CoreExpr::ReadVar(_) | CoreExpr::ReadPrime(_) => {}
        CoreExpr::Binary(op, a, b) => {
            f(Seen::Val(a, *op == CoreBinOp::In));
            f(Seen::Val(b, *op == CoreBinOp::Apply));
        }
        CoreExpr::Select {
            cond,
            then_val,
            else_val,
        } => {
            f(Seen::Val(cond, false));
            f(Seen::Val(then_val, false));
            f(Seen::Val(else_val, false));
        }
        CoreExpr::First(x) => f(Seen::Val(x, false)),
        CoreExpr::Set(set) => {
            super::super::core_ir::each_operand(e, &mut |x| f(Seen::Val(x, false)));
            match &set.source {
                SetSource::Comprehension { body, .. } => visit_block(body, f),
                SetSource::Image { graph, .. } => {
                    for (x, y) in graph {
                        f(Seen::Val(&CoreVal::Static(x.clone()), true));
                        f(Seen::Val(&CoreVal::Static(y.clone()), false));
                    }
                }
                SetSource::Listed(_)
                | SetSource::Combine(..)
                | SetSource::Flatten(_)
                | SetSource::Power(_) => {}
            }
        }
        CoreExpr::MakeSeq(vs) => vs.iter().for_each(|v| f(Seen::Val(v, false))),
        CoreExpr::MakeRecord(fs) => fs.iter().for_each(|(_, v)| f(Seen::Val(v, false))),
        CoreExpr::Except { base, key, value } => {
            f(Seen::Val(base, false));
            f(Seen::Val(key, true));
            f(Seen::Val(value, false));
        }
        CoreExpr::Insert { base, key, value } => {
            f(Seen::Val(base, false));
            f(Seen::Key(key));
            f(Seen::Val(value, false));
        }
        CoreExpr::Convert { value, .. } => f(Seen::Val(value, false)),
        CoreExpr::Arena { args, .. } => args.iter().for_each(|v| f(Seen::Val(v, false))),
    }
}

/// A register field or universe index must fit the LIR operand
pub(super) fn index(i: usize) -> BuildResult<u32> {
    u32::try_from(i).map_err(|_| BuildError::InvalidLayout("register index exceeds u32".into()))
}

/// How a value of one sort lives in a register
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Rep {
    Handle,
    Bool,
    Int,
    /// An index into the string or model value universe
    Atom(Kind),
    /// A mask over the element kind's universe
    Set(Kind),
    /// The words of a mask over a listed universe
    Mask(UniverseId),
    /// Live count and sorted unique elements, with a zero suffix
    Members(Box<Rep>, u32),
    Tuple(Vec<Rep>),
    /// Fields in name order
    Record(Vec<(String, Rep)>),
    /// Record alternatives ordered by their TLC domains, with one live payload
    Variants(Vec<Rep>),
    /// The mask of the keys present over their universe and the value at each, zero where the
    /// key is absent
    Fun(Keys, Box<Rep>),
    /// A sequence of at most `spec.cap` elements, either bit-packed or an unpacked array
    /// with zero-padded trailing slots so plain equality is the value's
    Seq(Box<Rep>, SeqSpec),
}

/// A set's form and what its members are
#[derive(Clone, Copy)]
pub enum SetRep<'r> {
    Bits(Kind),
    Mask(UniverseId),
    Members(&'r Rep),
}

impl Rep {
    /// Whether both forms are of records on the same fields
    pub fn same_fields(&self, other: &Rep) -> bool {
        let (Rep::Record(xs), Rep::Record(ys)) = (self, other) else {
            return false;
        };
        xs.iter().map(|(n, _)| n).eq(ys.iter().map(|(n, _)| n))
    }

    /// The forms a value of this one may take: each record form where the fields differ, or itself
    pub fn forms(&self) -> &[Rep] {
        if let Rep::Variants(rows) = self {
            rows
        } else {
            std::slice::from_ref(self)
        }
    }

    /// The form of a set, none for any other value
    pub fn as_set(&self) -> Option<SetRep<'_>> {
        match self {
            Rep::Set(k) => Some(SetRep::Bits(*k)),
            Rep::Mask(id) => Some(SetRep::Mask(*id)),
            Rep::Members(e, _) => Some(SetRep::Members(e)),
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Seq(..) => None,
        }
    }

    /// The representation of sort `sort`, or why it has none
    pub fn of(sort: &Sort, u: &Universes) -> Result<Rep, DeclineReason> {
        // preflight the full array product before constructing padding or unrolling equality
        Self::shape(sort, u, 1, &mut NodeBudget::default())
    }

    /// The form of the parts of a collection. One whose parts have no sort holds none, so any
    /// form pads it
    fn part(
        sort: &Sort,
        u: &Universes,
        copies: u64,
        width: &mut NodeBudget,
    ) -> Result<Rep, DeclineReason> {
        if *sort == Sort::Bottom {
            width.charge(copies)?;
            Ok(Rep::Bool)
        } else {
            Self::shape(sort, u, copies, width)
        }
    }

    fn shape(
        sort: &Sort,
        u: &Universes,
        copies: u64,
        width: &mut NodeBudget,
    ) -> Result<Rep, DeclineReason> {
        width.charge(copies)?;
        Ok(match sort {
            Sort::Dynamic => Rep::Handle,
            Sort::Bool => Rep::Bool,
            Sort::Int => Rep::Int,
            Sort::Str => Rep::Atom(Kind::Str),
            Sort::Model => Rep::Atom(Kind::Model),
            Sort::Symbol => Rep::Atom(Kind::Symbol),
            Sort::Set(e) => {
                let mut cap = u.rooms.get(sort);
                match Kind::of(e) {
                    Some(Kind::Int) => cap = cap.max(u.domain_seq_cap),
                    Some(k) if u.values(k).len() <= MAX_UNIVERSE => return Ok(Rep::Set(k)),
                    Some(_) | None => {}
                }
                if let Some(at) = u.listed.iter().position(|x| x.sort() == &**e) {
                    let n = words(u.listed[at].len()) as u64;
                    width.charge(copies.saturating_mul(n))?;
                    return Ok(Rep::Mask(UniverseId(at as u32)));
                }
                if cap > 4096 {
                    return Err(unsupported(format!("a set temporary of {cap} members")));
                }
                let count = copies.saturating_mul(u64::from(cap.max(1)));
                let capacity = if **e == Sort::Bottom { 0 } else { cap.max(1) };
                Rep::Members(Box::new(Self::part(e, u, count, width)?), capacity)
            }
            Sort::Tuple(xs) if !xs.is_empty() => Rep::Tuple(
                xs.iter()
                    .map(|x| Self::shape(x, u, copies, width))
                    .collect::<Result<_, _>>()?,
            ),
            Sort::Variants(rows) => {
                let mut cases = Vec::new();
                for fields in rows {
                    let domain = variant_domain(fields.keys().map(|name| {
                        u.strs.iter().find_map(|v| {
                            let Node::Str(s) = v.node() else { return None };
                            (s.as_str() == name).then(|| s.rank())
                        })
                    }))?;
                    cases.push((
                        domain,
                        Self::shape(&Sort::Record(fields.clone()), u, copies, width)?,
                    ));
                }
                cases.sort_by(|a, b| a.0.cmp(&b.0));
                Rep::Variants(cases.into_iter().map(|(_, r)| r).collect())
            }
            Sort::Record(fs) if !fs.is_empty() => Rep::Record(
                fs.iter()
                    .map(|(n, x)| Ok((n.clone(), Self::shape(x, u, copies, width)?)))
                    .collect::<Result<_, DeclineReason>>()?,
            ),
            Sort::Function { dom, range } => {
                let k = u
                    .keys_of(dom)
                    .ok_or_else(|| unsupported(format!("a function on values of sort {dom:?}")))?;
                check_universe(u.keys(k).len())?;
                match k {
                    Keys::Scalar(_) => {}
                    // a key met at run time is compared with each of them in its own form
                    Keys::Compound(_) => {
                        Self::shape(dom, u, 1, width)?;
                    }
                }
                Rep::Fun(
                    k,
                    Box::new(Self::part(
                        range,
                        u,
                        copies.saturating_mul(u.keys(k).len() as u64),
                        width,
                    )?),
                )
            }
            Sort::Seq(e) => {
                let spec = u.seq_spec_of(sort);
                let elem_copies = match spec.pack {
                    Some(id) => copies.saturating_mul(u.seq_pack(id).leaf_count() as u64),
                    None => copies.saturating_mul(u64::from(spec.cap)),
                };
                Rep::Seq(Box::new(Self::part(e, u, elem_copies, width)?), spec)
            }
            Sort::Bottom => Rep::Bool,
            other @ Sort::Tuple(_) | other @ Sort::Record(_) => {
                return Err(unsupported(format!("a value of sort {other:?}")));
            }
        })
    }

    /// The LIR type of the representation
    pub fn ty(&self, u: &Universes) -> Ty {
        match self {
            Rep::Bool => Ty::Bool,
            Rep::Int => Ty::Int(Int::I64),
            Rep::Handle | Rep::Atom(_) => Ty::Int(Int::U32),
            Rep::Set(_) => Ty::Int(Int::U64),
            Rep::Mask(id) => Ty::Array(
                Box::new(Ty::Int(Int::U64)),
                words(u.universe(*id).len()) as u64,
            ),
            Rep::Tuple(xs) => Ty::Tuple(xs.iter().map(|x| x.ty(u)).collect()),
            Rep::Variants(rows) => Ty::Tuple(
                std::iter::once(Ty::Int(Int::U32))
                    .chain(rows.iter().map(|r| r.ty(u)))
                    .collect(),
            ),
            Rep::Record(fs) => Ty::Tuple(fs.iter().map(|(_, x)| x.ty(u)).collect()),
            Rep::Fun(k, r) => Ty::Tuple(vec![
                Ty::Int(Int::U64),
                Ty::Array(Box::new(r.ty(u)), (u.keys(*k).len() as u64).max(1)),
            ]),
            Rep::Members(e, cap) => Ty::Tuple(vec![
                Ty::Int(Int::U64),
                Ty::Array(Box::new(e.ty(u)), u64::from(*cap).max(1)),
            ]),
            Rep::Seq(e, spec) => match spec.pack {
                Some(id) => u.seq_pack(id).ty(),
                None => Ty::Tuple(vec![
                    Ty::Int(Int::U64),
                    Ty::Array(Box::new(e.ty(u)), u64::from(spec.cap).max(1)),
                ]),
            },
        }
    }

    /// Whether a test of a function of this form for a key needs no list of its keys
    pub(super) fn tests_keys(&self) -> bool {
        match self {
            Rep::Fun(Keys::Scalar(_), _) | Rep::Seq(..) | Rep::Variants(_) => true,
            Rep::Fun(Keys::Compound(_), _)
            | Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_) => false,
        }
    }

    /// The zero value, which every absent function entry holds
    pub fn zero(&self, u: &Universes) -> BuildResult<StagedVal> {
        Ok(match self {
            Rep::Bool => StagedVal::bool(false),
            Rep::Int => StagedVal::i64(0),
            Rep::Handle | Rep::Atom(_) => StagedVal::u32(0),
            Rep::Set(_) => StagedVal::u64(0),
            Rep::Mask(id) => {
                StagedVal::fill(StagedVal::u64(0), words(u.universe(*id).len()) as u64)
            }
            Rep::Tuple(xs) => {
                StagedVal::tuple(xs.iter().map(|x| x.zero(u)).collect::<BuildResult<_>>()?)
            }
            Rep::Variants(rows) => StagedVal::tuple(
                std::iter::once(Ok(StagedVal::u32(0)))
                    .chain(rows.iter().map(|r| r.zero(u)))
                    .collect::<BuildResult<_>>()?,
            ),
            Rep::Record(fs) => StagedVal::tuple(
                fs.iter()
                    .map(|(_, x)| x.zero(u))
                    .collect::<BuildResult<_>>()?,
            ),
            Rep::Fun(k, r) => StagedVal::tuple(vec![
                StagedVal::u64(0),
                StagedVal::fill(r.zero(u)?, (u.keys(*k).len() as u64).max(1)),
            ]),
            Rep::Members(e, cap) => StagedVal::tuple(vec![
                StagedVal::u64(0),
                StagedVal::fill(e.zero(u)?, u64::from(*cap).max(1)),
            ]),
            Rep::Seq(e, spec) => match spec.pack {
                Some(id) => u.seq_pack(id).zero(),
                None => StagedVal::tuple(vec![
                    StagedVal::u64(0),
                    StagedVal::fill(e.zero(u)?, u64::from(spec.cap).max(1)),
                ]),
            },
        })
    }

    /// A sequence of the register values `elems`, padded with the element form's zero
    pub fn seq(e: &Rep, cap: u32, elems: Vec<StagedVal>, u: &Universes) -> BuildResult<StagedVal> {
        let n = elems.len() as u64;
        let mut all = elems;
        while (all.len() as u64) < u64::from(cap).max(1) {
            all.push(e.zero(u)?);
        }
        Ok(StagedVal::tuple(vec![
            StagedVal::u64(n),
            StagedVal::array(e.ty(u), all)?,
        ]))
    }

    /// Choose one record domain and zero every inactive payload
    pub fn variant(
        rows: &[Rep],
        tag: usize,
        value: StagedVal,
        u: &Universes,
    ) -> BuildResult<StagedVal> {
        let mut parts = vec![StagedVal::u32(index(tag)?)];
        for (j, r) in rows.iter().enumerate() {
            parts.push(if j == tag { value.clone() } else { r.zero(u)? });
        }
        Ok(StagedVal::tuple(parts))
    }
}

/// A function value's graph, a sequence's and a record's included
pub fn graph(v: &CanonValue, u: &Universes) -> Option<Vec<(CanonValue, CanonValue)>> {
    match v.node() {
        Node::Fun(kv) => Some(kv.to_vec()),
        Node::Seq(xs) => {
            // a sequence is the function on 1..n, whose keys the function keys must name
            let ints = u.keys(Keys::Scalar(Kind::Int));
            xs.iter()
                .enumerate()
                .map(|(i, x)| {
                    let key = ints
                        .iter()
                        .find(|k| matches!(k.node(), Node::Int(j) if j as usize == i + 1))?;
                    Some((key.clone(), x.clone()))
                })
                .collect()
        }
        Node::Rec(fs) => {
            let strs = u.values(Kind::Str);
            fs.iter()
                .map(|(n, x)| {
                    let key = strs
                        .iter()
                        .find(|k| matches!(k.node(), Node::Str(s) if s.as_str() == n.as_str()))?;
                    Some((key.clone(), x.clone()))
                })
                .collect()
        }
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => None,
    }
}

fn unsupported(why: String) -> DeclineReason {
    DeclineReason::UnsupportedFeature { why }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_value::canon::{NameTable, Tree};

    fn empty_universes(seeded: bool) -> Universes {
        let tree = Tree::new(NameTable::new([]));
        Universes {
            compared: Compared::default(),
            seed: seeded.then(|| std::cell::RefCell::new(super::super::arena::Seed::new(&[]))),
            bools: vec![tree.bool(false), tree.bool(true)],
            ints: Vec::new(),
            int_keys: Vec::new(),
            strs: Vec::new(),
            models: Vec::new(),
            symbols: Vec::new(),
            compounds: vec![Compounds {
                sort: Sort::Tuple(vec![Sort::Int]),
                keys: Vec::new(),
            }],
            listed: Vec::new(),
            rooms: SetRooms::default(),
            seq_rooms: SeqRooms::default(),
            packed_seqs: Vec::new(),
            seq_packs: HashMap::new(),
            domain_seq_cap: 0,
        }
    }

    #[test]
    fn canonical_declines_incomparable_values_without_a_total_order() {
        let tree = Tree::new(NameTable::new([]));
        let ints = |ns: &[i32]| -> Vec<CanonValue> { ns.iter().map(|&n| tree.int(n)).collect() };
        assert_eq!(
            canonical(ints(&[3, 1, 2, 3, 1]), &tree),
            Ok(ints(&[1, 2, 3]))
        );
        // no third value orders an integer against a set of integers
        let mixed = (0..64)
            .map(|i| match i * 7 % 3 {
                0 => tree.set(ints(&[i])).unwrap(),
                _ => tree.int(63 - i),
            })
            .collect();
        assert!(matches!(
            canonical(mixed, &tree),
            Err(DeclineReason::IdentitySensitive { .. })
        ));
    }

    #[test]
    fn handles_returns_none_without_arena_or_for_empty_key_tables() {
        let no_arena = empty_universes(false);
        assert!(!no_arena.has_arena());
        assert_eq!(no_arena.handles(Keys::Scalar(Kind::Bool)), None);
        assert_eq!(no_arena.handles(Keys::Compound(0)), None);

        let seeded = empty_universes(true);
        assert!(seeded.has_arena());
        assert_eq!(
            seeded.handles(Keys::Scalar(Kind::Bool)).as_deref(),
            Some("whole_bool")
        );
        assert_eq!(seeded.handles(Keys::Scalar(Kind::Str)), None);
        assert_eq!(seeded.handles(Keys::Compound(0)), None);
    }

    #[test]
    fn set_rooms_propagates_across_converted_target_sorts() {
        use std::collections::BTreeMap;

        let rec_a = BTreeMap::from([("a".to_owned(), Sort::Int)]);
        let rec_b = BTreeMap::from([("b".to_owned(), Sort::Int)]);
        let set_a = Sort::Set(Box::new(Sort::Record(rec_a.clone())));
        let set_b = Sort::Set(Box::new(Sort::Record(rec_b.clone())));
        let set_variants = Sort::Set(Box::new(Sort::Variants(vec![rec_a, rec_b])));
        let set_pair = Sort::Set(Box::new(Sort::Tuple(vec![Sort::Int, Sort::Int])));
        let set_seq = Sort::Set(Box::new(Sort::Seq(Box::new(Sort::Int))));
        let set_dyn = Sort::Set(Box::new(Sort::Dynamic));
        let unrelated = Sort::Set(Box::new(Sort::Str));

        let mut rooms = SetRooms::default();
        rooms.reserve(&set_a, 5);
        rooms.reserve(&set_b, 2);
        rooms.reserve(&set_pair, 7);

        // direct IF / set-combine conversion from record set to variant-record set
        rooms.flow(&set_a, &set_variants);
        rooms.flow(&set_b, &set_variants);
        // chained conversion from tuple set -> seq set -> dynamic set
        rooms.flow(&set_pair, &set_seq);
        rooms.flow(&set_seq, &set_dyn);
        // nested conversion inside a tuple
        let nested_src = Sort::Tuple(vec![set_a.clone(), Sort::Int]);
        let nested_dst = Sort::Tuple(vec![set_dyn.clone(), Sort::Int]);
        rooms.flow(&nested_src, &nested_dst);

        rooms.propagate();

        assert_eq!(rooms.get(&set_variants), 5);
        assert_eq!(rooms.get(&set_seq), 7);
        assert_eq!(rooms.get(&set_dyn), 7);
        assert_eq!(rooms.get(&unrelated), 0);
    }

    #[test]
    fn layout_rooms_follow_the_joined_sort_of_a_listed_value() {
        use crate::pipeline::types::Width;

        let tree = Tree::new(NameTable::new(["a", "b"]));
        let record = |name: &str, n: i32| {
            let name = tree.names().get(name).expect("a ranked name");
            tree.record(vec![(name, tree.int(n))]).expect("a record")
        };
        let seq = |xs: Vec<CanonValue>| tree.seq(xs).expect("a sequence");
        let set = |xs: Vec<CanonValue>| tree.set(xs).expect("a set");
        let layout = |elem: &Sort, universe: Vec<CanonValue>| {
            let sort = Sort::Set(Box::new(elem.clone()));
            let bits = Width::new(universe.len() as u32);
            let repr = VarRepr::BitSet { universe, bits };
            let (mut sets, mut seqs) = (SetRooms::default(), SeqRooms::default());
            sets.layout(&sort, &repr);
            seqs.layout(&sort, &repr);
            (sets.get(&sort), sets.get(elem), seqs.get(elem))
        };
        let row = |name: &str| BTreeMap::from([(name.to_owned(), Sort::Int)]);
        let joined = Box::new(Sort::Variants(vec![row("a"), row("b")]));

        let seqs = vec![
            seq(vec![record("a", 1)]),
            seq(vec![record("b", 1), record("b", 2)]),
        ];
        assert_eq!(layout(&Sort::Seq(joined.clone()), seqs), (2, 0, 2));

        let sets = vec![
            set(vec![record("a", 1)]),
            set(vec![record("b", 1), record("b", 2), record("b", 3)]),
        ];
        assert_eq!(layout(&Sort::Set(joined), sets), (2, 3, 0));
    }

    #[test]
    fn seq_rooms_keeps_distinct_sequence_sorts_tight() {
        let small = Sort::Seq(Box::new(Sort::Bool));
        let large = Sort::Seq(Box::new(Sort::Int));
        let tuple_src = Sort::Tuple(vec![Sort::Bool, Sort::Bool]);
        let mut rooms = SeqRooms::default();
        rooms.reserve_layout(&small, 4);
        rooms.reserve_layout(&large, 30);
        rooms.flow(&tuple_src, &small);
        rooms.propagate();
        assert_eq!(rooms.get(&small), 4);
        assert_eq!(rooms.get(&large), 30);
    }

    #[test]
    fn seq_rooms_flow_tail_and_bounds_propagation() {
        let seq_int = Sort::Seq(Box::new(Sort::Int));
        let seq_dyn = Sort::Seq(Box::new(Sort::Dynamic));
        let triple = Sort::Tuple(vec![Sort::Int, Sort::Int, Sort::Int]);
        let mut rooms = SeqRooms::default();
        rooms.flow_tail(&triple, &seq_int);
        rooms.record_bounds(&seq_int, ElemBounds::Int { min: 0, max: 2 });
        rooms.flow(&seq_int, &seq_dyn);
        rooms.propagate();
        assert_eq!(rooms.get(&seq_int), 2);
        assert_eq!(rooms.get(&seq_dyn), 2);
        assert_eq!(
            rooms.bounds(&seq_int),
            Some(&ElemBounds::Int { min: 0, max: 2 })
        );
        assert_eq!(
            rooms.bounds(&seq_dyn),
            Some(&ElemBounds::Int { min: 0, max: 2 })
        );

        // An unknown-range integer flowing into Sort::Seq(Int) widens it to Unsupported (unpacked),
        // while Bool/Str stay packable across unknown values.
        rooms.widen_from_info(&seq_int, &ValInfo::Unknown);
        assert_eq!(rooms.bounds(&seq_int), Some(&ElemBounds::Unsupported));

        let seq_str = Sort::Seq(Box::new(Sort::Str));
        rooms.widen_from_info(&seq_str, &ValInfo::Unknown);
        assert_eq!(rooms.bounds(&seq_str), Some(&ElemBounds::Atom(None)));
    }

    #[test]
    fn val_info_and_layout_handle_function_repr_with_tuple_sort() {
        let seq_sort = Sort::Seq(Box::new(Sort::Int));
        let tuple_sort = Sort::Tuple(vec![seq_sort.clone(), seq_sort.clone()]);
        let seq_repr = VarRepr::Seq {
            max_len: 5,
            word_bits: crate::pipeline::types::Width::new(13),
            elem: Box::new(VarRepr::Int {
                min: 1,
                max: 4,
                bits: crate::pipeline::types::Width::new(2),
            }),
        };
        let fn_repr = VarRepr::Function {
            keys: Vec::new(),
            range: Box::new(seq_repr),
        };

        let mut rooms = SeqRooms::default();
        rooms.layout(&tuple_sort, &fn_repr);
        assert_eq!(rooms.get(&seq_sort), 5);
        assert_eq!(
            rooms.bounds(&seq_sort),
            Some(&ElemBounds::Int { min: 1, max: 4 })
        );

        let info = ValInfo::from_repr(&tuple_sort, &fn_repr);
        let empty_seed = ValInfo::Tuple(vec![]);
        let joined = empty_seed.join(&info);
        rooms.widen_from_info(&tuple_sort, &joined);
        let empty_seq = ValInfo::from_repr(
            &Sort::Seq(Box::new(Sort::Bottom)),
            &VarRepr::Seq {
                max_len: 0,
                word_bits: crate::pipeline::types::Width::ZERO,
                elem: Box::new(VarRepr::Bool),
            },
        );
        let non_empty_seq = ValInfo::from_repr(
            &seq_sort,
            &VarRepr::Seq {
                max_len: 4,
                word_bits: crate::pipeline::types::Width::new(11),
                elem: Box::new(VarRepr::Int {
                    min: 0,
                    max: 6,
                    bits: crate::pipeline::types::Width::new(3),
                }),
            },
        );
        assert_eq!(empty_seq.join(&non_empty_seq), non_empty_seq);
    }

    #[test]
    fn seq_pack_selects_inline_word_and_multiword_layouts() {
        let five_bit = PackedElem::Record(vec![
            (
                0,
                PackedElem::Int {
                    min: 0,
                    max: 7,
                    bits: 3,
                },
            ),
            (
                3,
                PackedElem::Atom {
                    kind: Kind::Str,
                    bits: 2,
                    count: 3,
                },
            ),
        ]);
        // 4 len bits + 12 * 5 data bits = 64 -> Inline
        let inline = SeqPack::new(12, five_bit.clone()).expect("inline pack");
        assert_eq!(
            inline.layout,
            PackLayout::Inline {
                len_bits: 4,
                len_shift: 60,
            }
        );
        assert_eq!(inline.leaf_count(), 1);

        // 3-bit elements, cap = 21 -> 63 data bits + 5 len bits = 68 > 64 -> Word
        let three_bit = PackedElem::Tuple(vec![
            (
                0,
                PackedElem::Atom {
                    kind: Kind::Str,
                    bits: 1,
                    count: 2,
                },
            ),
            (
                1,
                PackedElem::Int {
                    min: 1,
                    max: 3,
                    bits: 2,
                },
            ),
        ]);
        let word = SeqPack::new(21, three_bit.clone()).expect("word pack");
        assert_eq!(word.layout, PackLayout::Word);
        assert_eq!(word.leaf_count(), 2);

        // 3-bit elements, cap = 22 -> per_word = 21 -> 2 data words
        let multi = SeqPack::new(22, three_bit).expect("two-word pack");
        assert_eq!(multi.layout, PackLayout::Words(2));
        assert_eq!(multi.leaf_count(), 3);

        // zero cap or overflowing element width does not pack
        assert!(SeqPack::new(0, PackedElem::Bool).is_none());
        assert!(SeqPack::new(200, five_bit).is_none());
    }
}
