//! The words of a sequence packed into a few integers: how each element encodes, and every
//! operation on the packed form

use warpspec_lir::build::{BlockBuilder, BuildResult, StagedLocal, StagedVal, TypedVal};
use warpspec_lir::ir::{Int, Ty};
use warpspec_value::canon::{CanonValue, Node};

use super::super::state::Room;
use super::super::stop::LR;
use super::super::walk::u64v;
use super::{Kind, Universes, index};

/// The most 64-bit data words a bit-packed temporary sequence holds
const MAX_PACK_WORDS: u32 = 4;

/// Stops a walk where a value is not within a limit
type Guard<'a> = &'a dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal, Room) -> LR<()>;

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

    /// The values this coding has room for
    pub fn room(&self) -> Room {
        match self {
            Self::Int { min, max, .. } => Room::Integer {
                min: *min,
                max: *max,
            },
            Self::Bool
            | Self::Atom { .. }
            | Self::Enum { .. }
            | Self::Tuple(_)
            | Self::Record(_) => Room::Forms,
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
pub(in crate::pipeline::lower) const fn bit_mask(bits: u32) -> u64 {
    if bits == 0 {
        0
    } else if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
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
    pub(in crate::pipeline::lower) fn new(cap: u32, elem: PackedElem) -> Option<Self> {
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

    /// The sequences this layout has room for
    pub fn room(&self) -> Room {
        Room::elements(self.cap, self.elem_bits)
    }

    /// Appends one element `v`, guarding capacity and element range through `guard`
    pub fn append(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedVal,
        v: &StagedVal,
        guard: Guard<'_>,
    ) -> LR<StagedVal> {
        let s = b.share("app_src", s.clone())?;
        let n = b.share("len", self.len(&s)?)?;
        guard(b, n.clone().lt(u64v(u64::from(self.cap)))?, self.room())?;
        if !self.elem.always_fits() {
            guard(b, self.elem.fits(v)?, self.elem.room())?;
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
        guard: Guard<'_>,
    ) -> LR<StagedVal> {
        let left = b.share("cat_l", left.clone())?;
        let right = b.share("cat_r", right.clone())?;
        let m = b.share("len_l", self.len(&left)?)?;
        let n = b.share("len_r", self.len(&right)?)?;
        let total = b.share("total", m.clone().wrapping_add(n.clone())?)?;
        guard(b, total.clone().le(u64v(u64::from(self.cap)))?, self.room())?;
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
        guard: Guard<'_>,
    ) -> LR<StagedVal> {
        let mut words = vec![u64v(0); self.data_words()];
        for (i, v) in elems.iter().enumerate() {
            let v = b.share("elem", v.clone())?;
            if !self.elem.always_fits() {
                guard(b, self.elem.fits(&v)?, self.elem.room())?;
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

#[cfg(test)]
mod tests {
    use super::*;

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
