//! How a value is described and stored: its mathematical [`Sort`], the [`Bounds`] found for
//! it, and the [`VarRepr`] chosen from the two, with checked [`Width`]s

use std::collections::{BTreeMap, HashSet};

use warpspec_sema::hir::VarId;
use warpspec_value::canon::CanonValue;

use crate::pipeline::admission::DeclineReason;

/// Most integers the sets of a model are held as bits over
pub(crate) const INT_SET: usize = 256;

/// Checked bit-width newtype preventing silent `u32` wrap or overflow in layout calculations
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Width(u32);

impl Width {
    /// Zero bits
    pub const ZERO: Self = Self(0);

    /// Construct a checked bit width
    pub const fn new(bits: u32) -> Self {
        Self(bits)
    }

    /// Raw bit count
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Checked addition of two bit widths
    pub fn try_add(self, rhs: Self, var: Option<VarId>) -> Result<Self, DeclineReason> {
        self.0
            .checked_add(rhs.0)
            .map(Self)
            .ok_or_else(|| DeclineReason::LayoutLimit {
                var,
                why: format!("bit width overflow adding {} and {}", self.0, rhs.0),
            })
    }

    /// Checked multiplication of a bit width by a count
    pub fn try_mul(self, count: u32, var: Option<VarId>) -> Result<Self, DeclineReason> {
        self.0
            .checked_mul(count)
            .map(Self)
            .ok_or_else(|| DeclineReason::LayoutLimit {
                var,
                why: format!("bit width overflow multiplying {} by {count}", self.0),
            })
    }

    /// Minimum bits required to encode `count` distinct values (`0` for `<= 1`)
    pub fn try_bits_for_count(count: u64, var: Option<VarId>) -> Result<Self, DeclineReason> {
        if count <= 1 {
            return Ok(Self::ZERO);
        }
        let bits = 64 - (count - 1).leading_zeros();
        if bits > 64 {
            return Err(DeclineReason::LayoutLimit {
                var,
                why: format!("value cardinality {count} exceeds 64-bit encoding"),
            });
        }
        Ok(Self(bits))
    }

    /// Number of 64-bit words needed to store this bit width
    pub const fn words_u64(self) -> u64 {
        (self.0 as u64).div_ceil(64)
    }
}

/// Mathematical value sort inferred by abstract interpretation (distinct from [`Bounds`] and
/// [`VarRepr`])
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    /// Uninhabited / not yet constrained
    Bottom,
    Bool,
    Int,
    Str,
    Model,
    /// A string or an untyped model value in a closed domain
    Symbol,
    Set(Box<Sort>),
    Seq(Box<Sort>),
    Tuple(Vec<Sort>),
    Record(BTreeMap<String, Sort>),
    /// Alternative record domains, indexed by their sorted field names
    Variants(Vec<BTreeMap<String, Sort>>),
    Function {
        dom: Box<Sort>,
        range: Box<Sort>,
    },
    /// Valid canonical value whose shape varies across states; uses interned arena fallback
    Dynamic,
}

/// How long the sequences or how large the sets of a bound get
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Size {
    /// No value passes this
    Within(u32),
    /// No fact bounds it. The states Init gives reach `seen`
    Open { seen: u32 },
}

impl Size {
    /// At most `known`, where there is such a limit that a layout can count
    pub(crate) fn of(known: Option<u32>, seen: Option<u32>) -> Self {
        match known {
            Some(n) if n != u32::MAX => Self::Within(n),
            _ => Self::Open {
                seen: seen.unwrap_or(0),
            },
        }
    }

    pub(super) fn is_open(self) -> bool {
        matches!(self, Self::Open { .. })
    }

    /// What a layout that guesses `room` holds: every value known of, and `room` past those of
    /// Init where the guess alone would not hold them
    pub(super) fn guessed(self, room: u32) -> u32 {
        match self {
            Self::Within(n) => n,
            Self::Open { seen } if seen > room => seen.saturating_add(room),
            Self::Open { .. } => room,
        }
    }
}

/// How many elements the sequences of a place have
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeqLength<Most = u32> {
    /// Each has this many, so a state stores no length
    Exactly(u32),
    AtMost(Most),
}

impl SeqLength<Size> {
    pub(super) fn most(self) -> Size {
        match self {
            Self::Exactly(n) => Size::Within(n),
            Self::AtMost(most) => most,
        }
    }

    /// Of these sequences, the ones `part` tells of
    fn narrowed(self, part: Self) -> Self {
        match (self, part) {
            (Self::AtMost(most), Self::Exactly(n)) if Size::Within(n) <= most => part,
            (Self::Exactly(n), Self::Exactly(m)) if n == m => part,
            (Self::Exactly(_) | Self::AtMost(_), _) => Self::AtMost(self.most().min(part.most())),
        }
    }

    /// The same sequences where one may be shorter
    fn varying(self) -> Self {
        Self::AtMost(self.most())
    }
}

impl SeqLength {
    pub fn most(self) -> u32 {
        match self {
            Self::Exactly(n) | Self::AtMost(n) => n,
        }
    }

    /// The bits a state stores the length in
    pub(in crate::pipeline) fn width(self, var: Option<VarId>) -> Result<Width, DeclineReason> {
        match self {
            Self::Exactly(_) => Ok(Width::ZERO),
            Self::AtMost(n) => Width::try_bits_for_count(u64::from(n) + 1, var),
        }
    }
}

impl Bounds {
    /// Whether a part is a sequence whose length some fact bounds
    pub(super) fn holds_known_length(&self) -> bool {
        match self {
            Self::SeqLen { len, elem } => !len.most().is_open() || elem.holds_known_length(),
            Self::Map { range: elem, .. } | Self::SetCap { elem, .. } => elem.holds_known_length(),
            Self::Function { range, .. } => range.holds_known_length(),
            Self::Tuple(parts) => parts.iter().any(Self::holds_known_length),
            Self::Record(fields) => fields.values().any(Self::holds_known_length),
            Self::None | Self::IntRange { .. } | Self::FiniteDomain(_) | Self::Dynamic => false,
        }
    }
}

/// What the slots of a sequence or a function are like: a form that holds the value of every
/// slot, which this dereferences to, and the narrower form each has of its own where that is
/// known. Registers hold a value in the form all share. Only the place of a slot in the state
/// reads [`Self::own`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Slots<T> {
    all: Box<T>,
    own: Option<Vec<T>>,
}

impl<T> Slots<T> {
    /// Slots that all have the form `all`
    pub fn alike(all: T) -> Self {
        Self {
            all: Box::new(all),
            own: None,
        }
    }

    /// Slots within `all` that have the forms `own`, by position
    pub(crate) fn each(all: T, own: Vec<T>) -> Self
    where
        T: PartialEq,
    {
        let own = own.iter().any(|o| *o != all).then_some(own);
        Self {
            all: Box::new(all),
            own,
        }
    }

    /// The form of each slot by position, none where all have the shared one
    pub fn own(&self) -> Option<&[T]> {
        self.own.as_deref()
    }

    /// Calls `f` on the shared form and on each slot's own
    pub(crate) fn each_mut(&mut self, mut f: impl FnMut(&mut T)) {
        f(&mut self.all);
        self.own.iter_mut().flatten().for_each(f);
    }
}

impl<T> std::ops::Deref for Slots<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.all
    }
}

/// Finite bounds or cardinalities inferred separately from [`Sort`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Bounds {
    /// Unconstrained / bottom
    None,
    /// Integer interval with flags tracking whether either side was left open
    IntRange {
        min: i64,
        max: i64,
        open_low: bool,
        open_high: bool,
    },
    /// Closed finite enumeration of canonical values in TLC order
    FiniteDomain(Vec<CanonValue>),
    /// Sequence with bounded length and element bounds
    SeqLen {
        len: SeqLength<Size>,
        elem: Slots<Bounds>,
    },
    /// Functions on exactly these keys, in TLC's order
    Function {
        keys: Vec<CanonValue>,
        range: Slots<Bounds>,
    },
    /// Fixed-arity tuple bounds
    Tuple(Vec<Bounds>),
    /// Fixed-field record bounds
    Record(BTreeMap<String, Bounds>),
    /// Functions whose domains differ: every key one of them has, once each in TLC's order,
    /// and the bounds of the values at them
    Map {
        universe: Vec<CanonValue>,
        range: Box<Bounds>,
    },
    /// Bounded-cardinality set bounds
    SetCap { max_len: Size, elem: Box<Bounds> },
    /// Unbounded or heterogeneous shape requiring interned handles
    Dynamic,
}

impl Bounds {
    /// These bounds of every slot, narrowed to what is known of one of them. A side or a part
    /// left open stays as all the slots have it
    pub(crate) fn narrowed(&self, slot: &Self) -> Self {
        match (self, slot) {
            (
                &Self::IntRange {
                    min,
                    max,
                    open_low,
                    open_high,
                },
                &Self::IntRange {
                    min: lo,
                    max: hi,
                    open_low: below,
                    open_high: above,
                },
            ) => Self::IntRange {
                min: if open_low || below { min } else { lo.max(min) },
                max: if open_high || above { max } else { hi.min(max) },
                open_low,
                open_high,
            },
            (Self::FiniteDomain(all), Self::FiniteDomain(some))
                if !some.is_empty() && some.len() < all.len() =>
            {
                let all: HashSet<&CanonValue> = all.iter().collect();
                match some.iter().all(|v| all.contains(v)) {
                    true => slot.clone(),
                    false => self.clone(),
                }
            }
            (
                Self::SeqLen { len, elem },
                Self::SeqLen {
                    len: own,
                    elem: part,
                },
            ) => Self::SeqLen {
                len: len.narrowed(*own),
                elem: Slots::alike(elem.narrowed(part)),
            },
            (
                Self::SetCap { max_len, elem },
                Self::SetCap {
                    max_len: most,
                    elem: part,
                },
            ) => Self::SetCap {
                max_len: *max_len.min(most),
                elem: Box::new(elem.narrowed(part)),
            },
            (Self::Tuple(all), Self::Tuple(parts)) if all.len() == parts.len() => {
                Self::Tuple(all.iter().zip(parts).map(|(a, p)| a.narrowed(p)).collect())
            }
            (Self::Record(all), Self::Record(parts)) if all.keys().eq(parts.keys()) => {
                let narrowed = (all.iter().zip(parts.values()))
                    .map(|((name, a), p)| (name.clone(), a.narrowed(p)))
                    .collect();
                Self::Record(narrowed)
            }
            (
                Self::Function { keys, range },
                Self::Function {
                    keys: same,
                    range: part,
                },
            ) if keys == same => Self::Function {
                keys: keys.clone(),
                range: Slots::alike(range.narrowed(part)),
            },
            (all, _) => all.clone(),
        }
    }

    /// Lets every sequence be shorter than its longest
    pub(super) fn vary_lengths(&mut self) {
        match self {
            Self::SeqLen { len, elem } => {
                *len = len.varying();
                elem.each_mut(Self::vary_lengths);
            }
            Self::Function { range, .. } => range.each_mut(Self::vary_lengths),
            Self::SetCap { elem, .. } => elem.vary_lengths(),
            Self::Tuple(parts) => parts.iter_mut().for_each(Self::vary_lengths),
            Self::Record(fields) => fields.values_mut().for_each(Self::vary_lengths),
            Self::Map { range, .. } => range.vary_lengths(),
            Self::None | Self::IntRange { .. } | Self::FiniteDomain(_) | Self::Dynamic => {}
        }
    }
}

/// Concrete storage representation chosen once from `(Sort, Bounds, CompileOptions)`
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VarRepr {
    Bool,
    Int {
        min: i64,
        max: i64,
        bits: Width,
    },
    Enum {
        values: Vec<CanonValue>,
        bits: Width,
    },
    BitSet {
        universe: Vec<CanonValue>,
        bits: Width,
    },
    SparseSet {
        cap: u32,
        elem: Box<VarRepr>,
    },
    Seq {
        len: SeqLength,
        elem: Slots<VarRepr>,
        word_bits: Width,
    },
    Tuple(Vec<VarRepr>),
    Record(Vec<(String, VarRepr)>),
    Function {
        keys: Vec<CanonValue>,
        range: Slots<VarRepr>,
    },
    /// A function whose domain changes between states: one presence bit per key of `universe`,
    /// in TLC's order, then one slot per key, all zero bits where the key is absent, so equal
    /// functions pack to equal words. The empty function, a sequence and a record are such
    /// functions too
    Map {
        universe: Vec<CanonValue>,
        range: Box<VarRepr>,
    },
    /// Handle into the canonical `warpspec-intern` arena (CPU-only)
    Interned,
}

#[cfg(test)]
mod tests {
    use super::{DeclineReason, Width};

    #[test]
    fn checked_width_rejects_u32_overflow() {
        let w = Width::new(u32::MAX - 2);
        assert!(matches!(
            w.try_add(Width::new(4), None),
            Err(DeclineReason::LayoutLimit { .. })
        ));
        assert!(matches!(
            Width::new(1 << 20).try_mul(1 << 15, None),
            Err(DeclineReason::LayoutLimit { .. })
        ));
        assert_eq!(Width::try_bits_for_count(1, None).unwrap(), Width::ZERO);
        assert_eq!(Width::try_bits_for_count(2, None).unwrap(), Width::new(1));
        assert_eq!(Width::try_bits_for_count(5, None).unwrap(), Width::new(3));
        assert_eq!(Width::new(65).words_u64(), 2);
    }
}
