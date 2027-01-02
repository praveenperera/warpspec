//! How a value is described and stored: its mathematical [`Sort`], the [`Bounds`] found for
//! it, and the [`VarRepr`] chosen from the two, with checked [`Width`]s

use std::collections::BTreeMap;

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

impl Bounds {
    /// Whether a part is a sequence whose length some fact bounds
    pub(super) fn holds_known_length(&self) -> bool {
        match self {
            Self::SeqLen { max_len, elem, .. } => {
                *max_len != super::OPEN_LEN || elem.holds_known_length()
            }
            Self::Map { range: elem, .. } | Self::SetCap { elem, .. } => elem.holds_known_length(),
            Self::Tuple(parts) => parts.iter().any(Self::holds_known_length),
            Self::Record(fields) => fields.values().any(Self::holds_known_length),
            Self::None | Self::IntRange { .. } | Self::FiniteDomain(_) | Self::Dynamic => false,
        }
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
        max_len: u32,
        /// Every sequence has `max_len` elements
        fixed: bool,
        elem: Box<Bounds>,
    },
    /// Fixed-arity tuple bounds
    Tuple(Vec<Bounds>),
    /// Fixed-field record bounds
    Record(BTreeMap<String, Bounds>),
    /// Functions whose domains differ: every key one of them has, once each in TLC's order,
    /// and the bounds of the values at them. A function whose domain never changes is a
    /// [`Bounds::Tuple`] of its keys and range instead
    Map {
        universe: Vec<CanonValue>,
        range: Box<Bounds>,
    },
    /// Bounded-cardinality set bounds
    SetCap { max_len: u32, elem: Box<Bounds> },
    /// Unbounded or heterogeneous shape requiring interned handles
    Dynamic,
}

impl Bounds {
    /// Lets every sequence be shorter than its longest
    pub(super) fn vary_lengths(&mut self) {
        match self {
            Self::SeqLen { fixed, elem, .. } => {
                *fixed = false;
                elem.vary_lengths();
            }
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
        max_len: u32,
        /// Every sequence has `max_len` elements, so a state stores no length
        fixed: bool,
        elem: Box<VarRepr>,
        word_bits: Width,
    },
    Tuple(Vec<VarRepr>),
    Record(Vec<(String, VarRepr)>),
    Function {
        keys: Vec<CanonValue>,
        range: Box<VarRepr>,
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
