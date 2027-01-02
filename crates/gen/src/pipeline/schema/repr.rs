//! From the sort and bounds a hint gives a variable to its storage [`VarRepr`], with its
//! checked [`Width`] for the decision
//!
//! [`Bounds`] has no variant for a length or cardinality left open, so an open sequence
//! length or set cardinality is [`OPEN_LEN`]; [`repr_of`] gives it the capacity the
//! options name (`--seq-words`, `--set-cap`). The compiled run checks every value against its
//! storage as it encodes it, so nothing here has to be proven.
//! A function on one domain throughout has the bounds
//! `Bounds::Tuple([FiniteDomain(keys), range])` under `Sort::Function`

use warpspec_sema::{IntegerPolicy, hir::VarId, startup::CompilerInput};
use warpspec_value::canon::{CanonValue, Tree};

use super::sort::{Bounds, Sort, VarRepr, Width};
use super::stored::WORD_MEMBERS;
use crate::pipeline::admission::{DeclineReason, EncodingLimit};
use crate::pipeline::analysis::MAX_SET_BITS;
use crate::pipeline::options::{CompileOptions, LimitSource};
use crate::pipeline::specialize::sorts;
use crate::pipeline::symmetry::Group;

/// A sequence length or set cardinality no fact bounds
pub const OPEN_LEN: u32 = u32::MAX;

/// Integers a set may draw from for it to be a bitset. A wider range is held as its members,
/// since arithmetic makes integers no layout lists
const INT_SET_LIMIT: i128 = WORD_MEMBERS as i128;

/// Bits in a state word, which no packed leaf crosses
pub(super) const WORD_BITS: u64 = 64;

/// Capacity of a sparse set with no proven cardinality bound when `--set-cap` is not given
const DEFAULT_SET_CAP: u32 = 16;

/// Width of a handle into the interned arena
pub(super) const HANDLE_BITS: u32 = 32;

/// Width of TLC's integers
const TLC_INT_BITS: u32 = 32;

impl VarRepr {
    /// Whether any scalar leaf holds a handle, including inactive slots
    pub fn uses_intern(&self) -> bool {
        match self {
            Self::Interned => true,
            Self::Tuple(xs) => xs.iter().any(Self::uses_intern),
            Self::Record(fs) => fs.iter().any(|(_, f)| f.uses_intern()),
            Self::Function { range: elem, .. }
            | Self::Map { range: elem, .. }
            | Self::SparseSet { elem, .. }
            | Self::Seq { elem, .. } => elem.uses_intern(),
            Self::Bool | Self::Int { .. } | Self::Enum { .. } | Self::BitSet { .. } => false,
        }
    }
}

impl VarRepr {
    /// Whether some part is a set stored as more bits than a word has, which starts a word
    pub(super) fn holds_wide_set(&self) -> bool {
        match self {
            Self::BitSet { bits, .. } => u64::from(bits.bits()) > WORD_BITS,
            Self::Tuple(xs) => xs.iter().any(Self::holds_wide_set),
            Self::Record(fs) => fs.iter().any(|(_, f)| f.holds_wide_set()),
            Self::Function { range: elem, .. }
            | Self::Map { range: elem, .. }
            | Self::SparseSet { elem, .. }
            | Self::Seq { elem, .. } => elem.holds_wide_set(),
            Self::Bool | Self::Int { .. } | Self::Enum { .. } | Self::Interned => false,
        }
    }

    /// Whether some member of `group` may change a value stored so
    pub(super) fn moved(&self, group: &Group) -> bool {
        match self {
            Self::Bool | Self::Int { .. } => false,
            Self::Interned => true,
            Self::Enum { values: vs, .. } | Self::BitSet { universe: vs, .. } => group.moves(vs),
            Self::Function { keys: vs, range }
            | Self::Map {
                universe: vs,
                range,
            } => group.moves(vs) || range.moved(group),
            Self::SparseSet { elem, .. } | Self::Seq { elem, .. } => elem.moved(group),
            Self::Tuple(xs) => xs.iter().any(|x| x.moved(group)),
            Self::Record(fs) => fs.iter().any(|(_, x)| x.moved(group)),
        }
    }
}

/// Whether some value within `bounds` is a function whose domain changes. A VIEW holds none: its
/// key hashes a value's structure, and such a function is a sequence, a record or neither by the
/// domain it has at the time
pub(super) fn holds_map(bounds: &Bounds) -> bool {
    match bounds {
        Bounds::Map { .. } => true,
        Bounds::SeqLen { elem, .. } | Bounds::SetCap { elem, .. } => holds_map(elem),
        Bounds::Tuple(parts) => parts.iter().any(holds_map),
        Bounds::Record(fields) => fields.values().any(holds_map),
        Bounds::None | Bounds::IntRange { .. } | Bounds::FiniteDomain(_) | Bounds::Dynamic => false,
    }
}

/// The storage of a value of `sort` within `bounds` under `opts`, with its width
pub(crate) fn repr_of(
    sort: &Sort,
    bounds: &Bounds,
    opts: &CompileOptions,
    input: &CompilerInput<'_>,
    tree: &Tree,
    var: Option<VarId>,
) -> Result<(VarRepr, Width), DeclineReason> {
    let interned = || {
        if input.request.target().is_gpu() {
            return Err(DeclineReason::InternedHandle {
                variable: var.map(|v| (v, input.program.var_name(v).to_owned())),
            });
        }
        Ok((VarRepr::Interned, Width::new(HANDLE_BITS)))
    };
    match (sort, bounds) {
        (_, Bounds::Dynamic) => interned(),
        (Sort::Bottom, _) => Ok((
            VarRepr::Enum {
                values: Vec::new(),
                bits: Width::ZERO,
            },
            Width::ZERO,
        )),
        (Sort::Bool, _) => Ok((VarRepr::Bool, Width::new(1))),
        (
            Sort::Int,
            Bounds::IntRange {
                min,
                max,
                open_low,
                open_high,
            },
        ) => int_repr(
            (*min, *max),
            (*open_low, *open_high),
            opts,
            input.config.integers,
            var,
        ),
        (Sort::Int, _) => int_repr((0, 0), (true, true), opts, input.config.integers, var),
        (Sort::Dynamic, Bounds::FiniteDomain(_))
            if input.request.target().is_gpu()
                || input.plan.view.is_some()
                || opts.seq_words.is_some()
                || opts.no_auto_widen =>
        {
            interned()
        }
        (
            Sort::Str | Sort::Symbol | Sort::Model | Sort::Variants(_) | Sort::Dynamic,
            Bounds::FiniteDomain(values),
        ) => {
            let bits = Width::try_bits_for_count(values.len() as u64, var)?;
            Ok((
                VarRepr::Enum {
                    values: values.clone(),
                    bits,
                },
                bits,
            ))
        }
        // such a set may be one TLC cannot sort, which the arena holds as a value held whole.
        // Model values of several types have a register form, whose sets a state write checks
        (Sort::Set(e), Bounds::SetCap { elem, .. })
            if sorts::has_dynamic(e) && !orders_all(elem, tree) =>
        {
            interned()
        }
        (Sort::Function { dom, .. }, Bounds::Map { universe, .. })
            if sorts::has_dynamic(dom) && !tree.orders_all(universe) =>
        {
            interned()
        }
        (Sort::Set(s), Bounds::SetCap { max_len, elem }) => {
            if let Some(universe) = universe(s, elem, tree) {
                let bits = Width::new(u32::try_from(universe.len()).map_err(|_| limit(var))?);
                return Ok((VarRepr::BitSet { universe, bits }, bits));
            }
            let cap = match *max_len {
                OPEN_LEN => opts.set_cap.unwrap_or(DEFAULT_SET_CAP),
                n => n,
            };
            let (er, ew) = repr_of(s, elem, opts, input, tree, var)?;
            let len = Width::try_bits_for_count(u64::from(cap) + 1, var)?;
            let w = ew.try_mul(cap, var)?.try_add(len, var)?;
            Ok((
                VarRepr::SparseSet {
                    cap,
                    elem: Box::new(er),
                },
                w,
            ))
        }
        (Sort::Seq(s), Bounds::SeqLen { max_len, elem }) => {
            let (er, ew) = repr_of(s, elem, opts, input, tree, var)?;
            let max_len = match *max_len {
                OPEN_LEN => open_seq_len(ew, opts),
                n if opts.seq_cap_room => n
                    .checked_add(1)
                    .filter(|&v| v != OPEN_LEN)
                    .ok_or_else(|| limit(var))?,
                n => n,
            };
            let len = Width::try_bits_for_count(u64::from(max_len) + 1, var)?;
            let w = ew.try_mul(max_len, var)?.try_add(len, var)?;
            Ok((
                VarRepr::Seq {
                    max_len,
                    elem: Box::new(er),
                    word_bits: ew,
                },
                w,
            ))
        }
        (Sort::Tuple(ss), Bounds::Tuple(bs)) if ss.len() == bs.len() => {
            let mut parts = Vec::with_capacity(ss.len());
            let mut w = Width::ZERO;
            for (s, b) in ss.iter().zip(bs) {
                let (r, pw) = repr_of(s, b, opts, input, tree, var)?;
                w = w.try_add(pw, var)?;
                parts.push(r);
            }
            Ok((VarRepr::Tuple(parts), w))
        }
        (Sort::Record(ss), Bounds::Record(bs)) if ss.keys().eq(bs.keys()) => {
            let mut parts = Vec::with_capacity(ss.len());
            let mut w = Width::ZERO;
            for ((name, s), (_, b)) in ss.iter().zip(bs) {
                let (r, pw) = repr_of(s, b, opts, input, tree, var)?;
                w = w.try_add(pw, var)?;
                parts.push((name.clone(), r));
            }
            Ok((VarRepr::Record(parts), w))
        }
        (Sort::Function { range, .. }, Bounds::Tuple(bs)) => match bs.as_slice() {
            [Bounds::FiniteDomain(keys), rb] => {
                let (rr, rw) = repr_of(range, rb, opts, input, tree, var)?;
                let n = u32::try_from(keys.len()).map_err(|_| limit(var))?;
                Ok((
                    VarRepr::Function {
                        keys: keys.clone(),
                        range: Box::new(rr),
                    },
                    rw.try_mul(n, var)?,
                ))
            }
            _ => interned(),
        },
        (
            Sort::Function { range, .. },
            Bounds::Map {
                universe,
                range: rb,
            },
        ) => {
            let (rr, rw) = repr_of(range, rb, opts, input, tree, var)?;
            let n = u32::try_from(universe.len()).map_err(|_| limit(var))?;
            Ok((
                VarRepr::Map {
                    universe: tree.listed(universe),
                    range: Box::new(rr),
                },
                rw.try_mul(n, var)?.try_add(Width::new(n), var)?,
            ))
        }
        _ => interned(),
    }
}

pub(super) fn limit(var: Option<VarId>) -> DeclineReason {
    DeclineReason::LayoutLimit {
        var,
        why: "a domain has more members than a 32-bit count holds".into(),
    }
}

/// The elements an open sequence holds: as many as `--seq-words` 64-bit words fit, or one
/// word, two when one holds fewer than 8 elements
fn open_seq_len(elem: Width, opts: &CompileOptions) -> u32 {
    let per_word = match elem.bits() {
        0 => 64,
        b => 64 / b.min(64),
    };
    let words = opts.seq_words.unwrap_or(if per_word < 8 { 2 } else { 1 });
    per_word.saturating_mul(words).max(1)
}

/// Check a fixed compiled layout before packing any state.
pub(super) fn admit(
    name: &str,
    bounds: &Bounds,
    repr: &VarRepr,
    opts: &CompileOptions,
    integers: IntegerPolicy,
) -> Result<(), DeclineReason> {
    if !opts.no_auto_widen {
        return Ok(());
    }
    let limit = match (bounds, repr) {
        (
            Bounds::IntRange {
                open_low: false,
                open_high: false,
                ..
            },
            VarRepr::Int { bits, .. },
        ) if integers == IntegerPolicy::Math => {
            let available = opts.int_bits.unwrap_or(crate::DEFAULT_INT_BITS);
            (bits.bits() > available).then_some(EncodingLimit::Integer {
                source: LimitSource::of(opts.int_bits),
                bits: bits.bits(),
                available,
            })
        }
        (Bounds::SeqLen { max_len, .. }, VarRepr::Seq { word_bits, .. })
            if *max_len != OPEN_LEN =>
        {
            let available =
                open_seq_len(*word_bits, opts).saturating_add(u32::from(opts.seq_cap_room));
            (*max_len > available).then_some(EncodingLimit::Sequence {
                source: LimitSource::of(opts.seq_words),
                len: *max_len,
                available,
            })
        }
        (Bounds::SetCap { max_len, .. }, VarRepr::SparseSet { .. }) if *max_len != OPEN_LEN => {
            let len = *max_len;
            let available = opts.set_cap.unwrap_or(DEFAULT_SET_CAP);
            (len > available).then_some(EncodingLimit::Set {
                source: LimitSource::of(opts.set_cap),
                len,
                available,
            })
        }
        // a budget bounds what a variable itself is, not what a function's values are
        (Bounds::Map { .. }, _) | (_, VarRepr::Map { .. }) => None,
        _ => None,
    };
    match limit {
        Some(limit) => Err(DeclineReason::Encoding {
            name: name.to_owned(),
            limit,
        }),
        None => Ok(()),
    }
}

/// An integer's storage: its inferred range, with room past an open side
fn int_repr(
    (min, max): (i64, i64),
    (open_low, open_high): (bool, bool),
    opts: &CompileOptions,
    integers: IntegerPolicy,
    var: Option<VarId>,
) -> Result<(VarRepr, Width), DeclineReason> {
    let (tlc_lo, tlc_hi) = (i64::from(i32::MIN), i64::from(i32::MAX));
    let room = |bits: u32| (1i64 << bits.min(TLC_INT_BITS)) - 1;
    let span = room(opts.int_bits.unwrap_or(crate::DEFAULT_INT_BITS));
    let lo = match (open_low, integers == IntegerPolicy::Tlc32) {
        (false, _) => min,
        (true, true) => tlc_lo,
        (true, false) => min.saturating_sub(span),
    };
    let hi = match (open_high, integers == IntegerPolicy::Tlc32) {
        (false, _) => max,
        (true, true) => tlc_hi,
        (true, false) => max.saturating_add(span),
    };
    // the canonical state format has signed 32-bit leaves in both modes
    let (lo, hi) = (lo.clamp(tlc_lo, tlc_hi), hi.clamp(tlc_lo, tlc_hi));
    let count = u64::try_from(i128::from(hi) - i128::from(lo) + 1).map_err(|_| {
        DeclineReason::LayoutLimit {
            var,
            why: format!("integer range {lo}..{hi} is empty"),
        }
    })?;
    let bits = Width::try_bits_for_count(count, var)?;
    Ok((
        VarRepr::Int {
            min: lo,
            max: hi,
            bits,
        },
        bits,
    ))
}

/// Whether TLC orders every two values within `bounds`, as far as their listed parts tell
fn orders_all(bounds: &Bounds, tree: &Tree) -> bool {
    match bounds {
        Bounds::FiniteDomain(vs) => tree.orders_all(vs),
        Bounds::SeqLen { elem, .. } | Bounds::SetCap { elem, .. } => orders_all(elem, tree),
        Bounds::Tuple(parts) => parts.iter().all(|b| orders_all(b, tree)),
        Bounds::Record(fields) => fields.values().all(|b| orders_all(b, tree)),
        Bounds::Map { universe, range } => tree.orders_all(universe) && orders_all(range, tree),
        Bounds::None | Bounds::IntRange { .. } | Bounds::Dynamic => true,
    }
}

/// The members a set of this element sort and bounds can draw from, in TLC's order, when few
/// enough to keep one bit each
fn universe(sort: &Sort, elem: &Bounds, tree: &Tree) -> Option<Vec<CanonValue>> {
    match (sort, elem) {
        (Sort::Bool, _) => Some(vec![tree.bool(false), tree.bool(true)]),
        (_, Bounds::FiniteDomain(vs)) if vs.len() <= MAX_SET_BITS => Some(tree.listed(vs)),
        (
            Sort::Int,
            Bounds::IntRange {
                min,
                max,
                open_low: false,
                open_high: false,
            },
        ) if max >= min && i128::from(*max) - i128::from(*min) < INT_SET_LIMIT => (*min..=*max)
            .map(|i| i32::try_from(i).ok().map(|i| tree.int(i)))
            .collect(),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{OPEN_LEN, int_repr, open_seq_len};
    use crate::pipeline::options::CompileOptions;
    use crate::pipeline::schema::{VarRepr, Width};
    use warpspec_sema::IntegerPolicy;

    #[test]
    fn open_integers_take_room_or_tlc_range() {
        let opts = CompileOptions::default();
        let (r, w) = int_repr((0, 3), (false, true), &opts, IntegerPolicy::Math, None).unwrap();
        // 5 bits of room past 3: 0..=34, 35 values
        assert_eq!(
            r,
            VarRepr::Int {
                min: 0,
                max: 34,
                bits: Width::new(6)
            }
        );
        assert_eq!(w, Width::new(6));
        let (r, _) = int_repr((0, 3), (true, true), &opts, IntegerPolicy::Tlc32, None).unwrap();
        assert_eq!(
            r,
            VarRepr::Int {
                min: i64::from(i32::MIN),
                max: i64::from(i32::MAX),
                bits: Width::new(32)
            }
        );
    }

    #[test]
    fn open_sequences_fill_their_words() {
        let opts = CompileOptions::default();
        assert_eq!(open_seq_len(Width::new(4), &opts), 16);
        assert_eq!(open_seq_len(Width::new(10), &opts), 12);
        let three = CompileOptions {
            seq_words: Some(3),
            ..CompileOptions::default()
        };
        assert_eq!(open_seq_len(Width::new(8), &three), 24);
        assert_ne!(OPEN_LEN, 0);
    }
}
