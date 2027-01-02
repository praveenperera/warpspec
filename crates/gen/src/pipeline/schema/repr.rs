//! From the sort and bounds a hint gives a variable to its storage [`VarRepr`], with its
//! checked [`Width`] for the decision
//!
//! [`Bounds`] has no variant for a length or cardinality left open, so an open sequence
//! length or set cardinality is [`Size::Open`]; [`repr_of`] gives it the capacity the
//! options name (`--seq-words`, `--set-cap`). The compiled run checks every value against its
//! storage as it encodes it, so nothing here has to be proven

use warpspec_sema::{IntegerPolicy, hir::VarId, startup::CompilerInput};
use warpspec_value::canon::{CanonValue, Tree};

use super::sort::{Bounds, Size, Slots, Sort, VarRepr, Width};
use super::stored::WORD_MEMBERS;
use crate::pipeline::admission::{DeclineReason, EncodingLimit};
use crate::pipeline::analysis::MAX_SET_BITS;
use crate::pipeline::options::{CompileOptions, LimitSource};
use crate::pipeline::specialize::sorts;
use crate::pipeline::symmetry::Group;

/// Integers a set may draw from for it to be a bitset whatever its size. A wider range is a
/// bitset where its members would take more room
const INT_SET_LIMIT: i128 = WORD_MEMBERS as i128;

/// Bits in a state word, which no packed leaf crosses
pub(super) const WORD_BITS: u64 = 64;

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
            Self::Function { range: elem, .. } | Self::Seq { elem, .. } => elem.uses_intern(),
            Self::Map { range: elem, .. } | Self::SparseSet { elem, .. } => elem.uses_intern(),
            Self::Bool | Self::Int { .. } | Self::Enum { .. } | Self::BitSet { .. } => false,
        }
    }
}

impl VarRepr {
    /// This form with no slot narrower than the ones beside it, none where it has none
    pub(super) fn without_own_slots(&self) -> Self {
        let alike = |slots: &Slots<Self>| Slots::alike(slots.without_own_slots());
        match self {
            Self::Tuple(xs) => Self::Tuple(xs.iter().map(Self::without_own_slots).collect()),
            Self::Record(fs) => {
                Self::Record((fs.iter().map(|(n, f)| (n.clone(), f.without_own_slots()))).collect())
            }
            Self::Function { keys, range } => Self::Function {
                keys: keys.clone(),
                range: alike(range),
            },
            Self::Seq {
                max_len,
                fixed,
                elem,
                word_bits,
            } => Self::Seq {
                max_len: *max_len,
                fixed: *fixed,
                elem: alike(elem),
                word_bits: *word_bits,
            },
            Self::Map { universe, range } => Self::Map {
                universe: universe.clone(),
                range: Box::new(range.without_own_slots()),
            },
            Self::SparseSet { cap, elem } => Self::SparseSet {
                cap: *cap,
                elem: Box::new(elem.without_own_slots()),
            },
            Self::Bool
            | Self::Int { .. }
            | Self::Enum { .. }
            | Self::BitSet { .. }
            | Self::Interned => self.clone(),
        }
    }

    /// Whether this form of one slot is the kind of form `all` the slots share, with no part that
    /// holds more: the register sized for `all` then holds its values
    fn narrows(&self, all: &Self) -> bool {
        match (self, all) {
            (Self::Bool, Self::Bool)
            | (Self::Int { .. }, Self::Int { .. })
            | (Self::Enum { .. }, Self::Enum { .. })
            | (Self::BitSet { .. }, Self::BitSet { .. })
            | (Self::Interned, Self::Interned) => true,
            (
                Self::SparseSet { cap, elem },
                Self::SparseSet {
                    cap: most,
                    elem: all,
                },
            ) => cap <= most && elem.narrows(all),
            (
                Self::Seq { max_len, elem, .. },
                Self::Seq {
                    max_len: most,
                    elem: all,
                    ..
                },
            ) => max_len <= most && elem.narrows(all),
            (Self::Tuple(xs), Self::Tuple(all)) => {
                xs.len() == all.len() && xs.iter().zip(all).all(|(x, a)| x.narrows(a))
            }
            (Self::Record(xs), Self::Record(all)) => {
                xs.len() == all.len()
                    && (xs.iter().zip(all)).all(|((n, x), (m, a))| n == m && x.narrows(a))
            }
            (
                Self::Function { keys, range },
                Self::Function {
                    keys: same,
                    range: all,
                },
            ) => keys == same && range.narrows(all),
            (
                Self::Map { universe, range },
                Self::Map {
                    universe: same,
                    range: all,
                },
            ) => universe == same && range.narrows(all),
            (
                Self::Bool
                | Self::Int { .. }
                | Self::Enum { .. }
                | Self::BitSet { .. }
                | Self::SparseSet { .. }
                | Self::Seq { .. }
                | Self::Tuple(_)
                | Self::Record(_)
                | Self::Function { .. }
                | Self::Map { .. }
                | Self::Interned,
                _,
            ) => false,
        }
    }

    /// Whether some part is a set stored as more bits than a word has, which starts a word
    pub(super) fn holds_wide_set(&self) -> bool {
        match self {
            Self::BitSet { bits, .. } => u64::from(bits.bits()) > WORD_BITS,
            Self::Tuple(xs) => xs.iter().any(Self::holds_wide_set),
            Self::Record(fs) => fs.iter().any(|(_, f)| f.holds_wide_set()),
            Self::Function { range: elem, .. } | Self::Seq { elem, .. } => elem.holds_wide_set(),
            Self::Map { range: elem, .. } | Self::SparseSet { elem, .. } => elem.holds_wide_set(),
            Self::Bool | Self::Int { .. } | Self::Enum { .. } | Self::Interned => false,
        }
    }

    /// Whether some member of `group` may change a value stored so
    pub(super) fn moved(&self, group: &Group) -> bool {
        match self {
            Self::Bool | Self::Int { .. } => false,
            Self::Interned => true,
            Self::Enum { values: vs, .. } | Self::BitSet { universe: vs, .. } => group.moves(vs),
            Self::Function { keys: vs, range } => group.moves(vs) || range.moved(group),
            Self::Map {
                universe: vs,
                range,
            } => group.moves(vs) || range.moved(group),
            Self::SparseSet { elem, .. } => elem.moved(group),
            Self::Seq { elem, .. } => elem.moved(group),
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
        Bounds::SeqLen { elem, .. } | Bounds::Function { range: elem, .. } => holds_map(elem),
        Bounds::SetCap { elem, .. } => holds_map(elem),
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
            let cap = match opts.no_auto_widen && max_len.is_open() {
                true => opts.set_room(),
                false => max_len.guessed(opts.set_room()),
            };
            let (er, ew) = repr_of(s, elem, opts, input, tree, var)?;
            let len = Width::try_bits_for_count(u64::from(cap) + 1, var)?;
            let w = ew.try_mul(cap, var)?.try_add(len, var)?;
            // the bits hold every set, so they end a run of guesses whatever room they take
            let listed = (!(opts.wider.set_range && max_len.is_open())).then_some(w);
            if let Some(universe) = integers(s, elem, tree, listed) {
                let bits = Width::new(u32::try_from(universe.len()).map_err(|_| limit(var))?);
                return Ok((VarRepr::BitSet { universe, bits }, bits));
            }
            Ok((
                VarRepr::SparseSet {
                    cap,
                    elem: Box::new(er),
                },
                w,
            ))
        }
        (
            Sort::Seq(s),
            Bounds::SeqLen {
                max_len,
                fixed,
                elem,
            },
        ) => {
            let (er, ew) = slots_of(s, elem, opts, input, tree, var)?;
            // an element past a CONSTRAINT's cap has another length than the others
            let fixed = *fixed && !opts.cap_room();
            let max_len = match *max_len {
                Size::Open { .. } if opts.no_auto_widen => open_seq_len(ew, opts),
                Size::Open { .. } => max_len.guessed(open_seq_len(ew, opts)),
                Size::Within(n) if opts.cap_room() => n
                    .checked_add(1)
                    .filter(|&v| v != u32::MAX)
                    .ok_or_else(|| limit(var))?,
                Size::Within(n) => n,
            };
            let len = length_width(max_len, fixed, var)?;
            let w = ew.try_mul(max_len, var)?.try_add(len, var)?;
            Ok((
                VarRepr::Seq {
                    max_len,
                    fixed,
                    elem: er,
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
        (Sort::Function { range, .. }, Bounds::Function { keys, range: rb }) => {
            let (rr, rw) = slots_of(range, rb, opts, input, tree, var)?;
            let n = u32::try_from(keys.len()).map_err(|_| limit(var))?;
            Ok((
                VarRepr::Function {
                    keys: keys.clone(),
                    range: rr,
                },
                rw.try_mul(n, var)?,
            ))
        }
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

/// The storage of slots of `sort` within `bounds`, with the width of the form all share
fn slots_of(
    sort: &Sort,
    bounds: &Slots<Bounds>,
    opts: &CompileOptions,
    input: &CompilerInput<'_>,
    tree: &Tree,
    var: Option<VarId>,
) -> Result<(Slots<VarRepr>, Width), DeclineReason> {
    let of = |bounds: &Bounds| repr_of(sort, bounds, opts, input, tree, var);
    let (all, width) = of(bounds)?;
    let slots = match bounds.own() {
        // a handle is as wide whatever it holds
        Some(own) if all != VarRepr::Interned => {
            let narrowed = |b: &Bounds| {
                let (own, _) = of(b)?;
                Ok(match own.narrows(&all) {
                    true => own,
                    false => all.clone(),
                })
            };
            let own = own
                .iter()
                .map(narrowed)
                .collect::<Result<_, DeclineReason>>()?;
            Slots::each(all, own)
        }
        _ => Slots::alike(all),
    };
    Ok((slots, width))
}

/// The bits a state stores the length of a sequence of at most `max_len` elements in, none where
/// every sequence has that many
pub(in crate::pipeline) fn length_width(
    max_len: u32,
    fixed: bool,
    var: Option<VarId>,
) -> Result<Width, DeclineReason> {
    match fixed {
        true => Ok(Width::ZERO),
        false => Width::try_bits_for_count(u64::from(max_len) + 1, var),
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
    let words = opts.seq_room().unwrap_or(if per_word < 8 { 2 } else { 1 });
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
            let available = opts.int_room();
            (bits.bits() > available).then_some(EncodingLimit::Integer {
                source: LimitSource::of(opts.int_bits),
                bits: bits.bits(),
                available,
            })
        }
        (
            Bounds::SeqLen {
                max_len: Size::Within(len),
                ..
            },
            VarRepr::Seq { word_bits, .. },
        ) => {
            let available =
                open_seq_len(*word_bits, opts).saturating_add(u32::from(opts.cap_room()));
            (*len > available).then_some(EncodingLimit::Sequence {
                source: LimitSource::of(opts.seq_words),
                len: *len,
                available,
            })
        }
        (
            Bounds::SetCap {
                max_len: Size::Within(len),
                ..
            },
            VarRepr::SparseSet { .. },
        ) => {
            let len = *len;
            let available = opts.set_room();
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
    let span = room(opts.int_room());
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

/// Whether the integers within `elem` are few enough that a set of them can have one bit for each
pub(super) fn bits_hold(elem: &Bounds) -> bool {
    range_of(elem).is_some()
}

/// The least and greatest integer within `elem` where a set can have one bit for each
fn range_of(elem: &Bounds) -> Option<(i64, i64)> {
    let &Bounds::IntRange {
        min,
        max,
        open_low: false,
        open_high: false,
    } = elem
    else {
        return None;
    };
    let count = usize::try_from(max.checked_sub(min)?.checked_add(1)?).ok()?;
    (count <= MAX_SET_BITS).then_some((min, max))
}

/// Every integer within `elem` where a set is to have one bit for each: where that takes less
/// room than `listed`, which the members themselves would take, or whatever it takes without one
fn integers(
    sort: &Sort,
    elem: &Bounds,
    tree: &Tree,
    listed: Option<Width>,
) -> Option<Vec<CanonValue>> {
    let (Sort::Int, Some((min, max))) = (sort, range_of(elem)) else {
        return None;
    };
    if listed.is_some_and(|w| i64::from(w.bits()) <= max - min + 1) {
        return None;
    }
    (min..=max)
        .map(|i| i32::try_from(i).ok().map(|i| tree.int(i)))
        .collect()
}

/// Whether TLC orders every two values within `bounds`, as far as their listed parts tell
fn orders_all(bounds: &Bounds, tree: &Tree) -> bool {
    match bounds {
        Bounds::FiniteDomain(vs) => tree.orders_all(vs),
        Bounds::SetCap { elem, .. } => orders_all(elem, tree),
        Bounds::SeqLen { elem: slots, .. } | Bounds::Function { range: slots, .. } => {
            let keys = match bounds {
                Bounds::Function { keys, .. } => tree.orders_all(keys),
                _ => true,
            };
            let own = slots.own().unwrap_or_default();
            keys && orders_all(slots, tree) && own.iter().all(|b| orders_all(b, tree))
        }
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
    use super::{int_repr, open_seq_len};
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
    }
}
