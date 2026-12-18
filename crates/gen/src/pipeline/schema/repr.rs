//! From the solved covers to the three layout types, each chosen once: the
//! mathematical [`Sort`], the [`Bounds`], and the storage [`VarRepr`] with its checked
//! [`Width`]
//!
//! [`Bounds`] has no variant for a length or cardinality left open, so an open sequence
//! length or set cardinality is [`OPEN_LEN`]; [`repr_of`] gives it the capacity the
//! options name (`--seq-words`, `--set-cap`), which the compiled runtime checks as it encodes.
//! A function's bounds are `Bounds::Tuple([FiniteDomain(keys), range])` under
//! `Sort::Function`, since [`Bounds`] has no function variant either

use std::collections::{BTreeMap, HashSet};

use warpspec_sema::hir::VarId;
use warpspec_value::canon::{CanonValue, CheckedSet, Node, Tree};

use crate::pipeline::analysis::{Cover, Iv};
use crate::pipeline::types::{
    Bounds, CompileOptions, CompileTarget, DeclineReason, Sort, VarRepr, Width,
};

/// A sequence length or set cardinality no fact bounds
pub const OPEN_LEN: u32 = u32::MAX;

/// Members of a set's element universe up to which a set is a bitset: its mask is one leaf, and
/// a leaf never spans two 64-bit words
const BITSET_LIMIT: u64 = WORD_BITS;

/// Bits in a state word, which no packed leaf crosses
const WORD_BITS: u64 = 64;

/// Capacity of a sparse set with no proven cardinality bound when `--set-cap` is not given
const DEFAULT_SET_CAP: u32 = 16;

/// Width of a handle into the interned arena
const HANDLE_BITS: u32 = 32;

/// Width of TLC's integers
const TLC_INT_BITS: u32 = 32;

/// The kind of a canonical value, which decides its sort
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Bool,
    Int,
    Str,
    Model,
    Set,
    Seq,
    Rec,
    Fun,
}

fn kind(v: &CanonValue) -> Kind {
    match v.node() {
        Node::Bool(_) => Kind::Bool,
        Node::Int(_) => Kind::Int,
        Node::Str(_) => Kind::Str,
        Node::Model(_) => Kind::Model,
        Node::Set(_) => Kind::Set,
        Node::Seq(_) => Kind::Seq,
        Node::Rec(_) => Kind::Rec,
        Node::Fun(_) => Kind::Fun,
    }
}

/// The sort and bounds of every value a cover holds
pub(crate) fn project(c: &Cover, tree: &Tree) -> (Sort, Bounds) {
    match c {
        Cover::Exact(vs) => exact(vs, tree),
        Cover::Int(iv) => (Sort::Int, int_bounds(*iv)),
        Cover::Seq { len, elem } => {
            let (s, b) = elem_of(elem.as_deref(), tree);
            (
                Sort::Seq(Box::new(s)),
                Bounds::SeqLen {
                    max_len: size_bound(*len),
                    elem: Box::new(b),
                },
            )
        }
        Cover::Set { card, elem } => {
            let (s, b) = elem_of(elem.as_deref(), tree);
            // a set holds each member once, so it is never larger than its universe
            let universe = match elem.as_deref() {
                Some(e) => e.count(),
                None => Some(0),
            };
            let max_len = match universe.and_then(|u| u32::try_from(u).ok()) {
                Some(u) => size_bound(*card).min(u),
                None => size_bound(*card),
            };
            (
                Sort::Set(Box::new(s)),
                Bounds::SetCap {
                    max_len,
                    elem: Box::new(b),
                },
            )
        }
    }
}

fn int_bounds(iv: Iv) -> Bounds {
    Bounds::IntRange {
        min: iv.lo,
        max: iv.hi,
        open_low: iv.open_lo,
        open_high: iv.open_hi,
    }
}

fn size_bound(iv: Iv) -> u32 {
    match iv.open_hi {
        true => OPEN_LEN,
        false => u32::try_from(iv.hi)
            .ok()
            .filter(|&n| n != OPEN_LEN)
            .unwrap_or(OPEN_LEN),
    }
}

fn elem_of(elem: Option<&Cover>, tree: &Tree) -> (Sort, Bounds) {
    match elem {
        Some(e) => project(e, tree),
        None => (Sort::Bottom, Bounds::None),
    }
}

/// `vals` once each in TLC's order, none when two are not comparable
fn tlc_sorted(tree: &Tree, vals: &[CanonValue]) -> Option<Vec<CanonValue>> {
    let mut seen = HashSet::new();
    let distinct: Vec<CanonValue> = vals.iter().filter(|v| seen.insert(*v)).cloned().collect();
    CheckedSet::sorted(tree, distinct)
        .ok()
        .map(|s| s.members().to_vec())
}

fn dynamic_shape() -> (Sort, Bounds) {
    (Sort::Dynamic, Bounds::Dynamic)
}

/// The parts of each compound value of one kind, pooled
fn parts(vs: &[CanonValue]) -> Vec<&[CanonValue]> {
    vs.iter()
        .filter_map(|v| match v.node() {
            Node::Set(xs) | Node::Seq(xs) => Some(xs),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        })
        .collect()
}

/// The sort and bounds of exactly the values `vs`
fn exact(vs: &[CanonValue], tree: &Tree) -> (Sort, Bounds) {
    let Some(first) = vs.first() else {
        return (Sort::Bottom, Bounds::None);
    };
    let k = kind(first);
    if vs.iter().any(|v| kind(v) != k) {
        return dynamic_shape();
    }
    let finite = |sort: Sort| match tlc_sorted(tree, vs) {
        Some(ds) => (sort, Bounds::FiniteDomain(ds)),
        None => dynamic_shape(),
    };
    match k {
        Kind::Bool => finite(Sort::Bool),
        Kind::Str => finite(Sort::Str),
        Kind::Model => finite(Sort::Model),
        Kind::Int => {
            let ints = vs.iter().filter_map(|v| match v.node() {
                Node::Int(i) => Some(i64::from(i)),
                Node::Bool(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => None,
            });
            let (lo, hi) = ints.fold((i64::MAX, i64::MIN), |(l, h), i| (l.min(i), h.max(i)));
            (Sort::Int, int_bounds(Iv::closed(lo, hi)))
        }
        Kind::Set => {
            let ps = parts(vs);
            let max = ps.iter().map(|p| p.len()).max().unwrap_or(0);
            let members: Vec<CanonValue> = ps.iter().flat_map(|p| p.iter().cloned()).collect();
            let (s, b) = exact(&members, tree);
            (
                Sort::Set(Box::new(s)),
                Bounds::SetCap {
                    max_len: count(max),
                    elem: Box::new(b),
                },
            )
        }
        Kind::Seq => {
            let ps = parts(vs);
            let lens: HashSet<usize> = ps.iter().map(|p| p.len()).collect();
            let max = lens.iter().copied().max().unwrap_or(0);
            if lens.len() == 1 && max > 0 {
                // one length throughout: a tuple where its positions differ in sort
                let positions: Vec<(Sort, Bounds)> = (0..max)
                    .map(|i| {
                        let at: Vec<CanonValue> = ps.iter().map(|p| p[i].clone()).collect();
                        exact(&at, tree)
                    })
                    .collect();
                if positions.windows(2).any(|w| w[0].0 != w[1].0) {
                    let (sorts, bounds) = positions.into_iter().unzip();
                    return (Sort::Tuple(sorts), Bounds::Tuple(bounds));
                }
            }
            let elems: Vec<CanonValue> = ps.iter().flat_map(|p| p.iter().cloned()).collect();
            let (s, b) = exact(&elems, tree);
            (
                Sort::Seq(Box::new(s)),
                Bounds::SeqLen {
                    max_len: count(max),
                    elem: Box::new(b),
                },
            )
        }
        Kind::Rec => {
            let mut shape: Option<Vec<String>> = None;
            let mut by_field: BTreeMap<String, Vec<CanonValue>> = BTreeMap::new();
            for v in vs {
                let Node::Rec(fs) = v.node() else {
                    return dynamic_shape();
                };
                let names: Vec<String> = fs.iter().map(|(n, _)| n.as_str().to_string()).collect();
                match &shape {
                    Some(s) if *s != names => return dynamic_shape(),
                    Some(_) => {}
                    None => shape = Some(names),
                }
                for (n, x) in fs {
                    by_field
                        .entry(n.as_str().to_string())
                        .or_default()
                        .push(x.clone());
                }
            }
            let mut sorts = BTreeMap::new();
            let mut bounds = BTreeMap::new();
            for (n, xs) in by_field {
                let (s, b) = exact(&xs, tree);
                sorts.insert(n.clone(), s);
                bounds.insert(n, b);
            }
            (Sort::Record(sorts), Bounds::Record(bounds))
        }
        Kind::Fun => {
            let mut keys: Option<Vec<CanonValue>> = None;
            let mut ranges: Vec<CanonValue> = Vec::new();
            for v in vs {
                let Node::Fun(graph) = v.node() else {
                    return dynamic_shape();
                };
                let ks: Vec<CanonValue> = graph.iter().map(|(k, _)| k.clone()).collect();
                match &keys {
                    Some(prev) if *prev != ks => return dynamic_shape(),
                    Some(_) => {}
                    None => keys = Some(ks),
                }
                ranges.extend(graph.iter().map(|(_, x)| x.clone()));
            }
            let keys = keys.unwrap_or_default();
            let Some(sorted) = tlc_sorted(tree, &keys) else {
                return dynamic_shape();
            };
            let (dom, _) = exact(&keys, tree);
            let (range, rb) = exact(&ranges, tree);
            (
                Sort::Function {
                    dom: Box::new(dom),
                    range: Box::new(range),
                },
                Bounds::Tuple(vec![Bounds::FiniteDomain(sorted), rb]),
            )
        }
    }
}

fn count(n: usize) -> u32 {
    u32::try_from(n)
        .ok()
        .filter(|&n| n != OPEN_LEN)
        .unwrap_or(OPEN_LEN)
}

/// Whether a value of this sort and these bounds has no packed shape anywhere inside it
fn dynamic(sort: &Sort, bounds: &Bounds) -> bool {
    match (sort, bounds) {
        (Sort::Dynamic, _) | (_, Bounds::Dynamic) => true,
        (Sort::Str | Sort::Model, Bounds::FiniteDomain(_)) => false,
        (Sort::Str | Sort::Model, _) => true,
        (Sort::Set(s), Bounds::SetCap { elem, .. })
        | (Sort::Seq(s), Bounds::SeqLen { elem, .. }) => dynamic(s, elem),
        (Sort::Tuple(ss), Bounds::Tuple(bs)) => {
            ss.len() != bs.len() || ss.iter().zip(bs).any(|(s, b)| dynamic(s, b))
        }
        (Sort::Record(ss), Bounds::Record(bs)) => {
            ss.len() != bs.len() || ss.iter().zip(bs).any(|((_, s), (_, b))| dynamic(s, b))
        }
        (Sort::Function { range, .. }, Bounds::Tuple(bs)) => match bs.as_slice() {
            [Bounds::FiniteDomain(_), r] => dynamic(range, r),
            _ => true,
        },
        (Sort::Bottom | Sort::Bool | Sort::Int, _) => false,
        _ => true,
    }
}

/// The storage of a value of `sort` within `bounds` under `opts`, with its width
pub(crate) fn repr_of(
    sort: &Sort,
    bounds: &Bounds,
    opts: &CompileOptions,
    target: CompileTarget,
    tree: &Tree,
    var: Option<VarId>,
) -> Result<(VarRepr, Width), DeclineReason> {
    if dynamic(sort, bounds) {
        if target.is_gpu() {
            return Err(DeclineReason::LayoutLimit {
                var,
                why: "a value with no packed shape needs the CPU's interned arena".into(),
            });
        }
        return Ok((VarRepr::Interned, Width::new(HANDLE_BITS)));
    }
    match (sort, bounds) {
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
        ) => int_repr((*min, *max), (*open_low, *open_high), opts, var),
        (Sort::Int, _) => int_repr((0, 0), (true, true), opts, var),
        (Sort::Str | Sort::Model, Bounds::FiniteDomain(values)) => {
            let bits = Width::try_bits_for_count(values.len() as u64, var)?;
            Ok((
                VarRepr::Enum {
                    values: values.clone(),
                    bits,
                },
                bits,
            ))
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
            let (er, ew) = repr_of(s, elem, opts, target, tree, var)?;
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
            let (er, ew) = repr_of(s, elem, opts, target, tree, var)?;
            let max_len = match *max_len {
                OPEN_LEN => open_seq_len(ew, opts),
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
        (Sort::Tuple(ss), Bounds::Tuple(bs)) => {
            let mut parts = Vec::with_capacity(ss.len());
            let mut w = Width::ZERO;
            for (s, b) in ss.iter().zip(bs) {
                let (r, pw) = repr_of(s, b, opts, target, tree, var)?;
                w = w.try_add(pw, var)?;
                parts.push(r);
            }
            Ok((VarRepr::Tuple(parts), w))
        }
        (Sort::Record(ss), Bounds::Record(bs)) => {
            let mut parts = Vec::with_capacity(ss.len());
            let mut w = Width::ZERO;
            for ((name, s), (_, b)) in ss.iter().zip(bs) {
                let (r, pw) = repr_of(s, b, opts, target, tree, var)?;
                w = w.try_add(pw, var)?;
                parts.push((name.clone(), r));
            }
            Ok((VarRepr::Record(parts), w))
        }
        (Sort::Function { range, .. }, Bounds::Tuple(bs)) => match bs.as_slice() {
            [Bounds::FiniteDomain(keys), rb] => {
                let (rr, rw) = repr_of(range, rb, opts, target, tree, var)?;
                let n = u32::try_from(keys.len()).map_err(|_| limit(var))?;
                Ok((
                    VarRepr::Function {
                        keys: keys.clone(),
                        range: Box::new(rr),
                    },
                    rw.try_mul(n, var)?,
                ))
            }
            _ => Ok((VarRepr::Interned, Width::new(HANDLE_BITS))),
        },
        _ => Ok((VarRepr::Interned, Width::new(HANDLE_BITS))),
    }
}

fn limit(var: Option<VarId>) -> DeclineReason {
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

/// An integer's storage: its proven range, with room past an open side
fn int_repr(
    (min, max): (i64, i64),
    (open_low, open_high): (bool, bool),
    opts: &CompileOptions,
    var: Option<VarId>,
) -> Result<(VarRepr, Width), DeclineReason> {
    let (tlc_lo, tlc_hi) = (i64::from(i32::MIN), i64::from(i32::MAX));
    let room = |bits: u32| (1i64 << bits.min(TLC_INT_BITS)) - 1;
    let span = room(opts.int_bits.unwrap_or(crate::DEFAULT_INT_BITS));
    let lo = match (open_low, opts.tlc_ints) {
        (false, _) => min,
        (true, true) => tlc_lo,
        (true, false) => min.saturating_sub(span),
    };
    let hi = match (open_high, opts.tlc_ints) {
        (false, _) => max,
        (true, true) => tlc_hi,
        (true, false) => max.saturating_add(span),
    };
    // TLC holds no integer past 32 bits
    let (lo, hi) = (lo.clamp(tlc_lo, tlc_hi), hi.clamp(tlc_lo, tlc_hi));
    let count = u64::try_from(i128::from(hi) - i128::from(lo) + 1).map_err(|_| {
        DeclineReason::LayoutLimit {
            var,
            why: format!("integer range {lo}..{hi} is empty"),
        }
    })?;
    let bits = Width::try_bits_for_count(count, var)?;
    Ok((VarRepr::Int { min: lo, bits }, bits))
}

/// The members a set of this element sort and bounds can draw from, in TLC's order, when few
/// enough to keep one bit each
fn universe(sort: &Sort, elem: &Bounds, tree: &Tree) -> Option<Vec<CanonValue>> {
    match (sort, elem) {
        (Sort::Bool | Sort::Str | Sort::Model, Bounds::FiniteDomain(vs))
            if vs.len() as u64 <= BITSET_LIMIT =>
        {
            Some(vs.clone())
        }
        (
            Sort::Int,
            Bounds::IntRange {
                min,
                max,
                open_low: false,
                open_high: false,
            },
        ) if max >= min && i128::from(*max) - i128::from(*min) < i128::from(BITSET_LIMIT) => (*min
            ..=*max)
            .map(|i| i32::try_from(i).ok().map(|i| tree.int(i)))
            .collect(),
        _ => None,
    }
}

/// The bit just past `r`'s packed leaves when its first leaf goes at bit `at` or after
///
/// The leaves are placed in the order the lowering reads them (a sequence's or sparse set's
/// count before its elements, a function's range once per key, a tuple's or record's parts in
/// order), and a leaf that does not fit in what is left of its 64-bit word starts the next
/// one, so no leaf ever spans two words
pub(crate) fn place(r: &VarRepr, at: u64, var: Option<VarId>) -> Result<u64, DeclineReason> {
    let leaf = |bits: u32| place_leaf(at, bits, var);
    let repeat = |elem: &VarRepr, n: u32, from: u64| repeat(elem, n, from, var);
    match r {
        VarRepr::Bool => leaf(1),
        VarRepr::Int { bits, .. } | VarRepr::Enum { bits, .. } | VarRepr::BitSet { bits, .. } => {
            leaf(bits.bits())
        }
        VarRepr::Interned => leaf(HANDLE_BITS),
        VarRepr::Tuple(parts) => parts.iter().try_fold(at, |end, p| place(p, end, var)),
        VarRepr::Record(fields) => fields.iter().try_fold(at, |end, (_, p)| place(p, end, var)),
        VarRepr::Function { keys, range } => {
            let n = u32::try_from(keys.len()).map_err(|_| limit(var))?;
            repeat(range, n, at)
        }
        VarRepr::Seq { max_len, elem, .. } => {
            repeat(elem, *max_len, leaf(count_bits(*max_len, var)?)?)
        }
        VarRepr::SparseSet { cap, elem } => repeat(elem, *cap, leaf(count_bits(*cap, var)?)?),
    }
}

/// The bit just past `n` copies of `elem` placed one after another from bit `from`
///
/// Where an element ends depends only on where in its word it starts, so the starts repeat
/// within [`WORD_BITS`] + 1 elements and every later cycle advances by the same number of
/// bits; the run is placed in time bounded by the word size, not by `n`
fn repeat(elem: &VarRepr, n: u32, from: u64, var: Option<VarId>) -> Result<u64, DeclineReason> {
    const PHASES: usize = WORD_BITS as usize;
    let mut seen: [Option<(u32, u64)>; PHASES] = [None; PHASES];
    let mut end = from;
    let mut i = 0;
    while i < n {
        let phase = (end % WORD_BITS) as usize;
        if let Some((j, was)) = seen[phase] {
            let period = i - j;
            let cycles = (n - i) / period;
            end = u64::from(cycles)
                .checked_mul(end - was)
                .and_then(|d| end.checked_add(d))
                .ok_or_else(|| limit(var))?;
            // fewer than one period is left, which no longer repeats a start
            for _ in i + cycles * period..n {
                end = place(elem, end, var)?;
            }
            return Ok(end);
        }
        seen[phase] = Some((i, end));
        end = place(elem, end, var)?;
        i += 1;
    }
    Ok(end)
}

/// The bit just past a leaf of `bits` bits placed at `at` or at the start of the next word
fn place_leaf(at: u64, bits: u32, var: Option<VarId>) -> Result<u64, DeclineReason> {
    let bits = u64::from(bits);
    if bits == 0 {
        return Ok(at);
    }
    if bits > WORD_BITS {
        return Err(DeclineReason::LayoutLimit {
            var,
            why: format!("a {bits}-bit part is wider than a state word"),
        });
    }
    let start = match at % WORD_BITS + bits > WORD_BITS {
        true => at.checked_next_multiple_of(WORD_BITS),
        false => Some(at),
    };
    start
        .and_then(|s| s.checked_add(bits))
        .ok_or_else(|| limit(var))
}

/// The width of a count from 0 to `max`
fn count_bits(max: u32, var: Option<VarId>) -> Result<u32, DeclineReason> {
    Width::try_bits_for_count(u64::from(max) + 1, var).map(Width::bits)
}

#[cfg(test)]
mod tests {
    use super::{OPEN_LEN, int_repr, open_seq_len, place};
    use crate::pipeline::types::{CompileOptions, VarRepr, Width};

    /// Placement one element at a time, the rule `place` must agree with
    fn naive(r: &VarRepr, at: u64) -> u64 {
        let leaf = |at: u64, bits: u64| match bits {
            0 => at,
            _ if at % 64 + bits > 64 => at.next_multiple_of(64) + bits,
            _ => at + bits,
        };
        match r {
            VarRepr::Bool => leaf(at, 1),
            VarRepr::Int { bits, .. } => leaf(at, u64::from(bits.bits())),
            VarRepr::Tuple(parts) => parts.iter().fold(at, |end, p| naive(p, end)),
            VarRepr::SparseSet { cap, elem } => {
                let count = u64::from(32 - cap.leading_zeros());
                (0..*cap).fold(leaf(at, count), |end, _| naive(elem, end))
            }
            _ => unreachable!("only the shapes these tests build"),
        }
    }

    fn int(bits: u32) -> VarRepr {
        VarRepr::Int {
            min: 0,
            bits: Width::new(bits),
        }
    }

    #[test]
    fn repeated_elements_place_as_one_at_a_time() {
        let shapes = [
            int(3),
            int(0),
            int(64),
            VarRepr::Tuple(vec![int(5), VarRepr::Bool, int(17)]),
            VarRepr::SparseSet {
                cap: 3,
                elem: Box::new(int(7)),
            },
        ];
        for elem in &shapes {
            for cap in [0, 1, 2, 20, 21, 22, 63, 64, 65, 1000, 4097] {
                for at in [0, 5, 63, 64, 130] {
                    let set = VarRepr::SparseSet {
                        cap,
                        elem: Box::new(elem.clone()),
                    };
                    assert_eq!(
                        place(&set, at, None).unwrap(),
                        naive(&set, at),
                        "{elem:?} x {cap} from {at}"
                    );
                }
            }
        }
    }

    #[test]
    fn huge_runs_place_without_walking_every_element() {
        // a 32-bit count fills bits 0..32, then 3-bit elements: 10 fill the first word to
        // bit 62 and every later word holds 21, the last word holding the rest
        let set = VarRepr::SparseSet {
            cap: u32::MAX,
            elem: Box::new(int(3)),
        };
        let rest = u64::from(u32::MAX) - 10;
        let whole = rest / 21;
        let tail = rest % 21;
        let end = 64 + whole * 64 + tail * 3;
        assert_eq!(place(&set, 0, None).unwrap(), end);
        // a run nested in a run multiplies past what the placement counts in
        let nested = VarRepr::SparseSet {
            cap: u32::MAX,
            elem: Box::new(VarRepr::SparseSet {
                cap: u32::MAX,
                elem: Box::new(int(64)),
            }),
        };
        assert!(place(&nested, 0, None).is_err());
    }

    #[test]
    fn open_integers_take_room_or_tlc_range() {
        let opts = CompileOptions::default();
        let (r, w) = int_repr((0, 3), (false, true), &opts, None).unwrap();
        // 5 bits of room past 3: 0..=34, 35 values
        assert_eq!(
            r,
            VarRepr::Int {
                min: 0,
                bits: Width::new(6)
            }
        );
        assert_eq!(w, Width::new(6));
        let tlc = CompileOptions {
            tlc_ints: true,
            ..CompileOptions::default()
        };
        let (r, _) = int_repr((0, 3), (true, true), &tlc, None).unwrap();
        assert_eq!(
            r,
            VarRepr::Int {
                min: i64::from(i32::MIN),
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
