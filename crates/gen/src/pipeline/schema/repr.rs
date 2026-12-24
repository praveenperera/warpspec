//! From the solved covers to the three layout types, each chosen once: the
//! mathematical [`Sort`], the [`Bounds`], and the storage [`VarRepr`] with its checked
//! [`Width`]
//!
//! [`Bounds`] has no variant for a length or cardinality left open, so an open sequence
//! length or set cardinality is [`OPEN_LEN`]; [`repr_of`] gives it the capacity the
//! options name (`--seq-words`, `--set-cap`), which the compiled runtime checks as it encodes.
//! A function on one domain throughout has the bounds
//! `Bounds::Tuple([FiniteDomain(keys), range])` under `Sort::Function`; functions whose
//! domains differ are a [`Bounds::Map`] where the state can hold them so ([`Maps`])

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use warpspec_sema::{IntegerPolicy, hir::VarId, startup::CompilerInput};
use warpspec_value::canon::{CanonValue, CheckedSet, Node, Tree};

use crate::pipeline::analysis::{Cover, Iv, Keyed, Keys};
use crate::pipeline::lower::rep::MAX_UNIVERSE;
use crate::pipeline::specialize::sorts;
use crate::pipeline::types::{
    Bounds, CompileOptions, DeclineReason, EncodingLimit, Sort, VarRepr, Width,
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

/// How functions whose domains differ are held where a value stands
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Maps {
    /// As the keys present and a value slot for each key any of them has
    Stored,
    /// As a value of varying shape, behind a handle. A set's members are held so, since the
    /// registers keep them in TLC's order and two such functions have none there, and so is
    /// any value under SYMMETRY, whose permutations rename keys, or on a GPU
    Interned,
}

impl Maps {
    /// How a state of `input` holds them
    pub(crate) fn of(input: &CompilerInput<'_>) -> Self {
        match input.plan.symmetry.is_some() || input.request.target().is_gpu() {
            true => Maps::Interned,
            false => Maps::Stored,
        }
    }
}

/// The sort and bounds of every value a cover holds, functions on differing domains as `maps`
/// says
pub(crate) fn project(c: &Cover, tree: &Tree, maps: Maps) -> (Sort, Bounds) {
    match c {
        Cover::Exact(vs) | Cover::Atoms(vs) => exact(vs, tree, maps),
        Cover::Keyed(rows) => keyed(rows, tree, maps),
        Cover::Int(iv) => (Sort::Int, int_bounds(*iv)),
        Cover::Seq { len, elem } => {
            let (s, b) = elem_of(elem.as_deref(), tree, maps);
            (
                Sort::Seq(Box::new(s)),
                Bounds::SeqLen {
                    max_len: size_bound(*len),
                    elem: Box::new(b),
                },
            )
        }
        Cover::Set { card, elem } => {
            let (s, b) = match elem_of(elem.as_deref(), tree, Maps::Interned) {
                (Sort::Dynamic, _) => (elem.as_deref())
                    .and_then(|e| e.listed(tree, MIXED_MEMBERS))
                    .map_or_else(dynamic_shape, |vs| members(&vs, tree)),
                shape => shape,
            };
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

/// The sort and bounds of the functions, records or tuples `rows` covers: what [`exact`] gives
/// of all of them listed, had they been few enough to list
fn keyed(rows: &[Keyed], tree: &Tree, maps: Maps) -> (Sort, Bounds) {
    let [row] = rows else {
        return match maps {
            Maps::Stored => varying_rows(rows, tree).unwrap_or_else(dynamic_shape),
            Maps::Interned => dynamic_shape(),
        };
    };
    let each = |row: &Keyed| -> Vec<(Sort, Bounds)> {
        let vals = row.vals().iter();
        vals.map(|c| project(c, tree, maps)).collect()
    };
    match row.keys() {
        // a tuple even where its positions agree in sort, so no register gives the positions
        // the capacity of the longest sequence the model holds
        Keys::Positions(n) if *n > 0 => {
            let mut positions = each(row);
            if !apart(&positions) && positions.windows(2).any(|w| w[0].0 != w[1].0) {
                let Some(shared) = range_of(rows, tree, maps) else {
                    return dynamic_shape();
                };
                positions = vec![shared; *n];
            }
            let (sorts, bounds) = positions.into_iter().unzip();
            (Sort::Tuple(sorts), Bounds::Tuple(bounds))
        }
        Keys::Positions(_) => (
            Sort::Seq(Box::new(Sort::Bottom)),
            Bounds::SeqLen {
                max_len: 0,
                elem: Box::new(Bounds::None),
            },
        ),
        Keys::Fields(names) => {
            let (mut sorts, mut bounds) = (BTreeMap::new(), BTreeMap::new());
            for (n, (s, b)) in names.iter().zip(each(row)) {
                sorts.insert(n.as_str().to_string(), s);
                bounds.insert(n.as_str().to_string(), b);
            }
            (Sort::Record(sorts), Bounds::Record(bounds))
        }
        Keys::Points(keys) => {
            let shape = tlc_sorted(tree, keys).zip(range_of(rows, tree, maps));
            let Some((sorted, (range, bounds))) = shape else {
                return dynamic_shape();
            };
            let (dom, _) = exact(keys, tree, Maps::Interned);
            (
                Sort::Function {
                    dom: Box::new(dom),
                    range: Box::new(range),
                },
                Bounds::Tuple(vec![Bounds::FiniteDomain(sorted), bounds]),
            )
        }
    }
}

/// Whether the positions of a tuple need a sort each. A position that only ever holds the empty
/// sequence has no element to lay out alone, so it takes the sort of the others where theirs
/// covers it
fn apart(positions: &[(Sort, Bounds)]) -> bool {
    if positions.windows(2).all(|w| w[0].0 == w[1].0) {
        return false;
    }
    let shared = sorts::join_all(positions.iter().map(|(s, _)| s.clone()));
    let covered = positions.iter().any(|(s, _)| holds_only_empty(s))
        && !holds_only_empty(&shared)
        && !sorts::has_dynamic(&shared);
    !covered
}

/// Whether some sequence within values of sort `s` is always empty
fn holds_only_empty(s: &Sort) -> bool {
    match s {
        Sort::Seq(e) => **e == Sort::Bottom || holds_only_empty(e),
        Sort::Set(e) => holds_only_empty(e),
        Sort::Tuple(xs) => xs.iter().any(holds_only_empty),
        Sort::Record(fs) => fs.values().any(holds_only_empty),
        Sort::Variants(rows) => rows.iter().flat_map(|r| r.values()).any(holds_only_empty),
        Sort::Function { range, .. } => holds_only_empty(range),
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Model | Sort::Dynamic => false,
    }
}

/// The one shape of the values at every key of `rows`, none where no cover holds them all
fn range_of(rows: &[Keyed], tree: &Tree, maps: Maps) -> Option<(Sort, Bounds)> {
    let mut all: Option<Cover> = None;
    for c in rows.iter().flat_map(Keyed::vals) {
        all = Some(match all {
            Some(a) => a.join(c).ok()?,
            None => c.clone(),
        });
    }
    Some(elem_of(all.as_ref(), tree, maps))
}

/// [`varying`] of functions known key by key
fn varying_rows(rows: &[Keyed], tree: &Tree) -> Option<(Sort, Bounds)> {
    // records on several sets of names are variants, not one map, unless one has no field
    let records = rows.iter().all(|r| matches!(r.keys(), Keys::Fields(_)));
    if records {
        return None;
    }
    let mut keys: Vec<CanonValue> = Vec::new();
    for row in rows {
        match row.keys() {
            Keys::Positions(n) => {
                let n = i32::try_from(*n).ok()?;
                keys.extend((1..=n).map(|i| tree.int(i)));
            }
            Keys::Fields(names) => {
                for n in names.iter() {
                    keys.push(tree.str(n.clone()).ok()?);
                }
            }
            Keys::Points(points) => keys.extend(points.iter().cloned()),
        }
    }
    let range = range_of(rows, tree, Maps::Interned)?;
    mapped(&keys, range, tree)
}

/// The shape of functions on some of `keys`, their values in `range`, as a map whose register
/// tells which keys are present
fn mapped(
    keys: &[CanonValue],
    (range, bounds): (Sort, Bounds),
    tree: &Tree,
) -> Option<(Sort, Bounds)> {
    let universe = tlc_sorted(tree, keys)?;
    if universe.len() > MAX_UNIVERSE {
        return None;
    }
    let dom = sorts::join_all(universe.iter().map(sorts::of_value));
    if sorts::has_dynamic(&dom) || sorts::has_dynamic(&range) || !one_leaf(&range, &bounds, tree) {
        return None;
    }
    Some((
        Sort::Function {
            dom: Box::new(dom),
            range: Box::new(range),
        },
        Bounds::Map {
            universe,
            range: Box::new(bounds),
        },
    ))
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

fn elem_of(elem: Option<&Cover>, tree: &Tree, maps: Maps) -> (Sort, Bounds) {
    match elem {
        Some(e) => project(e, tree, maps),
        None => (Sort::Bottom, Bounds::None),
    }
}

/// `vals` once each in TLC's order, none when two are not comparable
fn tlc_sorted(tree: &Tree, vals: &[CanonValue]) -> Option<Vec<CanonValue>> {
    CheckedSet::new(tree, vals.to_vec())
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

/// The value `v` is a function in TLA+'s sense, as its keys and values: a sequence's are on
/// `1..n` and a record's on its field names. None for any other value
fn graph(v: &CanonValue, tree: &Tree) -> Option<Vec<(CanonValue, CanonValue)>> {
    match v.node() {
        Node::Fun(kv) => Some(kv.to_vec()),
        Node::Seq(xs) => (1i32..)
            .zip(xs)
            .map(|(i, x)| Some((tree.int(i), x.clone())))
            .collect(),
        Node::Rec(fs) => fs
            .iter()
            .map(|(n, x)| Some((tree.str(n.clone()).ok()?, x.clone())))
            .collect(),
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => None,
    }
}

/// The sort and bounds of `vs` as functions whose domain changes, none where they are not:
/// every value is a function, two have different domains, and one is no sequence or record,
/// or the empty function stands beside a record. Records on other field names are variants or
/// a dynamic value and sequences of other lengths a sequence, as they are apart from any
/// function. A map past what a register's key mask holds, on keys TLC cannot order or whose
/// values take more than one packed leaf keeps the dynamic shape
fn varying(vs: &[CanonValue], tree: &Tree) -> Option<(Sort, Bounds)> {
    let kinds: Vec<Kind> = vs.iter().map(kind).collect();
    let empty = |v: &CanonValue| matches!(v.node(), Node::Seq([]));
    let function =
        kinds.contains(&Kind::Fun) || (kinds.contains(&Kind::Rec) && vs.iter().any(empty));
    if !function {
        return None;
    }
    let graphs = vs
        .iter()
        .map(|v| graph(v, tree))
        .collect::<Option<Vec<_>>>()?;
    let one_domain = graphs
        .windows(2)
        .all(|w| w[0].len() == w[1].len() && w[0].iter().zip(&w[1]).all(|((a, _), (b, _))| a == b));
    if one_domain {
        return None;
    }
    let (keys, values): (Vec<_>, Vec<_>) = graphs.into_iter().flatten().unzip();
    mapped(&keys, exact(&values, tree, Maps::Interned), tree)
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

/// Whether [`repr_of`] stores a value of `sort` within `bounds` in one packed leaf, which is
/// what the state decoder reads at each key of a map
fn one_leaf(sort: &Sort, bounds: &Bounds, tree: &Tree) -> bool {
    match (sort, bounds) {
        (Sort::Bool | Sort::Int, _) => true,
        (Sort::Str | Sort::Model | Sort::Variants(_), Bounds::FiniteDomain(_)) => true,
        (Sort::Set(s), Bounds::SetCap { elem, .. }) => universe(s, elem, tree).is_some(),
        (
            Sort::Bottom
            | Sort::Str
            | Sort::Model
            | Sort::Variants(_)
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Function { .. }
            | Sort::Dynamic,
            _,
        ) => false,
    }
}

/// How many members of differing record shapes a set may be laid out to choose from
const MIXED_MEMBERS: usize = 256;

/// The sort and bounds of the members `vs` of a set. Records on differing fields share a sort
/// only here, where the state holds each as its place among them
fn members(vs: &[CanonValue], tree: &Tree) -> (Sort, Bounds) {
    match exact(vs, tree, Maps::Interned) {
        (Sort::Dynamic, _) if vs.iter().all(|m| matches!(m.node(), Node::Rec(_))) => {
            let sort = sorts::join_all(vs.iter().map(sorts::of_value));
            match (sort, tlc_sorted(tree, vs)) {
                (s @ Sort::Variants(_), Some(values)) => (s, Bounds::FiniteDomain(values)),
                _ => dynamic_shape(),
            }
        }
        shape => shape,
    }
}

/// The sort and bounds of exactly the values `vs`
fn exact(vs: &[CanonValue], tree: &Tree, maps: Maps) -> (Sort, Bounds) {
    let Some(first) = vs.first() else {
        return (Sort::Bottom, Bounds::None);
    };
    match maps {
        Maps::Stored => {
            if let Some(map) = varying(vs, tree) {
                return map;
            }
        }
        Maps::Interned => {}
    }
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
            (
                Sort::Int,
                int_bounds(Iv::enclosing(ints).expect("nonempty integer cover")),
            )
        }
        Kind::Set => {
            let ps = parts(vs);
            let max = ps.iter().map(|p| p.len()).max().unwrap_or(0);
            let all: Vec<CanonValue> = ps.iter().flat_map(|p| p.iter().cloned()).collect();
            let (s, b) = members(&all, tree);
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
                        exact(&at, tree, maps)
                    })
                    .collect();
                if apart(&positions) {
                    let (sorts, bounds) = positions.into_iter().unzip();
                    return (Sort::Tuple(sorts), Bounds::Tuple(bounds));
                }
            }
            let elems: Vec<CanonValue> = ps.iter().flat_map(|p| p.iter().cloned()).collect();
            let (s, b) = exact(&elems, tree, maps);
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
                let (s, b) = exact(&xs, tree, maps);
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
            let (dom, _) = exact(&keys, tree, Maps::Interned);
            let (range, rb) = exact(&ranges, tree, maps);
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
        (Sort::Str | Sort::Model | Sort::Variants(_), Bounds::FiniteDomain(values)) => {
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
                    universe: universe.clone(),
                    range: Box::new(rr),
                },
                rw.try_mul(n, var)?.try_add(Width::new(n), var)?,
            ))
        }
        _ => interned(),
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

/// Exact bounds determine the layout once. Only an explicitly fixed budget
/// (`--int-bits`, `--seq-words`, `--set-cap`) under `--no-auto-widen` can refuse that
/// layout, before any state is packed. A bounded set's budget is measured against the
/// `kept` members the states the search keeps hold
pub(super) fn admit(
    name: &str,
    bounds: &Bounds,
    repr: &VarRepr,
    kept: Option<u32>,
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
                len: *max_len,
                available,
            })
        }
        (Bounds::SetCap { max_len, .. }, VarRepr::SparseSet { .. }) if *max_len != OPEN_LEN => {
            match (opts.set_cap, kept) {
                (Some(available), Some(len)) if len > available => {
                    Some(EncodingLimit::Set { len, available })
                }
                (Some(_) | None, _) => None,
            }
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

/// An integer's storage: its proven range, with room past an open side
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

/// The members a set of this element sort and bounds can draw from, in TLC's order, when few
/// enough to keep one bit each
fn universe(sort: &Sort, elem: &Bounds, tree: &Tree) -> Option<Vec<CanonValue>> {
    match (sort, elem) {
        (Sort::Bool | Sort::Str | Sort::Model | Sort::Variants(_), Bounds::FiniteDomain(vs))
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

/// One scalar position, including zero-bit constants that occupy no storage
///
/// A zero-width position consumes no bits and its `word()` may equal the state's
/// word count when it sits on an exact 64-bit boundary; consumers that index into
/// state words must skip zero-width positions or map them to word 0
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Position {
    word: u64,
    offset: u32,
    width: Width,
}

impl Position {
    /// Zero-based state word
    pub fn word(self) -> u64 {
        self.word
    }

    /// Low bit within the word
    pub fn offset(self) -> u32 {
        self.offset
    }

    /// Stored bits, zero for a constant
    pub fn width(self) -> Width {
        self.width
    }
}

/// Ordered leaf positions with repeated runs stored as a prefix and one cycle
#[derive(Clone)]
pub struct Placement {
    start: u64,
    end: u64,
    leaves: u64,
    word_shift: u64,
    parts: Arc<Parts>,
}

impl Eq for Placement {}

impl std::fmt::Debug for Placement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Placement")
            .field("start", &self.start)
            .field("end", &self.end)
            .field("leaves", &self.leaves)
            .field("word_shift", &self.word_shift)
            .finish_non_exhaustive()
    }
}

impl PartialEq for Placement {
    fn eq(&self, other: &Self) -> bool {
        let mut seen = HashSet::new();
        placement_eq(self, other, &mut seen)
    }
}

fn placement_eq(
    a: &Placement,
    b: &Placement,
    seen: &mut HashSet<(*const Parts, *const Parts)>,
) -> bool {
    if a.start != b.start || a.end != b.end || a.leaves != b.leaves || a.word_shift != b.word_shift
    {
        return false;
    }
    if Arc::ptr_eq(&a.parts, &b.parts) {
        return true;
    }
    if !seen.insert((Arc::as_ptr(&a.parts), Arc::as_ptr(&b.parts))) {
        return true;
    }
    match (a.parts.as_ref(), b.parts.as_ref()) {
        (Parts::Scalar(x), Parts::Scalar(y)) => x == y,
        (Parts::Group(xs), Parts::Group(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| placement_eq(x, y, seen))
        }
        (
            Parts::Run {
                samples: xs,
                cycle_start: cs_a,
                stride_words: sw_a,
            },
            Parts::Run {
                samples: ys,
                cycle_start: cs_b,
                stride_words: sw_b,
            },
        ) => {
            cs_a == cs_b
                && sw_a == sw_b
                && xs.len() == ys.len()
                && xs.iter().zip(ys).all(|(x, y)| placement_eq(x, y, seen))
        }
        _ => false,
    }
}

#[derive(Clone)]
enum Parts {
    Scalar(Position),
    Group(Vec<Placement>),
    Run {
        samples: Vec<Placement>,
        cycle_start: usize,
        stride_words: u64,
    },
}

impl Placement {
    /// First bit reserved for the placed value, before any alignment padding
    pub fn start(&self) -> u64 {
        self.start
    }

    /// First bit after the placed value, including all padding
    pub fn end(&self) -> u64 {
        self.end
    }

    /// Number of scalar positions, including lengths and constants
    pub fn len(&self) -> u64 {
        self.leaves
    }

    /// Whether this value has no scalar positions
    pub fn is_empty(&self) -> bool {
        self.leaves == 0
    }

    pub(crate) fn spans(&self, start: Width, width: Width) -> bool {
        let start = u64::from(start.bits());
        self.start == start && self.end == start + u64::from(width.bits())
    }

    /// Look up a scalar without expanding the preceding repetitions
    pub fn get(&self, mut index: u64) -> Option<Position> {
        if index >= self.leaves {
            return None;
        }
        let mut pos = match self.parts.as_ref() {
            Parts::Scalar(pos) => *pos,
            Parts::Group(parts) => {
                let mut found = None;
                for part in parts {
                    if index < part.leaves {
                        found = part.get(index);
                        break;
                    }
                    index -= part.leaves;
                }
                found?
            }
            Parts::Run {
                samples,
                cycle_start,
                stride_words,
            } => {
                let per = samples.first()?.leaves;
                let element = usize::try_from(index / per).ok()?;
                let local = index % per;
                if element < samples.len() {
                    samples[element].get(local)?
                } else {
                    let period = samples.len() - cycle_start;
                    let relative = element - cycle_start;
                    let cycles = u64::try_from(relative / period).ok()?;
                    let mut pos = samples[cycle_start + relative % period].get(local)?;
                    pos.word = pos.word.checked_add(cycles.checked_mul(*stride_words)?)?;
                    pos
                }
            }
        };
        pos.word = pos.word.checked_add(self.word_shift)?;
        Some(pos)
    }
}

type PlaceMemo = HashMap<(*const VarRepr, u64), Placement>;

/// Place a representation from a checked bit offset
pub fn placement(r: &VarRepr, start: Width) -> Result<Placement, DeclineReason> {
    let plan = place(r, u64::from(start.bits()), None)?;
    super::width_of(plan.end, None)?;
    Ok(plan)
}

pub(super) fn place(r: &VarRepr, at: u64, var: Option<VarId>) -> Result<Placement, DeclineReason> {
    let mut memo = PlaceMemo::new();
    place_memo(r, at, var, &mut memo)
}

fn shift_placement(
    inner: &Placement,
    word_shift: u64,
    var: Option<VarId>,
) -> Result<Placement, DeclineReason> {
    let bit_shift = word_shift
        .checked_mul(WORD_BITS)
        .ok_or_else(|| limit(var))?;
    let start = inner
        .start
        .checked_add(bit_shift)
        .ok_or_else(|| limit(var))?;
    let end = inner.end.checked_add(bit_shift).ok_or_else(|| limit(var))?;
    let total_shift = inner
        .word_shift
        .checked_add(word_shift)
        .ok_or_else(|| limit(var))?;
    Ok(Placement {
        start,
        end,
        leaves: inner.leaves,
        word_shift: total_shift,
        parts: Arc::clone(&inner.parts),
    })
}

/// Share each `(node, bit_in_word)` placement across nested repeated runs so memory stays linear in `r`
fn place_memo(
    r: &VarRepr,
    at: u64,
    var: Option<VarId>,
    memo: &mut PlaceMemo,
) -> Result<Placement, DeclineReason> {
    let base_word = at / WORD_BITS;
    let rem = at % WORD_BITS;
    let key = (std::ptr::from_ref(r), rem);
    if let Some(cached) = memo.get(&key) {
        return shift_placement(cached, base_word, var);
    }
    let placed = place_at_word_offset(r, rem, var, memo)?;
    let shifted = shift_placement(&placed, base_word, var)?;
    memo.insert(key, placed);
    Ok(shifted)
}

fn place_at_word_offset(
    r: &VarRepr,
    at: u64,
    var: Option<VarId>,
    memo: &mut PlaceMemo,
) -> Result<Placement, DeclineReason> {
    let leaf = |width: Width| {
        let bits = u64::from(width.bits());
        if bits > WORD_BITS {
            return Err(DeclineReason::LayoutLimit {
                var,
                why: format!("a {bits}-bit part is wider than a state word"),
            });
        }
        let leaf_start = if at % WORD_BITS + bits > WORD_BITS {
            at.checked_next_multiple_of(WORD_BITS)
                .ok_or_else(|| limit(var))?
        } else {
            at
        };
        Ok(Placement {
            start: at,
            end: leaf_start.checked_add(bits).ok_or_else(|| limit(var))?,
            leaves: 1,
            word_shift: 0,
            parts: Arc::new(Parts::Scalar(Position {
                word: leaf_start / WORD_BITS,
                offset: u32::try_from(leaf_start % WORD_BITS).map_err(|_| limit(var))?,
                width,
            })),
        })
    };
    let group = |parts: Vec<Placement>| {
        let leaves = parts
            .iter()
            .try_fold(0u64, |n, p| n.checked_add(p.leaves))
            .ok_or_else(|| limit(var))?;
        Ok(Placement {
            start: at,
            end: parts.last().map_or(at, Placement::end),
            leaves,
            word_shift: 0,
            parts: Arc::new(Parts::Group(parts)),
        })
    };
    match r {
        VarRepr::Bool => leaf(Width::new(1)),
        VarRepr::Int { bits, .. } | VarRepr::Enum { bits, .. } | VarRepr::BitSet { bits, .. } => {
            leaf(*bits)
        }
        VarRepr::Interned => leaf(Width::new(HANDLE_BITS)),
        VarRepr::Tuple(xs) => group(place_parts(xs, at, var, memo)?),
        VarRepr::Record(fs) => group(place_parts(fs.iter().map(|(_, x)| x), at, var, memo)?),
        VarRepr::Function { keys, range } => repeat(
            range,
            u32::try_from(keys.len()).map_err(|_| limit(var))?,
            at,
            var,
            memo,
        ),
        VarRepr::Map { universe, range } => {
            let n = u32::try_from(universe.len()).map_err(|_| limit(var))?;
            let present = leaf(Width::new(n))?;
            let run = repeat(range, n, present.end, var, memo)?;
            group(vec![present, run])
        }
        VarRepr::Seq {
            max_len: n, elem, ..
        }
        | VarRepr::SparseSet { cap: n, elem } => {
            let length = leaf(Width::try_bits_for_count(u64::from(*n) + 1, var)?)?;
            let run = repeat(elem, *n, length.end, var, memo)?;
            group(vec![length, run])
        }
    }
}

fn place_parts<'a>(
    parts: impl IntoIterator<Item = &'a VarRepr>,
    mut at: u64,
    var: Option<VarId>,
    memo: &mut PlaceMemo,
) -> Result<Vec<Placement>, DeclineReason> {
    parts
        .into_iter()
        .map(|part| {
            let placed = place_memo(part, at, var, memo)?;
            at = placed.end;
            Ok(placed)
        })
        .collect()
}

/// A repeated start within a word fixes all later positions up to a whole-word shift
fn repeat(
    elem: &VarRepr,
    n: u32,
    from: u64,
    var: Option<VarId>,
    memo: &mut PlaceMemo,
) -> Result<Placement, DeclineReason> {
    let mut seen = [None; WORD_BITS as usize];
    let mut samples: Vec<Placement> = Vec::new();
    let mut end = from;
    let mut cycle_start = 0;
    let mut stride_words = 0;
    let count = usize::try_from(n).map_err(|_| limit(var))?;
    while samples.len() < count {
        let slot = &mut seen[usize::try_from(end % WORD_BITS).map_err(|_| limit(var))?];
        if let Some((first, start)) = *slot {
            cycle_start = first;
            let stride = end - start;
            stride_words = stride / WORD_BITS;
            let period = samples.len() - first;
            let remaining = count - samples.len();
            let cycles = u64::try_from(remaining / period).map_err(|_| limit(var))?;
            let tail = remaining % period;
            let extra = if tail == 0 {
                0
            } else {
                samples[first + tail - 1].end - start
            };
            end = cycles
                .checked_mul(stride)
                .and_then(|d| end.checked_add(d))
                .and_then(|e| e.checked_add(extra))
                .ok_or_else(|| limit(var))?;
            break;
        }
        *slot = Some((samples.len(), end));
        let sample = place_memo(elem, end, var, memo)?;
        end = sample.end;
        samples.push(sample);
    }
    let leaves = samples
        .first()
        .map_or(0, Placement::len)
        .checked_mul(u64::from(n))
        .ok_or_else(|| limit(var))?;
    Ok(Placement {
        start: from,
        end,
        leaves,
        word_shift: 0,
        parts: Arc::new(Parts::Run {
            samples,
            cycle_start,
            stride_words,
        }),
    })
}

#[cfg(test)]
mod tests {
    use super::{OPEN_LEN, int_repr, open_seq_len, place};
    use crate::pipeline::types::{CompileOptions, VarRepr, Width};
    use warpspec_sema::IntegerPolicy;

    /// Placement one element at a time, the rule `place` must agree with
    fn naive(r: &VarRepr, at: u64, out: &mut Vec<(u64, u64)>) -> u64 {
        let mut leaf = |at: u64, bits: u64| {
            let start = if at % 64 + bits > 64 {
                at.next_multiple_of(64)
            } else {
                at
            };
            out.push((start, bits));
            start + bits
        };
        match r {
            VarRepr::Bool => leaf(at, 1),
            VarRepr::Int { bits, .. } => leaf(at, u64::from(bits.bits())),
            VarRepr::Tuple(parts) => parts.iter().fold(at, |end, p| naive(p, end, out)),
            VarRepr::SparseSet { cap, elem } => {
                let count = u64::from(32 - cap.leading_zeros());
                (0..*cap).fold(leaf(at, count), |end, _| naive(elem, end, out))
            }
            _ => unreachable!("only the shapes these tests build"),
        }
    }

    fn int(bits: u32) -> VarRepr {
        let max = if bits < 63 {
            (1i64 << bits) - 1
        } else {
            i64::MAX
        };
        VarRepr::Int {
            min: 0,
            max,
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
                    let mut expected = Vec::new();
                    let end = naive(&set, at, &mut expected);
                    let plan = place(&set, at, None).unwrap();
                    assert_eq!(plan.end(), end, "{elem:?} x {cap} from {at}");
                    assert_eq!(plan.len(), u64::try_from(expected.len()).unwrap());
                    for (i, want) in (0..).zip(expected) {
                        let p = plan.get(i).unwrap();
                        assert_eq!(
                            (
                                p.word() * 64 + u64::from(p.offset()),
                                u64::from(p.width().bits())
                            ),
                            want,
                            "{elem:?} x {cap} from {at} at leaf {i}"
                        );
                    }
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
        assert_eq!(place(&set, 0, None).unwrap().end(), end);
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
