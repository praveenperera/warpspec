//! Where each state variable's bits live and how they convert to and from the variable's
//! register form ([`Rep`]): reads at run time, checked writes at run time, and the static
//! packing of Init's states at compile time
//!
//! A variable's parts are laid out in order from its layout's bit offset, each scalar leaf
//! inside one word. A write first checks that the value has the layout's form (an integer in
//! its range, a member of its enumeration, a set inside its universe, a function on its
//! keys, a sequence or sparse set within its capacity); a value without it stops the search
//! with an encoding error
//!
//! A sequence is its length then `max_len` element slots, and a sparse set its member count
//! then `cap` member slots holding its members in TLC's order; every slot past the length or
//! count holds zero bits, so equal values pack to equal words. A function whose domain changes
//! is one presence bit per key of its universe then one value slot per key, zero bits where
//! the key is absent

use std::cell::OnceCell;
use std::collections::BTreeMap;

use warpspec_lir::build::state::{Leaf, read, write};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedPlace, StagedVal, TypedVal};
use warpspec_lir::ir::{Int, Ty};
use warpspec_value::canon::{CanonValue, Node};

use super::compare::eq;
use super::mask::{self, Bits};
use super::rep::{
    Keys, Kind, MAX_UNIVERSE, PackedElem, Rep, SeqPack, Universes, bit_mask, graph, index,
};
use super::stop::{LR, bug, carry};
use super::walk::u64v;
use warpspec_sema::hir::VarId;

use crate::pipeline::control::Polling;
use crate::pipeline::schema::Placement;
use crate::pipeline::types::{DeclineReason, VarLayout, VarRepr, Width};

/// One part of a variable's packed form
#[derive(Clone, Debug)]
pub enum Field {
    Handle(Leaf),
    Bool(Leaf),
    /// `value - min`, none for a range of one value
    Int {
        leaf: Option<Leaf>,
        min: i64,
        max: i64,
    },
    /// The value's index among `values`, none for one value
    Enum {
        leaf: Option<Leaf>,
        values: EnumValues,
    },
    /// One bit per member of `universe`, 64 to a leaf
    BitSet {
        leaves: Vec<Leaf>,
        universe: Vec<CanonValue>,
    },
    Tuple(Vec<Field>),
    Record(Vec<(String, Field)>),
    /// The value at each key, in key order
    Fun {
        keys: Vec<CanonValue>,
        range: Vec<Field>,
    },
    /// One presence bit per key of `universe`, then the value at each, zero where absent
    Map {
        present: Option<Leaf>,
        universe: Vec<CanonValue>,
        range: Vec<Field>,
    },
    /// The length, then one slot per position up to the capacity
    Seq {
        len: Option<Leaf>,
        elems: Vec<Field>,
    },
    /// The member count, then the members in TLC's order, one slot each up to the capacity
    Sparse {
        count: Option<Leaf>,
        elems: Vec<Field>,
    },
}

fn limit(var: VarId, why: impl Into<String>) -> DeclineReason {
    DeclineReason::LayoutLimit {
        var: Some(var),
        why: why.into(),
    }
}

struct Fields<'a> {
    control: Polling<'a>,
    var: VarId,
    words: u64,
    placement: &'a Placement,
    next: u64,
    remaining_leaves: usize,
    remaining_nodes: usize,
}

impl Fields<'_> {
    fn leaf(&mut self, expected: Width) -> LR<Option<Leaf>> {
        self.remaining_leaves = self.remaining_leaves.checked_sub(1).ok_or_else(|| {
            limit(
                self.var,
                "too many scalar leaves to unroll in a packed state",
            )
        })?;
        let Some(pos) = self.placement.get(self.next) else {
            return bug("missing scalar position");
        };
        self.next = self
            .next
            .checked_add(1)
            .ok_or_else(|| limit(self.var, "scalar position overflow"))?;
        if pos.width() != expected {
            return bug(format!(
                "scalar position width {} disagrees with expected width {}",
                pos.width().bits(),
                expected.bits()
            ));
        }
        if pos.width().bits() == 0 {
            return Ok(None);
        }
        match Leaf::new(self.words, pos.word(), pos.offset(), pos.width().bits()) {
            Ok(l) => Ok(Some(l)),
            Err(e) => bug(format!("invalid scalar position: {e}")),
        }
    }

    fn charge_node(&mut self) -> LR<()> {
        self.control.tick()?;
        self.remaining_nodes = self.remaining_nodes.checked_sub(1).ok_or_else(|| {
            limit(
                self.var,
                "too many element slots to unroll in a packed state",
            )
        })?;
        Ok(())
    }

    fn check_budget(&self, count: usize) -> LR<()> {
        if count > self.remaining_nodes {
            return Err(limit(
                self.var,
                "too many element slots to unroll in a packed state",
            )
            .into());
        }
        Ok(())
    }

    fn elements(&mut self, elem: &VarRepr, count: u32) -> LR<Vec<Field>> {
        // fail before iterating when the unrolled container alone exceeds the remaining budget
        let n = usize::try_from(count).map_err(|_| {
            limit(
                self.var,
                "too many element slots to unroll in a packed state",
            )
        })?;
        self.check_budget(n)?;
        (0..count).map(|_| self.field(elem)).collect()
    }

    fn field(&mut self, r: &VarRepr) -> LR<Field> {
        // lowering unrolls every field node, even when a singleton element takes no state bits
        self.charge_node()?;
        Ok(match r {
            VarRepr::Bool => match self.leaf(Width::new(1))? {
                Some(l) => Field::Bool(l),
                None => return bug("a boolean without a bit"),
            },
            VarRepr::Int { min, max, bits } => {
                if min > max
                    || (bits.bits() < 64
                        && i128::from(*max) - i128::from(*min) >= 1i128 << bits.bits())
                {
                    return bug(format!(
                        "the layout of variable {} has invalid integer bounds {min}..={max} for {} bits",
                        self.var.index(),
                        bits.bits()
                    ));
                }
                Field::Int {
                    leaf: self.leaf(*bits)?,
                    min: *min,
                    max: *max,
                }
            }
            VarRepr::Enum { values, bits } => {
                let Some(values) = EnumValues::new(values) else {
                    return bug(format!(
                        "the layout of variable {} enumerates no value or one value twice",
                        self.var.index()
                    ));
                };
                if bits.bits() < 64 && values.len() as u64 > 1u64 << bits.bits() {
                    return bug(format!(
                        "the layout of variable {} enumerates more values than its bits index",
                        self.var.index()
                    ));
                }
                Field::Enum {
                    leaf: self.leaf(*bits)?,
                    values,
                }
            }
            VarRepr::BitSet { universe, bits } => {
                if universe.len() as u64 > u64::from(bits.bits()) {
                    return bug(format!(
                        "the layout of variable {} gives a bit set fewer bits than members",
                        self.var.index()
                    ));
                }
                if !distinct(universe) {
                    return bug(format!(
                        "the layout of variable {} gives a bit set one member twice",
                        self.var.index()
                    ));
                }
                let mut leaves = Vec::new();
                let mut left = bits.bits();
                while left > 0 {
                    let width = left.min(64);
                    leaves.extend(self.leaf(Width::new(width))?);
                    left -= width;
                }
                if bits.bits() == 0 {
                    self.leaf(*bits)?;
                }
                Field::BitSet {
                    leaves,
                    universe: universe.clone(),
                }
            }
            VarRepr::Tuple(xs) => {
                self.check_budget(xs.len())?;
                Field::Tuple(xs.iter().map(|x| self.field(x)).collect::<LR<_>>()?)
            }
            VarRepr::Record(fs) => {
                let names: Vec<&String> = fs.iter().map(|(n, _)| n).collect();
                if !distinct(&names) {
                    return bug(format!(
                        "the layout of variable {} gives a record one field twice",
                        self.var.index()
                    ));
                }
                self.check_budget(fs.len())?;
                Field::Record(
                    fs.iter()
                        .map(|(n, x)| Ok((n.clone(), self.field(x)?)))
                        .collect::<LR<_>>()?,
                )
            }
            VarRepr::Function { keys, range } => {
                if !distinct(keys) {
                    return bug(format!(
                        "the layout of variable {} gives a function one key twice",
                        self.var.index()
                    ));
                }
                self.check_budget(keys.len())?;
                Field::Fun {
                    keys: keys.clone(),
                    range: keys.iter().map(|_| self.field(range)).collect::<LR<_>>()?,
                }
            }
            VarRepr::Map { universe, range } => {
                if !distinct(universe) || universe.len() > MAX_UNIVERSE {
                    return bug(format!(
                        "the layout of variable {} gives a function one key twice or more keys \
                         than its presence bits hold",
                        self.var.index()
                    ));
                }
                self.check_budget(universe.len())?;
                let bits = u32::try_from(universe.len())
                    .map_err(|_| limit(self.var, "too many keys to unroll in a packed state"))?;
                Field::Map {
                    present: self.leaf(Width::new(bits))?,
                    universe: universe.clone(),
                    range: self.elements(range, bits)?,
                }
            }
            VarRepr::Seq { max_len, elem, .. } => {
                let count_width =
                    Width::try_bits_for_count(u64::from(*max_len) + 1, Some(self.var))?;
                Field::Seq {
                    len: self.leaf(count_width)?,
                    elems: self.elements(elem, *max_len)?,
                }
            }
            VarRepr::SparseSet { cap, elem } => {
                let count_width = Width::try_bits_for_count(u64::from(*cap) + 1, Some(self.var))?;
                Field::Sparse {
                    count: self.leaf(count_width)?,
                    elems: self.elements(elem, *cap)?,
                }
            }
            VarRepr::Interned => {
                let Some(l) = self.leaf(Width::new(32))? else {
                    return bug("a handle without bits");
                };
                Field::Handle(l)
            }
        })
    }
}

/// Whether no two of `xs` are equal
fn distinct<T: PartialEq>(xs: &[T]) -> bool {
    xs.iter().enumerate().all(|(i, x)| !xs[..i].contains(x))
}

/// An enumeration's values: at least one, no two equal, so each index names one value
#[derive(Clone, Debug)]
pub struct EnumValues {
    init: Vec<CanonValue>,
    last: CanonValue,
    handles: OnceCell<String>,
}

impl EnumValues {
    /// The values of a layout's enumeration, none when it has no value or two equal ones
    fn new(values: &[CanonValue]) -> Option<Self> {
        let (last, init) = values.split_last()?;
        distinct(values).then(|| EnumValues {
            init: init.to_vec(),
            last: last.clone(),
            handles: OnceCell::new(),
        })
    }

    /// Every value, in index order
    pub(super) fn all(&self) -> impl Iterator<Item = &CanonValue> {
        self.init.iter().chain(std::iter::once(&self.last))
    }

    fn len(&self) -> usize {
        self.init.len() + 1
    }
}

/// The constant `v` in the register form `r`, which the layout check proved it has
fn konst(r: &Rep, v: &CanonValue, u: &Universes) -> LR<StagedVal> {
    match r.konst(v, u)? {
        Some(x) => Ok(x),
        None => bug(format!(
            "the layout value {v} has no register form, which the check proves"
        )),
    }
}

/// The bit `v` has in a set of form `rep`, which the layout check proved it has
fn bit(rep: &Rep, u: &Universes, v: &CanonValue) -> LR<usize> {
    match rep {
        Rep::Set(k) if Kind::of_value(v) == Some(*k) => placed(u.index(v), v),
        Rep::Mask(id) => placed(u.universe(*id).position(v), v),
        _ => bug("a bit set over values of another kind than its sort's members"),
    }
}

/// The bit each member of `universe` has in a set of form `rep`
fn places(rep: &Rep, u: &Universes, universe: &[CanonValue]) -> LR<Vec<usize>> {
    universe.iter().map(|v| bit(rep, u, v)).collect()
}

/// The words a set of form `rep` takes
fn bit_words(rep: &Rep, u: &Universes) -> usize {
    match rep {
        Rep::Mask(id) => mask::words(u.universe(*id).len()),
        _ => 1,
    }
}

/// The position of the key `v` among the keys of `k`, which the layout check proved it has
fn key_position(u: &Universes, k: Keys, v: &CanonValue) -> LR<usize> {
    placed(u.key_index(k, v), v)
}

fn placed(at: Option<usize>, v: &CanonValue) -> LR<usize> {
    match at {
        Some(g) => Ok(g),
        None => bug(format!(
            "the layout value {v} is outside the universes, which the check proves"
        )),
    }
}

/// The field of record `fs` named `n`, which the layout check proved it has
fn named<'f>(fs: &'f [(String, Field)], n: &str) -> LR<&'f Field> {
    match fs.iter().find(|(m, _)| m == n) {
        Some((_, f)) => Ok(f),
        None => bug(format!(
            "the record field {n} is outside the layout, which the check proves"
        )),
    }
}

/// One entry of a packed function, record, tuple or sequence
pub struct Entry<'f> {
    pub field: &'f Field,
    pub rep: &'f Rep,
    live: Live,
}

/// When a state holds an entry, whose bits are zero in a state that does not
enum Live {
    Always,
    /// Where the length in this leaf reaches this position
    Within(Leaf, u64),
    /// Where the presence bits in this leaf have this one
    Present(Leaf, u64),
}

impl Entry<'_> {
    /// Whether `state` holds the entry, none where every state does
    pub fn held(&self, state: &StagedVal) -> BuildResult<Option<StagedVal>> {
        Ok(match self.live {
            Live::Always => None,
            Live::Within(len, i) => Some(read(state.clone(), len)?.ge(u64v(i))?),
            Live::Present(bits, i) => Some(
                read(state.clone(), bits)?
                    .shift_right(u64v(i))?
                    .bit_and(u64v(1))?
                    .ne(u64v(0))?,
            ),
        })
    }
}

/// How an enumeration's codes follow from the scalar its values are held as
enum Coding {
    /// The values are consecutive from this one
    Consecutive { first: i64, last: i64 },
    /// The values are these bits of a universe of at most 64, in its order
    Ranked(u64),
}

impl Coding {
    /// The coding of `values` held as `rep`, none where a code has to be searched for
    fn of(values: &EnumValues, rep: &Rep, u: &Universes) -> Option<Self> {
        let at = |v: &CanonValue| match (rep, v.node()) {
            (Rep::Int, Node::Int(i)) => Some(i64::from(i)),
            (Rep::Atom(k), _) => i64::try_from(u.values(*k).iter().position(|x| x == v)?).ok(),
            _ => None,
        };
        let places = values.all().map(at).collect::<Option<Vec<i64>>>()?;
        let (first, last) = (*places.first()?, *places.last()?);
        if places.windows(2).all(|w| w[1] == w[0] + 1) {
            return Some(Coding::Consecutive { first, last });
        }
        let small = matches!(rep, Rep::Atom(_)) && places.iter().all(|&p| (0..64).contains(&p));
        (small && places.windows(2).all(|w| w[0] < w[1]))
            .then(|| Coding::Ranked(places.iter().fold(0, |bits, p| bits | 1 << p)))
    }

    /// Whether `v` is one of the values
    fn fits(&self, v: &StagedVal) -> BuildResult<StagedVal> {
        match self {
            Coding::Consecutive { first, last } => {
                let v = v.clone().cast(Int::I64)?;
                let above = v.clone().ge(StagedVal::i64(*first))?;
                above.and(v.le(StagedVal::i64(*last))?)
            }
            Coding::Ranked(bits) => {
                let v = v.clone().cast(Int::U64)?;
                let inside = v.clone().lt(u64v(64))?;
                // a shift past the word is no test of a bit
                let at = StagedVal::select(inside.clone(), v, u64v(0))?;
                inside.and(u64v(*bits).shift_right(at)?.bit_and(u64v(1))?.ne(u64v(0))?)
            }
        }
    }

    /// The code of `v`, which is one of the values
    fn code(&self, v: &StagedVal) -> BuildResult<StagedVal> {
        match self {
            Coding::Consecutive { first, .. } => (v.clone().cast(Int::I64)?)
                .wrapping_sub(StagedVal::i64(*first))?
                .cast(Int::U64),
            Coding::Ranked(bits) => {
                let at = v.clone().cast(Int::U64)?.bit_and(u64v(63))?;
                let below = u64v(1).shift_left(at)?.wrapping_sub(u64v(1))?;
                TypedVal::<u64>::from_val(u64v(*bits).bit_and(below)?)?
                    .count_ones()
                    .into_val()
                    .cast(Int::U64)
            }
        }
    }
}

/// A part read or written in a form the layout check proved it agrees with
fn unmatched<T>() -> LR<T> {
    bug("a layout part used in a form the check proved it agrees with")
}

impl Field {
    /// The packed form of variable `v` in a state of `words` words
    pub fn of(v: &VarLayout, words: u64, control: Polling<'_>) -> LR<Field> {
        let placement = v.placement();
        if !placement.spans(v.bit_offset, v.bit_width) {
            return bug(format!(
                "the placement of {} disagrees with its span",
                v.name
            ));
        }
        // Allow one leaf per state bit, with the existing allowance for zero-bit leaves in
        // small states. Growing the ABI must not increase the work allowed for a tiny state.
        let leaves = (words.min(warpspec_abi::MAX_WORDS as u64) as usize * 64).max(32_768);
        let mut fields = Fields {
            control,
            var: v.var,
            words,
            placement,
            next: 0,
            remaining_leaves: leaves,
            remaining_nodes: leaves * 4,
        };
        let f = fields.field(&v.repr)?;
        if fields.next != placement.len() {
            return bug(format!("unused scalar positions for {}", v.name));
        }
        Ok(f)
    }

    /// Whether the register form `rep` holds every value the packed form does: false only for
    /// a sequence with more slots than the register holds, a capacity the plan may exceed; a
    /// form that disagrees with the sort's shape is a broken layout contract
    pub fn fits_rep(&self, rep: &Rep, u: &Universes) -> LR<bool> {
        match (self, rep) {
            (Field::Handle(_), r) if *r != Rep::Handle => {
                Err(super::unsupported("interned storage for a packed register").into())
            }
            (Field::Handle(_), Rep::Handle)
            | (Field::Bool(_), Rep::Bool)
            | (Field::Int { .. }, Rep::Int) => Ok(true),
            (Field::Enum { values, .. }, Rep::Handle) if values.len() >= 4 => {
                let handles = values
                    .all()
                    .map(|v| u.handle(v))
                    .collect::<BuildResult<Vec<_>>>()?;
                let Some(seed) = &u.seed else {
                    return bug("enumerated handles without an arena");
                };
                values
                    .handles
                    .get_or_init(|| seed.borrow_mut().enum_table(handles));
                Ok(true)
            }
            (Field::Enum { values, .. }, r) => {
                for v in values.all() {
                    if r.konst(v, u)?.is_none() {
                        return bug(format!("an enum value {v} its sort's form cannot hold"));
                    }
                }
                Ok(true)
            }
            (Field::BitSet { universe, .. }, Rep::Set(_) | Rep::Mask(_)) => {
                for v in universe {
                    bit(rep, u, v)?;
                }
                Ok(true)
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) => {
                if fs.len() != rs.len() {
                    return bug("a tuple layout of another length than its sort");
                }
                all_fit(fs.iter().zip(rs), u)
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                if fs.len() != rs.len() {
                    return bug("a record layout of other fields than its sort");
                }
                let mut pairs = Vec::with_capacity(rs.len());
                for (n, r) in rs {
                    let Some((_, f)) = fs.iter().find(|(m, _)| m == n) else {
                        return bug(format!("a record layout with no field {n}"));
                    };
                    pairs.push((f, r));
                }
                all_fit(pairs, u)
            }
            (
                Field::Fun { keys, range }
                | Field::Map {
                    universe: keys,
                    range,
                    ..
                },
                Rep::Fun(k, r),
            ) => {
                if keys.iter().any(|key| u.key_index(*k, key).is_none()) {
                    return bug("a function layout over keys of another kind than its sort's");
                }
                all_fit(range.iter().map(|f| (f, &**r)), u)
            }
            (Field::BitSet { universe, .. }, Rep::Members(e, cap)) => {
                if universe.len() > *cap as usize {
                    return Ok(false);
                }
                for x in universe {
                    konst(e, x, u)?;
                }
                Ok(true)
            }
            (Field::Sparse { elems, .. }, Rep::Members(e, cap)) => {
                if elems.len() > *cap as usize {
                    return Ok(false);
                }
                all_fit(elems.iter().map(|f| (f, &**e)), u)
            }
            (Field::Seq { elems, .. }, Rep::Seq(e, spec)) => {
                if elems.len() > spec.cap as usize {
                    return Ok(false);
                }
                all_fit(elems.iter().map(|f| (f, &**e)), u)
            }
            (
                Field::Bool(_)
                | Field::Handle(_)
                | Field::Int { .. }
                | Field::BitSet { .. }
                | Field::Tuple(_)
                | Field::Record(_)
                | Field::Fun { .. }
                | Field::Map { .. }
                | Field::Seq { .. }
                | Field::Sparse { .. },
                _,
            ) => bug("a layout whose form disagrees with its sort"),
        }
    }

    /// Calls `f` on every leaf of this part of the state, in layout order
    fn each_leaf(&self, f: &mut dyn FnMut(Leaf) -> BuildResult<()>) -> BuildResult<()> {
        match self {
            Field::Handle(l) | Field::Bool(l) => f(*l),
            Field::Int { leaf, .. } | Field::Enum { leaf, .. } => leaf.map_or(Ok(()), f),
            Field::BitSet { leaves, .. } => leaves.iter().try_for_each(|l| f(*l)),
            Field::Tuple(fs) => fs.iter().try_for_each(|x| x.each_leaf(f)),
            Field::Record(fs) => fs.iter().try_for_each(|(_, x)| x.each_leaf(f)),
            Field::Fun { range, .. } => range.iter().try_for_each(|x| x.each_leaf(f)),
            Field::Map {
                present: n,
                range: elems,
                ..
            }
            | Field::Seq { len: n, elems }
            | Field::Sparse { count: n, elems } => {
                n.map_or(Ok(()), &mut *f)?;
                elems.iter().try_for_each(|x| x.each_leaf(f))
            }
        }
    }

    /// The entry at the constant `key` of a function, record, tuple or sequence, with its
    /// register form in `rep`
    pub fn entry<'f>(&'f self, rep: &'f Rep, key: &CanonValue) -> Option<Entry<'f>> {
        let always = |(field, rep)| Entry {
            field,
            rep,
            live: Live::Always,
        };
        match (self, rep) {
            (Field::Fun { keys, range }, Rep::Fun(_, r)) => {
                let field = range.get(keys.iter().position(|k| k == key)?)?;
                Some(always((field, &**r)))
            }
            (
                Field::Map {
                    present,
                    universe,
                    range,
                },
                Rep::Fun(_, r),
            ) => {
                let i = universe.iter().position(|k| k == key)?;
                Some(Entry {
                    field: range.get(i)?,
                    rep: r,
                    live: Live::Present((*present)?, i as u64),
                })
            }
            (Field::Seq { len, elems }, Rep::Seq(r, _)) => {
                let Node::Int(i) = key.node() else {
                    return None;
                };
                let i = usize::try_from(i).ok()?;
                Some(Entry {
                    field: elems.get(i.checked_sub(1)?)?,
                    rep: r,
                    live: Live::Within((*len)?, i as u64),
                })
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                let Node::Str(name) = key.node() else {
                    return None;
                };
                let (_, r) = rs.iter().find(|(n, _)| n.as_str() == name.as_str())?;
                Some(always((named(fs, name.as_str()).ok()?, r)))
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) if fs.len() == rs.len() => {
                let Node::Int(i) = key.node() else {
                    return None;
                };
                let i = usize::try_from(i).ok()?.checked_sub(1)?;
                fs.get(i).zip(rs.get(i)).map(always)
            }
            _ => None,
        }
    }

    /// Each state word this part has bits in, with their mask. Two values the part holds are
    /// equal exactly where these bits are
    pub fn masks(&self) -> BuildResult<Vec<(u64, u64)>> {
        let mut words: BTreeMap<u64, u64> = BTreeMap::new();
        self.each_leaf(&mut |l| {
            *words.entry(l.word()).or_default() |= l.bits();
            Ok(())
        })?;
        Ok(words.into_iter().collect())
    }

    /// How many leaves this part has
    pub fn leaves(&self) -> usize {
        match self {
            Field::Handle(_) | Field::Bool(_) => 1,
            Field::Int { leaf, .. } | Field::Enum { leaf, .. } => usize::from(leaf.is_some()),
            Field::BitSet { leaves, .. } => leaves.len(),
            Field::Tuple(fs) => fs.iter().map(Field::leaves).sum(),
            Field::Record(fs) => fs.iter().map(|(_, f)| f.leaves()).sum(),
            Field::Fun { range, .. } => range.iter().map(Field::leaves).sum(),
            Field::Map {
                present: n,
                range: elems,
                ..
            }
            | Field::Seq { len: n, elems }
            | Field::Sparse { count: n, elems } => {
                usize::from(n.is_some()) + elems.iter().map(Field::leaves).sum::<usize>()
            }
        }
    }

    /// Effective leaf count when reading or storing in register form `rep`
    pub fn effective_leaves(&self, rep: &Rep, u: &Universes) -> usize {
        match (self, rep) {
            (Field::Seq { len, elems }, Rep::Seq(e, spec)) => {
                if let Some(id) = spec.pack
                    && let Some(runs) = packed_seq_runs(elems, e, u.seq_pack(id), u)
                {
                    return usize::from(len.is_some()) + runs.len();
                }
                self.leaves()
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) if fs.len() == rs.len() => fs
                .iter()
                .zip(rs)
                .map(|(f, r)| f.effective_leaves(r, u))
                .sum(),
            (Field::Record(fs), Rep::Record(rs)) => rs
                .iter()
                .filter_map(|(n, r)| fs.iter().find(|(m, _)| m == n).map(|(_, f)| (f, r)))
                .map(|(f, r)| f.effective_leaves(r, u))
                .sum(),
            (Field::Fun { range, .. }, Rep::Fun(_, r)) => {
                range.iter().map(|f| f.effective_leaves(r, u)).sum()
            }
            (Field::Map { present, range, .. }, Rep::Fun(_, r)) => {
                usize::from(present.is_some())
                    + range
                        .iter()
                        .map(|f| f.effective_leaves(r, u))
                        .sum::<usize>()
            }
            _ => self.leaves(),
        }
    }

    /// Writes zero bits into every leaf of this part of the state at `place`
    fn clear(&self, b: &mut BlockBuilder<'_, '_>, place: &StagedPlace) -> BuildResult<()> {
        self.each_leaf(&mut |l| write(b, place.clone(), l, StagedVal::u64(0)))
    }

    /// Writes this part of `state` into the state at `place` as the bits it is packed in,
    /// which a value a state holds already fits
    pub fn copy(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        place: &StagedPlace,
        state: &StagedVal,
    ) -> BuildResult<()> {
        let mut words: BTreeMap<u64, (u64, u64)> = BTreeMap::new();
        self.each_leaf(&mut |l| {
            words.entry(l.word()).or_insert((l.state_words(), 0)).1 |= l.bits();
            Ok(())
        })?;
        for (word, (state_words, bits)) in words {
            let whole = Leaf::new(state_words, word, 0, 64)?;
            let mut value = read(state.clone(), whole)?;
            if bits != u64::MAX {
                let kept = place
                    .clone()
                    .index(u64v(word))?
                    .get()
                    .bit_and(u64v(!bits))?;
                value = kept.bit_or(value.bit_and(u64v(bits))?)?;
            }
            write(b, place.clone(), whole, value)?;
        }
        Ok(())
    }

    /// The value of this part of `state` in the register form `rep`
    pub fn read(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        state: &StagedVal,
        rep: &Rep,
        u: &Universes,
    ) -> LR<StagedVal> {
        let raw = |leaf: &Option<Leaf>| -> BuildResult<StagedVal> {
            match leaf {
                Some(l) => read(state.clone(), *l),
                None => Ok(StagedVal::u64(0)),
            }
        };
        Ok(match (self, rep) {
            (Field::Handle(l), Rep::Handle) => read(state.clone(), *l)?.cast(Int::U32)?,
            (Field::Bool(l), Rep::Bool) => read(state.clone(), *l)?.ne(StagedVal::u64(0))?,
            (Field::Int { leaf, min, .. }, Rep::Int) => raw(leaf)?
                .cast(Int::I64)?
                .wrapping_add(StagedVal::i64(*min))?,
            (Field::Enum { leaf, values }, r) => {
                if let Some(table) = values.handles.get() {
                    return Ok(b.const_val(table)?.index(raw(leaf)?)?);
                }
                if let Some(Coding::Consecutive { first, .. }) = Coding::of(values, r, u) {
                    let v = (raw(leaf)?.cast(Int::I64)?).wrapping_add(StagedVal::i64(first))?;
                    return Ok(match r {
                        Rep::Atom(_) => v.cast(Int::U32)?,
                        _ => v,
                    });
                }
                let idx = b.share("index", raw(leaf)?)?;
                let mut acc = konst(r, &values.last, u)?;
                for (i, v) in values.init.iter().enumerate().rev() {
                    let k = konst(r, v, u)?;
                    acc = StagedVal::select(idx.clone().eq(StagedVal::u64(i as u64))?, k, acc)?;
                    acc = b.share("decoded", acc)?;
                }
                acc
            }
            (Field::BitSet { leaves, universe }, Rep::Set(_) | Rep::Mask(_)) => {
                let mut held = Vec::with_capacity(leaves.len());
                for l in leaves {
                    held.push(b.share("bits", read(state.clone(), *l)?)?);
                }
                let places = places(rep, u, universe)?;
                let count = bit_words(rep, u);
                let words = mask::moved(&held, places.into_iter().enumerate(), count)?;
                match rep {
                    Rep::Mask(_) => StagedVal::array(Ty::Int(Int::U64), words)?,
                    _ => words.into_iter().next().unwrap_or_else(|| u64v(0)),
                }
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) if fs.len() == rs.len() => StagedVal::tuple(
                fs.iter()
                    .zip(rs)
                    .map(|(f, r)| f.read(b, state, r, u))
                    .collect::<LR<_>>()?,
            ),
            (Field::Record(fs), Rep::Record(rs)) => StagedVal::tuple(
                rs.iter()
                    .map(|(n, r)| named(fs, n)?.read(b, state, r, u))
                    .collect::<LR<_>>()?,
            ),
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                let n = u.keys(*k).len();
                let mut mask = 0u64;
                let mut vals: Vec<Option<StagedVal>> = vec![None; n];
                for (key, f) in keys.iter().zip(range) {
                    let g = key_position(u, *k, key)?;
                    mask |= 1 << g;
                    vals[g] = Some(f.read(b, state, r, u)?);
                }
                // a key outside the domain holds the zero its register form pads with
                let mut elems = vals
                    .into_iter()
                    .map(|v| v.map_or_else(|| r.zero(u), Ok))
                    .collect::<BuildResult<Vec<_>>>()?;
                if elems.is_empty() {
                    elems.push(r.zero(u)?);
                }
                StagedVal::tuple(vec![
                    StagedVal::u64(mask),
                    StagedVal::array(r.ty(u), elems)?,
                ])
            }
            (
                Field::Map {
                    present,
                    universe,
                    range,
                },
                Rep::Fun(k, r),
            ) => {
                let bits = b.share("keys", raw(present)?)?;
                let mut mask = u64v(0);
                let mut vals: Vec<Option<StagedVal>> = vec![None; u.keys(*k).len()];
                for (i, (key, f)) in universe.iter().zip(range).enumerate() {
                    let g = key_position(u, *k, key)?;
                    let bit = bits.clone().shift_right(u64v(i as u64))?.bit_and(u64v(1))?;
                    mask = mask.bit_or(bit.clone().shift_left(u64v(g as u64))?)?;
                    // an absent key's zero bits read as the zero its register form pads with
                    vals[g] = Some(StagedVal::select(
                        bit.ne(u64v(0))?,
                        f.read(b, state, r, u)?,
                        r.zero(u)?,
                    )?);
                }
                let mut elems = vals
                    .into_iter()
                    .map(|v| v.map_or_else(|| r.zero(u), Ok))
                    .collect::<BuildResult<Vec<_>>>()?;
                if elems.is_empty() {
                    elems.push(r.zero(u)?);
                }
                StagedVal::tuple(vec![mask, StagedVal::array(r.ty(u), elems)?])
            }
            (Field::BitSet { leaves, universe }, Rep::Members(..)) => {
                let words = leaves
                    .iter()
                    .map(|l| read(state.clone(), *l))
                    .collect::<BuildResult<Vec<_>>>()?;
                expand_words(b, &words, universe, rep, u)?
            }
            (Field::Sparse { count: len, elems }, Rep::Members(e, cap)) => {
                let n = b.share("len", raw(len)?)?;
                let mut parts = Vec::with_capacity(*cap as usize);
                for j in 0..*cap as usize {
                    parts.push(match elems.get(j) {
                        // a slot past the length reads as the zero its register form pads with
                        Some(f) => StagedVal::select(
                            StagedVal::u64(j as u64).lt(n.clone())?,
                            f.read(b, state, e, u)?,
                            e.zero(u)?,
                        )?,
                        None => e.zero(u)?,
                    });
                }
                if parts.is_empty() {
                    parts.push(e.zero(u)?);
                }
                StagedVal::tuple(vec![n, StagedVal::array(e.ty(u), parts)?])
            }
            (Field::Seq { len, elems }, Rep::Seq(e, spec)) => {
                let n = b.share("len", raw(len)?)?;
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    let mut words = vec![u64v(0); pack.data_words()];
                    if let Some(runs) = packed_seq_runs(elems, e, pack, u) {
                        for run in runs {
                            let mut slice = read(state.clone(), run.state_leaf)?;
                            if run.pack_off > 0 {
                                slice = slice.shift_left(u64v(u64::from(run.pack_off)))?;
                            }
                            words[run.pack_word] = words[run.pack_word].clone().bit_or(slice)?;
                        }
                    } else {
                        let mut started = vec![false; pack.data_words()];
                        for (j, f) in elems.iter().enumerate().take(pack.cap as usize) {
                            let val = f.read(b, state, e, u)?;
                            let val = b.share("elem", val)?;
                            let code = pack.elem.encode(&val)?;
                            let live =
                                StagedVal::select(u64v(j as u64).lt(n.clone())?, code, u64v(0))?;
                            let w = j / pack.per_word as usize;
                            let off =
                                (j % pack.per_word as usize) as u64 * u64::from(pack.elem_bits);
                            let shifted = if off > 0 {
                                live.shift_left(u64v(off))?
                            } else {
                                live
                            };
                            let next = if started[w] {
                                words[w].clone().bit_or(shifted)?
                            } else {
                                started[w] = true;
                                shifted
                            };
                            words[w] = b.share("word", next)?;
                        }
                    }
                    b.share("seq", pack.assemble_words(n, words)?)?
                } else {
                    let mut parts = Vec::with_capacity(spec.cap as usize);
                    for j in 0..spec.cap as usize {
                        parts.push(match elems.get(j) {
                            // a slot past the length reads as the zero its register form pads with
                            Some(f) => StagedVal::select(
                                StagedVal::u64(j as u64).lt(n.clone())?,
                                f.read(b, state, e, u)?,
                                e.zero(u)?,
                            )?,
                            None => e.zero(u)?,
                        });
                    }
                    if parts.is_empty() {
                        parts.push(e.zero(u)?);
                    }
                    StagedVal::tuple(vec![n, StagedVal::array(e.ty(u), parts)?])
                }
            }
            _ => return unmatched(),
        })
    }

    /// Whether the register value `v` (a pure expression) has this part's packed form
    pub fn fits(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: &StagedVal,
        rep: &Rep,
        u: &Universes,
    ) -> LR<StagedVal> {
        let v = &b.share("checked", v.clone())?;
        Ok(match (self, rep) {
            (Field::Handle(_), Rep::Handle) => {
                v.clone().ne(StagedVal::u32(warpspec_intern::gm::FAILED))?
            }
            (Field::Bool(_), Rep::Bool) => StagedVal::bool(true),
            (Field::Int { min, max, .. }, Rep::Int) => {
                let lo = v.clone().ge(StagedVal::i64(*min))?;
                lo.and(v.clone().le(StagedVal::i64(*max))?)?
            }
            (Field::Enum { values, .. }, r) => {
                if let Some(coding) = Coding::of(values, r, u) {
                    return Ok(coding.fits(v)?);
                }
                let mut any = StagedVal::bool(false);
                for x in values.all() {
                    let k = konst(r, x, u)?;
                    any = any.or(eq(b, r, v, &k, u)?)?;
                    any = b.share("matches", any)?;
                }
                any
            }
            (Field::BitSet { universe, .. }, Rep::Set(_) | Rep::Mask(_)) => {
                let Some(bits) = Bits::of(rep, v, u)? else {
                    return unmatched();
                };
                let places = places(rep, u, universe)?;
                let allowed = mask::positions(places.into_iter(), bits.words().len());
                let mut outside = u64v(0);
                for (w, allowed) in bits.words().iter().zip(allowed) {
                    outside = outside.bit_or(w.clone().bit_and(u64v(!allowed))?)?;
                }
                outside.eq(u64v(0))?
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) if fs.len() == rs.len() => {
                let mut all = StagedVal::bool(true);
                for (i, (f, r)) in fs.iter().zip(rs).enumerate() {
                    all = all.and(f.fits(b, &v.clone().field(index(i)?)?, r, u)?)?;
                    all = b.share("fits", all)?;
                }
                all
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                let mut all = StagedVal::bool(true);
                for (i, (n, r)) in rs.iter().enumerate() {
                    let f = named(fs, n)?;
                    all = all.and(f.fits(b, &v.clone().field(index(i)?)?, r, u)?)?;
                    all = b.share("fits", all)?;
                }
                all
            }
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                let mut want = 0u64;
                for x in keys {
                    want |= 1 << key_position(u, *k, x)?;
                }
                let mut all = v.clone().field(0)?.eq(StagedVal::u64(want))?;
                for (key, f) in keys.iter().zip(range) {
                    let g = key_position(u, *k, key)? as u64;
                    let at = v.clone().field(1)?.index(StagedVal::u64(g))?;
                    all = all.and(f.fits(b, &at, r, u)?)?;
                    all = b.share("fits", all)?;
                }
                all
            }
            (
                Field::Map {
                    universe, range, ..
                },
                Rep::Fun(k, r),
            ) => {
                let mask = b.share("keys", v.clone().field(0)?)?;
                let mut allowed = 0u64;
                for x in universe {
                    allowed |= 1 << key_position(u, *k, x)?;
                }
                // a key the state has no slot for is never dropped
                let mut all = mask.clone().bit_and(u64v(!allowed))?.eq(u64v(0))?;
                for (key, f) in universe.iter().zip(range) {
                    let g = key_position(u, *k, key)? as u64;
                    let absent = mask.clone().bit_and(u64v(1 << g))?.eq(u64v(0))?;
                    let at = v.clone().field(1)?.index(u64v(g))?;
                    all = all.and(absent.or(f.fits(b, &at, r, u)?)?)?;
                    all = b.share("fits", all)?;
                }
                all
            }
            (Field::BitSet { universe, .. }, Rep::Members(e, _)) => {
                let mut count = u64v(0);
                for chunk in universe.chunks(MAX_UNIVERSE) {
                    let word = encode_mask(b, v, chunk, e, u)?;
                    let ones = TypedVal::<u64>::from_val(word)?.count_ones();
                    count = count.wrapping_add(ones.cast::<u64>().into_val())?;
                }
                count.eq(v.clone().field(0)?)?
            }
            (Field::Sparse { elems, .. }, Rep::Members(e, _)) => {
                let n = b.share("len", v.clone().field(0)?)?;
                let mut all = n.clone().le(StagedVal::u64(elems.len() as u64))?;
                for (j, f) in elems.iter().enumerate() {
                    let at = v.clone().field(1)?.index(StagedVal::u64(j as u64))?;
                    let past = StagedVal::u64(j as u64).ge(n.clone())?;
                    all = all.and(past.or(f.fits(b, &at, e, u)?)?)?;
                    all = b.share("fits", all)?;
                }
                all
            }
            (Field::Seq { elems, .. }, Rep::Seq(e, spec)) => {
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    let n = b.share("len", pack.len(v)?)?;
                    let mut all = n.clone().le(StagedVal::u64(elems.len() as u64))?;
                    if packed_seq_runs(elems, e, pack, u).is_none() {
                        for (j, f) in elems.iter().enumerate().take(pack.cap as usize) {
                            let at = pack.get_const(b, v, j)?;
                            let past = StagedVal::u64(j as u64).ge(n.clone())?;
                            all = all.and(past.or(f.fits(b, &at, e, u)?)?)?;
                            all = b.share("fits", all)?;
                        }
                    }
                    all
                } else {
                    let n = b.share("len", v.clone().field(0)?)?;
                    let mut all = n.clone().le(StagedVal::u64(elems.len() as u64))?;
                    for (j, f) in elems.iter().enumerate() {
                        let at = v.clone().field(1)?.index(StagedVal::u64(j as u64))?;
                        let past = StagedVal::u64(j as u64).ge(n.clone())?;
                        all = all.and(past.or(f.fits(b, &at, e, u)?)?)?;
                        all = b.share("fits", all)?;
                    }
                    all
                }
            }
            _ => return unmatched(),
        })
    }

    /// Writes the register value `v` (a pure expression that fits) into this part of the
    /// state at `place`
    pub fn store(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        place: &StagedPlace,
        v: StagedVal,
        rep: &Rep,
        u: &Universes,
    ) -> LR<()> {
        let v = b.share("stored", v)?;
        match (self, rep) {
            (Field::Handle(l), Rep::Handle) => Ok(write(b, place.clone(), *l, v.cast(Int::U64)?)?),
            (Field::Bool(l), Rep::Bool) => Ok(write(b, place.clone(), *l, v.clone())?),
            (Field::Int { leaf, min, .. }, Rep::Int) => match leaf {
                Some(l) => Ok(write(
                    b,
                    place.clone(),
                    *l,
                    v.clone()
                        .wrapping_sub(StagedVal::i64(*min))?
                        .cast(Int::U64)?,
                )?),
                None => Ok(()),
            },
            (Field::Enum { leaf, values }, r) => {
                let Some(l) = leaf else { return Ok(()) };
                if let Some(coding) = Coding::of(values, r, u) {
                    return Ok(write(b, place.clone(), *l, coding.code(&v)?)?);
                }
                let mut idx = StagedVal::u64(0);
                for (i, x) in values.all().enumerate().skip(1) {
                    let k = konst(r, x, u)?;
                    let same = eq(b, r, &v, &k, u)?;
                    idx = StagedVal::select(same, StagedVal::u64(i as u64), idx)?;
                    idx = b.share("encoded", idx)?;
                }
                Ok(write(b, place.clone(), *l, idx)?)
            }
            (Field::BitSet { leaves, universe }, Rep::Set(_) | Rep::Mask(_)) => {
                let Some(bits) = Bits::of(rep, &v, u)? else {
                    return unmatched();
                };
                let places = places(rep, u, universe)?;
                let from = places.into_iter().enumerate().map(|(i, g)| (g, i));
                let words = mask::moved(bits.words(), from, leaves.len())?;
                for (l, w) in leaves.iter().zip(words) {
                    write(b, place.clone(), *l, w)?;
                }
                Ok(())
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) if fs.len() == rs.len() => {
                for (i, (f, r)) in fs.iter().zip(rs).enumerate() {
                    f.store(b, place, v.clone().field(index(i)?)?, r, u)?;
                }
                Ok(())
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                for (i, (n, r)) in rs.iter().enumerate() {
                    named(fs, n)?.store(b, place, v.clone().field(index(i)?)?, r, u)?;
                }
                Ok(())
            }
            (
                Field::Map {
                    present,
                    universe,
                    range,
                },
                Rep::Fun(k, r),
            ) => {
                let mask = b.share("keys", v.clone().field(0)?)?;
                let mut bits = u64v(0);
                for (i, (key, f)) in universe.iter().zip(range).enumerate() {
                    let g = key_position(u, *k, key)? as u64;
                    let bit = mask.clone().shift_right(u64v(g))?.bit_and(u64v(1))?;
                    bits = bits.bit_or(bit.clone().shift_left(u64v(i as u64))?)?;
                    let at = v.clone().field(1)?.index(u64v(g))?;
                    carry(|held| {
                        b.if_else(
                            bit.ne(u64v(0))?,
                            |b| held.hold(f.store(b, place, at, r, u)),
                            |b| f.clear(b, place),
                        )
                    })?;
                }
                match present {
                    Some(l) => Ok(write(b, place.clone(), *l, bits)?),
                    None => Ok(()),
                }
            }
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                for (key, f) in keys.iter().zip(range) {
                    let g = key_position(u, *k, key)? as u64;
                    f.store(
                        b,
                        place,
                        v.clone().field(1)?.index(StagedVal::u64(g))?,
                        r,
                        u,
                    )?;
                }
                Ok(())
            }
            (Field::BitSet { leaves, universe }, Rep::Members(e, _)) => {
                for (l, chunk) in leaves.iter().zip(universe.chunks(MAX_UNIVERSE)) {
                    let bits = encode_mask(b, &v, chunk, e, u)?;
                    write(b, place.clone(), *l, bits)?;
                }
                Ok(())
            }
            (Field::Sparse { count: len, elems }, Rep::Members(e, _)) => {
                let n = b.share("len", v.clone().field(0)?)?;
                if let Some(l) = len {
                    write(b, place.clone(), *l, n.clone())?;
                }
                for (j, f) in elems.iter().enumerate() {
                    let at = v.clone().field(1)?.index(StagedVal::u64(j as u64))?;
                    carry(|k| {
                        b.if_else(
                            StagedVal::u64(j as u64).lt(n.clone())?,
                            |b| k.hold(f.store(b, place, at, e, u)),
                            |b| f.clear(b, place),
                        )
                    })?;
                }
                Ok(())
            }
            (Field::Seq { len, elems }, Rep::Seq(e, spec)) => {
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    let n = b.share("len", pack.len(&v)?)?;
                    if let Some(l) = len {
                        write(b, place.clone(), *l, n.clone())?;
                    }
                    if let Some(runs) = packed_seq_runs(elems, e, pack, u) {
                        for run in runs {
                            let mut word = pack.data_word(&v, run.pack_word)?;
                            if run.pack_off > 0 {
                                word = word.shift_right(u64v(u64::from(run.pack_off)))?;
                            }
                            if run.width < 64 {
                                word = word.bit_and(u64v(bit_mask(run.width)))?;
                            }
                            write(b, place.clone(), run.state_leaf, word)?;
                        }
                        return Ok(());
                    }
                    for (j, f) in elems.iter().enumerate() {
                        if j >= pack.cap as usize {
                            f.clear(b, place)?;
                            continue;
                        }
                        carry(|k| {
                            b.if_else(
                                StagedVal::u64(j as u64).lt(n.clone())?,
                                |b| {
                                    let at = pack.get_const(b, &v, j)?;
                                    k.hold(f.store(b, place, at, e, u))
                                },
                                |b| f.clear(b, place),
                            )
                        })?;
                    }
                    Ok(())
                } else {
                    let n = b.share("len", v.clone().field(0)?)?;
                    if let Some(l) = len {
                        write(b, place.clone(), *l, n.clone())?;
                    }
                    for (j, f) in elems.iter().enumerate() {
                        let at = v.clone().field(1)?.index(StagedVal::u64(j as u64))?;
                        carry(|k| {
                            b.if_else(
                                StagedVal::u64(j as u64).lt(n.clone())?,
                                |b| k.hold(f.store(b, place, at, e, u)),
                                |b| f.clear(b, place),
                            )
                        })?;
                    }
                    Ok(())
                }
            }
            _ => unmatched(),
        }
    }

    /// Packs the static value `v` into `out`, or says why it has no packed form here
    pub fn pack(&self, v: &CanonValue, u: &Universes, out: &mut [u64]) -> Result<(), String> {
        let put = |out: &mut [u64], leaf: &Option<Leaf>, raw: u64| {
            if let Some(l) = leaf {
                out[l.word() as usize] |= (raw << l.off()) & l.bits();
            }
        };
        match self {
            Field::Handle(l) => {
                put(
                    out,
                    &Some(*l),
                    u64::from(u.handle(v).map_err(|e| e.to_string())?),
                );
                Ok(())
            }
            Field::Bool(l) => match v.node() {
                Node::Bool(x) => {
                    put(out, &Some(*l), u64::from(x));
                    Ok(())
                }
                _ => Err(format!("{v} is no Boolean")),
            },
            Field::Int { leaf, min, max } => match v.node() {
                Node::Int(i) => {
                    let n = i64::from(i);
                    if n < *min || n > *max {
                        return Err(format!("{v} is outside the variable's range"));
                    }
                    put(out, leaf, n.abs_diff(*min));
                    Ok(())
                }
                _ => Err(format!("{v} is no integer")),
            },
            Field::Enum { leaf, values } => {
                let i = values
                    .all()
                    .position(|x| x == v)
                    .ok_or_else(|| format!("{v} is none of the variable's values"))?;
                put(out, leaf, i as u64);
                Ok(())
            }
            Field::BitSet { leaves, universe } => {
                let Node::Set(xs) = v.node() else {
                    return Err(format!("{v} is no set"));
                };
                for x in xs {
                    let i = universe
                        .iter()
                        .position(|y| y == x)
                        .ok_or_else(|| format!("{x} is outside the set's universe"))?;
                    put(out, &leaves.get(i / 64).copied(), 1 << (i % 64));
                }
                Ok(())
            }
            Field::Tuple(fs) => {
                let Node::Seq(xs) = v.node() else {
                    return Err(format!("{v} is no tuple"));
                };
                if xs.len() != fs.len() {
                    return Err(format!("{v} has the wrong length"));
                }
                fs.iter().zip(xs).try_for_each(|(f, x)| f.pack(x, u, out))
            }
            Field::Record(fs) => {
                let Node::Rec(xs) = v.node() else {
                    return Err(format!("{v} is no record"));
                };
                if xs.len() != fs.len() {
                    return Err(format!("{v} has other fields"));
                }
                for (n, f) in fs {
                    let (_, x) = xs
                        .iter()
                        .find(|(m, _)| m.as_str() == n)
                        .ok_or_else(|| format!("{v} has no field {n}"))?;
                    f.pack(x, u, out)?;
                }
                Ok(())
            }
            Field::Fun { keys, range } => {
                let g = graph(v, u).ok_or_else(|| format!("{v} is no function"))?;
                if g.len() != keys.len() {
                    return Err(format!("{v} has another domain"));
                }
                for (i, (key, f)) in keys.iter().zip(range).enumerate() {
                    // both are in TLC's order where the graph is a function's own
                    let (_, x) = (g.get(i).filter(|(k, _)| k == key))
                        .or_else(|| g.iter().find(|(k, _)| k == key))
                        .ok_or_else(|| format!("{v} has another domain"))?;
                    f.pack(x, u, out)?;
                }
                Ok(())
            }
            Field::Map {
                present,
                universe,
                range,
            } => {
                let g = graph(v, u).ok_or_else(|| format!("{v} is no function"))?;
                let mut bits = 0u64;
                for (key, x) in &g {
                    let i = universe
                        .iter()
                        .position(|k| k == key)
                        .ok_or_else(|| format!("{key} is none of the variable's keys"))?;
                    bits |= 1 << i;
                    range[i].pack(x, u, out)?;
                }
                put(out, present, bits);
                Ok(())
            }
            Field::Seq { len, elems } => {
                let Node::Seq(xs) = v.node() else {
                    return Err(format!("{v} is no sequence"));
                };
                if xs.len() > elems.len() {
                    return Err(format!("{v} is longer than the variable's capacity"));
                }
                put(out, len, xs.len() as u64);
                elems
                    .iter()
                    .zip(xs)
                    .try_for_each(|(f, x)| f.pack(x, u, out))
            }
            Field::Sparse { count, elems } => {
                let Node::Set(xs) = v.node() else {
                    return Err(format!("{v} is no set"));
                };
                if xs.len() > elems.len() {
                    return Err(format!("{v} has more members than the variable's capacity"));
                }
                // canonical values are already strictly ordered, including nested members
                put(out, count, xs.len() as u64);
                elems
                    .iter()
                    .zip(xs)
                    .try_for_each(|(f, x)| f.pack(x, u, out))
            }
        }
    }
}

/// Expand a small closed domain in the layout's canonical order
pub fn expand_mask(
    b: &mut BlockBuilder<'_, '_>,
    mask: StagedVal,
    universe: &[CanonValue],
    rep: &Rep,
    u: &Universes,
) -> LR<StagedVal> {
    expand_words(b, &[mask], universe, rep, u)
}

fn expand_words(
    b: &mut BlockBuilder<'_, '_>,
    words: &[StagedVal],
    universe: &[CanonValue],
    rep: &Rep,
    u: &Universes,
) -> LR<StagedVal> {
    let Rep::Members(elem, cap) = rep else {
        return unmatched();
    };
    if universe.len() > *cap as usize || universe.len().div_ceil(MAX_UNIVERSE) > words.len() {
        return bug("mask wider than its temporary");
    }
    let out = b.let_val("ordered", rep.zero(u)?)?;
    for (j, x) in universe.iter().enumerate() {
        let v = konst(elem, x, u)?;
        let live = words[j / MAX_UNIVERSE]
            .clone()
            .bit_and(StagedVal::u64(1u64 << (j % MAX_UNIVERSE)))?
            .ne(StagedVal::u64(0))?;
        b.if_then(live, |b| {
            let n = out.get().field(0)?;
            b.assign(out.place().field(1)?.index(n.clone())?, v)?;
            b.assign(out.place().field(0)?, n.wrapping_add(StagedVal::u64(1))?)
        })?;
    }
    Ok(out.get())
}

fn encode_mask(
    b: &mut BlockBuilder<'_, '_>,
    set: &StagedVal,
    universe: &[CanonValue],
    elem: &Rep,
    u: &Universes,
) -> LR<StagedVal> {
    if universe.len() > MAX_UNIVERSE {
        return bug("a bitset word holds too many members");
    }
    let mask = b.let_val("bits", StagedVal::u64(0))?;
    carry(|held| {
        b.for_range_val("j", StagedVal::u64(0), set.clone().field(0)?, |b, j| {
            let x = set.clone().field(1)?.index(j)?;
            if let Some((min, max)) = interval(universe) {
                // a member of an interval is its own place, so a wide set needs no test each
                let x = b.share("member", x)?;
                let within =
                    (x.clone().ge(StagedVal::i64(min))?).and(x.clone().le(StagedVal::i64(max))?)?;
                return b.if_then(within, |b| {
                    let at = x.wrapping_sub(StagedVal::i64(min))?.cast(Int::U64)?;
                    let bit = StagedVal::u64(1).shift_left(at)?;
                    b.assign_local(&mask, mask.get().bit_or(bit)?)
                });
            }
            for (i, v) in universe.iter().enumerate() {
                let expected = held.hold(konst(elem, v, u))?;
                let same = eq(b, elem, &x, &expected, u)?;
                b.if_then(same, |b| {
                    b.assign_local(&mask, mask.get().bit_or(StagedVal::u64(1u64 << i))?)
                })?;
            }
            Ok(())
        })
    })?;
    Ok(mask.get())
}

/// The least and greatest of `values` where they are every integer between the two in order
fn interval(values: &[CanonValue]) -> Option<(i64, i64)> {
    let int = |v: &CanonValue| match v.node() {
        Node::Int(i) => Some(i64::from(i)),
        _ => None,
    };
    let (min, max) = (int(values.first()?)?, int(values.last()?)?);
    (values.iter().map(int).eq((min..=max).map(Some))).then_some((min, max))
}

/// The register form of a scalar of kind `k`
pub fn scalar_rep(k: Kind) -> Rep {
    match k {
        Kind::Bool => Rep::Bool,
        Kind::Int => Rep::Int,
        Kind::Str | Kind::Model | Kind::Symbol => Rep::Atom(k),
    }
}

/// One contiguous slice of bits shared by a state `Field::Seq` and one `SeqPack` data word
struct SeqRun {
    state_leaf: Leaf,
    pack_word: usize,
    pack_off: u32,
    width: u32,
}

/// Collects contiguous bit-identical leaf runs of `field` matching `pe` at `(pack_word, pack_off)`
fn collect_packed_leaves(
    field: &Field,
    rep: &Rep,
    pe: &PackedElem,
    u: &Universes,
    pack_word: usize,
    pack_off: u32,
    runs: &mut Vec<SeqRun>,
) -> bool {
    let push_leaf = |l: Leaf, expected_bits: u32, runs: &mut Vec<SeqRun>| -> bool {
        if l.width() != expected_bits || pack_off.checked_add(expected_bits).is_none_or(|e| e > 64)
        {
            return false;
        }
        if let Some(last) = runs.last_mut()
            && last.state_leaf.word() == l.word()
            && last.state_leaf.off() + last.width == l.off()
            && last.pack_word == pack_word
            && last.pack_off + last.width == pack_off
            && last.width + expected_bits <= 64
        {
            let Ok(merged) = Leaf::new(
                l.state_words(),
                l.word(),
                last.state_leaf.off(),
                last.width + expected_bits,
            ) else {
                return false;
            };
            last.width += expected_bits;
            last.state_leaf = merged;
        } else {
            runs.push(SeqRun {
                state_leaf: l,
                pack_word,
                pack_off,
                width: expected_bits,
            });
        }
        true
    };
    match (field, rep, pe) {
        (Field::Bool(l), Rep::Bool, PackedElem::Bool) => push_leaf(*l, 1, runs),
        (
            Field::Int { leaf, min, max },
            Rep::Int,
            PackedElem::Int {
                min: pmin,
                max: pmax,
                bits,
            },
        ) => {
            if min != pmin || max != pmax {
                return false;
            }
            match (*bits, leaf) {
                (0, None) => true,
                (b, Some(l)) if b > 0 => push_leaf(*l, b, runs),
                _ => false,
            }
        }
        (Field::Enum { leaf, values }, Rep::Atom(k), PackedElem::Atom { kind, bits, count }) => {
            if k != kind || values.len() != *count as usize {
                return false;
            }
            let Some(Coding::Consecutive { first: 0, last }) = Coding::of(values, rep, u) else {
                return false;
            };
            if last + 1 != i64::from(*count) {
                return false;
            }
            match (*bits, leaf) {
                (0, None) => true,
                (b, Some(l)) if b > 0 => push_leaf(*l, b, runs),
                _ => false,
            }
        }
        (
            Field::Enum { leaf, values },
            Rep::Atom(k),
            PackedElem::Enum {
                kind, bits, ranks, ..
            },
        ) => {
            if k != kind || values.len() != ranks.len() {
                return false;
            }
            let all = u.values(*kind);
            if !values
                .all()
                .zip(ranks)
                .all(|(val, &r)| all.get(r as usize) == Some(val))
            {
                return false;
            }
            match (*bits, leaf) {
                (0, None) => true,
                (b, Some(l)) if b > 0 => push_leaf(*l, b, runs),
                _ => false,
            }
        }
        (Field::Tuple(fs), Rep::Tuple(rs), PackedElem::Tuple(parts))
            if fs.len() == rs.len() && rs.len() == parts.len() =>
        {
            fs.iter().zip(rs).zip(parts).all(|((f, r), (off, sub))| {
                collect_packed_leaves(f, r, sub, u, pack_word, pack_off + *off, runs)
            })
        }
        (Field::Record(fs), Rep::Record(rs), PackedElem::Record(parts))
            if fs.len() == rs.len() && rs.len() == parts.len() =>
        {
            rs.iter().zip(parts).all(|((name, r), (off, sub))| {
                let Some((_, f)) = fs.iter().find(|(m, _)| m == name) else {
                    return false;
                };
                collect_packed_leaves(f, r, sub, u, pack_word, pack_off + *off, runs)
            })
        }
        _ => false,
    }
}

/// Groups contiguous bit-identical `Field::Seq` leaves into word-slice runs for `pack`, or `None`
fn packed_seq_runs(
    elems: &[Field],
    elem_rep: &Rep,
    pack: &SeqPack,
    u: &Universes,
) -> Option<Vec<SeqRun>> {
    if elems.len() > pack.cap as usize {
        return None;
    }
    let mut runs: Vec<SeqRun> = Vec::new();
    for (j, f) in elems.iter().enumerate() {
        let pw = j / pack.per_word as usize;
        let po = (j % pack.per_word as usize) as u32 * pack.elem_bits;
        if !collect_packed_leaves(f, elem_rep, &pack.elem, u, pw, po, &mut runs) {
            return None;
        }
    }
    Some(runs)
}

/// Whether every part holds its register form, as [`Field::fits_rep`] answers
fn all_fit<'r>(parts: impl IntoIterator<Item = (&'r Field, &'r Rep)>, u: &Universes) -> LR<bool> {
    for (f, r) in parts {
        if !f.fits_rep(r, u)? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use warpspec_sema::hir::VarId;
    use warpspec_value::canon::{NameTable, Tree};

    use super::Field;
    use crate::pipeline::control::{PollState, Polling, Unbounded};
    use crate::pipeline::lower::stop::{LR, Stop};
    use crate::pipeline::schema::placement;
    use crate::pipeline::types::{Bounds, DeclineReason, Sort, VarLayout, VarRepr, Width};

    fn var_layout(name: &str, repr: VarRepr) -> VarLayout {
        let placed = placement(&repr, Width::ZERO).expect("placement fits");
        let bit_width = Width::new(u32::try_from(placed.end()).expect("width fits u32"));
        VarLayout {
            var: VarId::from_index(0),
            name: name.into(),
            sort: Sort::Int,
            bounds: Bounds::None,
            repr,
            bit_offset: Width::ZERO,
            bit_width,
            placement: placed,
        }
    }

    fn of(layout: &VarLayout, words: u64) -> LR<Field> {
        let state = PollState::default();
        Field::of(layout, words, Polling::new(&Unbounded, &state))
    }

    #[test]
    fn nested_zero_bit_functions_decline_within_slot_budget() {
        let tree = Tree::new(NameTable::new(std::iter::empty()));
        let keys: Vec<_> = (0..16).map(|i| tree.int(i)).collect();
        let mut repr = VarRepr::Int {
            min: 0,
            max: 0,
            bits: Width::ZERO,
        };
        for _ in 0..4 {
            repr = VarRepr::Function {
                keys: keys.clone(),
                range: Box::new(repr),
            };
        }
        let layout = var_layout("f", repr);
        assert!(matches!(
            of(&layout, 1),
            Err(Stop::Decline(DeclineReason::LayoutLimit { .. }))
        ));
    }

    #[test]
    fn mutated_leaf_width_is_rejected_against_stored_placement() {
        let mut layout = var_layout(
            "x",
            VarRepr::Int {
                min: 0,
                max: 15,
                bits: Width::new(4),
            },
        );
        layout.repr = VarRepr::Int {
            min: 0,
            max: 7,
            bits: Width::new(3),
        };
        assert!(matches!(of(&layout, 1), Err(Stop::Bug(_))));
    }

    #[test]
    fn wide_function_of_tuples_within_state_words_unrolls() {
        let tree = Tree::new(NameTable::new(std::iter::empty()));
        let keys: Vec<_> = (0..20_000).map(|i| tree.int(i)).collect();
        let repr = VarRepr::Function {
            keys,
            range: Box::new(VarRepr::Tuple(vec![VarRepr::Bool, VarRepr::Bool])),
        };
        let layout = var_layout("f", repr);
        assert_eq!(layout.bit_width.words_u64(), 625);
        assert!(of(&layout, 625).is_ok());
    }
}
