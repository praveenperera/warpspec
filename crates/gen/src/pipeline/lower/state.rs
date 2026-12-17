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
//! count holds zero bits, so equal values pack to equal words

use warpspec_lir::build::state::{Leaf, read, write};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedPlace, StagedVal, TypedVal};
use warpspec_lir::ir::Int;
use warpspec_value::canon::{CanonValue, Node};

use super::rep::{Kind, Rep, Universes, graph};
use super::stop::{LR, bug, carry};
use warpspec_sema::hir::VarId;

use crate::pipeline::types::{DeclineReason, VarLayout, VarRepr};

/// One part of a variable's packed form
#[derive(Clone, Debug)]
pub enum Field {
    Bool(Leaf),
    /// `value - min`, none for a range of one value
    Int {
        leaf: Option<Leaf>,
        min: i64,
        bits: u32,
    },
    /// The value's index among `values`, none for one value
    Enum {
        leaf: Option<Leaf>,
        values: EnumValues,
    },
    /// One bit per member of `universe`
    BitSet {
        leaf: Option<Leaf>,
        universe: Vec<CanonValue>,
    },
    Tuple(Vec<Field>),
    Record(Vec<(String, Field)>),
    /// The value at each key, in key order
    Fun {
        keys: Vec<CanonValue>,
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

struct Alloc {
    var: VarId,
    words: u64,
    at: u64,
    end: u64,
}

impl Alloc {
    /// A leaf of `width` bits, none for a part of one value
    fn leaf(&mut self, width: u32) -> LR<Option<Leaf>> {
        if width == 0 {
            return Ok(None);
        }
        self.place(width).map(Some)
    }

    /// The next `width` bits, `width` at least one
    fn place(&mut self, width: u32) -> LR<Leaf> {
        if width == 0 || width > 64 {
            return Err(limit(self.var, format!("a {width}-bit part")).into());
        }
        // the layout starts a leaf that would span two words on the next one, as analysis
        // places it
        if self.at % 64 + u64::from(width) > 64 {
            self.at = self.at.next_multiple_of(64);
        }
        let (word, off) = (self.at / 64, (self.at % 64) as u32);
        let end = self.at + u64::from(width);
        if end > self.end {
            return bug(format!(
                "the layout of variable {} gives parts wider than its width",
                self.var.index()
            ));
        }
        self.at = end;
        match Leaf::new(self.words, word, off, width) {
            Ok(l) => Ok(l),
            Err(e) => bug(format!(
                "the layout of variable {} places a part outside the state: {e}",
                self.var.index()
            )),
        }
    }

    fn field(&mut self, r: &VarRepr) -> LR<Field> {
        Ok(match r {
            VarRepr::Bool => Field::Bool(self.place(1)?),
            VarRepr::Int { min, bits } => Field::Int {
                leaf: self.leaf(bits.bits())?,
                min: *min,
                bits: bits.bits(),
            },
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
                    leaf: self.leaf(bits.bits())?,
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
                Field::BitSet {
                    leaf: self.leaf(bits.bits())?,
                    universe: universe.clone(),
                }
            }
            VarRepr::Tuple(xs) => {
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
                Field::Fun {
                    keys: keys.clone(),
                    range: keys.iter().map(|_| self.field(range)).collect::<LR<_>>()?,
                }
            }
            // each element's leaves follow the last, so a word boundary can change the stride
            VarRepr::Seq { max_len, elem, .. } => Field::Seq {
                len: self.leaf(count_bits(*max_len))?,
                elems: (0..*max_len).map(|_| self.field(elem)).collect::<LR<_>>()?,
            },
            VarRepr::SparseSet { cap, elem } => Field::Sparse {
                count: self.leaf(count_bits(*cap))?,
                elems: (0..*cap).map(|_| self.field(elem)).collect::<LR<_>>()?,
            },
            VarRepr::Interned => {
                return Err(limit(self.var, "an interned value").into());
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
}

impl EnumValues {
    /// The values of a layout's enumeration, none when it has no value or two equal ones
    fn new(values: &[CanonValue]) -> Option<Self> {
        let (last, init) = values.split_last()?;
        distinct(values).then(|| EnumValues {
            init: init.to_vec(),
            last: last.clone(),
        })
    }

    /// Every value, in index order
    fn all(&self) -> impl Iterator<Item = &CanonValue> {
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

/// The universe position of `v`, which the layout check proved it has
fn position(u: &Universes, v: &CanonValue) -> LR<usize> {
    match u.index(v) {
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

/// A part read or written in a form the layout check proved it agrees with
fn unmatched<T>() -> LR<T> {
    bug("a layout part used in a form the check proved it agrees with")
}

/// Bits for a count from 0 to `max`
fn count_bits(max: u32) -> u32 {
    u32::BITS - max.leading_zeros()
}

impl Field {
    /// The packed form of variable `v` in a state of `words` words
    pub fn of(v: &VarLayout, words: u64) -> LR<Field> {
        let at = u64::from(v.bit_offset.bits());
        let end = at + u64::from(v.bit_width.bits());
        if end > words.saturating_mul(64) {
            return bug(format!(
                "the layout places {} past the state's {words} words",
                v.name
            ));
        }
        let mut a = Alloc {
            var: v.var,
            words,
            at,
            end,
        };
        let f = a.field(&v.repr)?;
        // a width past the last leaf means the plan placed the parts by another rule
        if a.at != a.end {
            return bug(format!(
                "the layout gives {} {} bits where its parts take {}",
                v.name,
                v.bit_width.bits(),
                a.at - u64::from(v.bit_offset.bits())
            ));
        }
        Ok(f)
    }

    /// Whether the register form `rep` holds every value the packed form does: false only for
    /// a sequence with more slots than the register holds, a capacity the plan may exceed; a
    /// form that disagrees with the sort's shape is a broken layout contract
    pub fn fits_rep(&self, rep: &Rep, u: &Universes) -> LR<bool> {
        let held = |v: &CanonValue| u.index(v).is_some();
        match (self, rep) {
            (Field::Bool(_), Rep::Bool) | (Field::Int { .. }, Rep::Int) => Ok(true),
            (Field::Enum { values, .. }, r) => {
                for v in values.all() {
                    if r.konst(v, u)?.is_none() {
                        return bug(format!("an enum value {v} its sort's form cannot hold"));
                    }
                }
                Ok(true)
            }
            (Field::BitSet { universe, .. }, Rep::Set(k)) => {
                if universe
                    .iter()
                    .all(|v| Kind::of_value(v) == Some(*k) && held(v))
                {
                    Ok(true)
                } else {
                    bug("a bit set over values of another kind than its sort's members")
                }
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
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                if keys
                    .iter()
                    .any(|key| Kind::of_value(key) != Some(*k) || !held(key))
                {
                    return bug("a function layout over keys of another kind than its sort's");
                }
                all_fit(range.iter().map(|f| (f, &**r)), u)
            }
            (Field::Seq { elems, .. }, Rep::Seq(e, cap)) => {
                if elems.len() > *cap as usize {
                    return Ok(false);
                }
                all_fit(elems.iter().map(|f| (f, &**e)), u)
            }
            (Field::Sparse { elems, .. }, Rep::Set(k)) => {
                let scalar = scalar_rep(*k);
                all_fit(elems.iter().map(|f| (f, &scalar)), u)
            }
            (
                Field::Bool(_)
                | Field::Int { .. }
                | Field::BitSet { .. }
                | Field::Tuple(_)
                | Field::Record(_)
                | Field::Fun { .. }
                | Field::Seq { .. }
                | Field::Sparse { .. },
                _,
            ) => bug("a layout whose form disagrees with its sort"),
        }
    }

    /// The universe positions of kind `k` whose value a sparse set's slot `slot` can hold,
    /// with the value in the slot's register form
    fn sparse_members(
        slot: &Field,
        k: Kind,
        u: &Universes,
    ) -> BuildResult<Vec<(u64, CanonValue, StagedVal)>> {
        let scalar = scalar_rep(k);
        let mut out = Vec::new();
        for (g, v) in u.values(k).iter().enumerate() {
            let mut scratch = vec![0u64; slot.words()];
            if slot.pack(v, u, &mut scratch).is_ok()
                && let Some(x) = scalar.konst(v, u)?
            {
                out.push((g as u64, v.clone(), x));
            }
        }
        Ok(out)
    }

    /// The words of the state the part lies in
    fn words(&self) -> usize {
        match self {
            Field::Bool(l) => l.state_words() as usize,
            Field::Int { leaf, .. } | Field::Enum { leaf, .. } | Field::BitSet { leaf, .. } => {
                leaf.map_or(1, |l| l.state_words() as usize)
            }
            Field::Tuple(fs) => fs.iter().map(Field::words).max().unwrap_or(1),
            Field::Record(fs) => fs.iter().map(|(_, f)| f.words()).max().unwrap_or(1),
            Field::Fun { range, .. } => range.iter().map(Field::words).max().unwrap_or(1),
            Field::Seq { len: n, elems } | Field::Sparse { count: n, elems } => elems
                .iter()
                .map(Field::words)
                .chain(n.map(|l| l.state_words() as usize))
                .max()
                .unwrap_or(1),
        }
    }

    /// Writes zero bits into every leaf of this part of the state at `place`
    fn clear(&self, b: &mut BlockBuilder<'_, '_>, place: &StagedPlace) -> BuildResult<()> {
        let zero = |b: &mut BlockBuilder<'_, '_>, l: &Option<Leaf>| match l {
            Some(l) => write(b, place.clone(), *l, StagedVal::u64(0)),
            None => Ok(()),
        };
        match self {
            Field::Bool(l) => zero(b, &Some(*l)),
            Field::Int { leaf, .. } | Field::Enum { leaf, .. } | Field::BitSet { leaf, .. } => {
                zero(b, leaf)
            }
            Field::Tuple(fs) => fs.iter().try_for_each(|f| f.clear(b, place)),
            Field::Record(fs) => fs.iter().try_for_each(|(_, f)| f.clear(b, place)),
            Field::Fun { range, .. } => range.iter().try_for_each(|f| f.clear(b, place)),
            Field::Seq { len: n, elems } | Field::Sparse { count: n, elems } => {
                zero(b, n)?;
                elems.iter().try_for_each(|f| f.clear(b, place))
            }
        }
    }

    /// The value of this part of `state` in the register form `rep`
    pub fn read(&self, state: &StagedVal, rep: &Rep, u: &Universes) -> LR<StagedVal> {
        let raw = |leaf: &Option<Leaf>| -> BuildResult<StagedVal> {
            match leaf {
                Some(l) => read(state.clone(), *l),
                None => Ok(StagedVal::u64(0)),
            }
        };
        Ok(match (self, rep) {
            (Field::Bool(l), Rep::Bool) => read(state.clone(), *l)?.ne(StagedVal::u64(0))?,
            (Field::Int { leaf, min, .. }, Rep::Int) => raw(leaf)?
                .cast(Int::I64)?
                .wrapping_add(StagedVal::i64(*min))?,
            (Field::Enum { leaf, values }, r) => {
                let idx = raw(leaf)?;
                let mut acc = konst(r, &values.last, u)?;
                for (i, v) in values.init.iter().enumerate().rev() {
                    let k = konst(r, v, u)?;
                    acc = StagedVal::select(idx.clone().eq(StagedVal::u64(i as u64))?, k, acc)?;
                }
                acc
            }
            (Field::BitSet { leaf, universe }, Rep::Set(_)) => {
                let bits = raw(leaf)?;
                let mut mask = StagedVal::u64(0);
                for (i, v) in universe.iter().enumerate() {
                    let g = position(u, v)?;
                    let bit = bits
                        .clone()
                        .shift_right(StagedVal::u64(i as u64))?
                        .bit_and(StagedVal::u64(1))?
                        .shift_left(StagedVal::u64(g as u64))?;
                    mask = mask.bit_or(bit)?;
                }
                mask
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) if fs.len() == rs.len() => StagedVal::tuple(
                fs.iter()
                    .zip(rs)
                    .map(|(f, r)| f.read(state, r, u))
                    .collect::<LR<_>>()?,
            ),
            (Field::Record(fs), Rep::Record(rs)) => StagedVal::tuple(
                rs.iter()
                    .map(|(n, r)| named(fs, n)?.read(state, r, u))
                    .collect::<LR<_>>()?,
            ),
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                let n = u.values(*k).len();
                let mut mask = 0u64;
                let mut vals: Vec<Option<StagedVal>> = vec![None; n];
                for (key, f) in keys.iter().zip(range) {
                    let g = position(u, key)?;
                    mask |= 1 << g;
                    vals[g] = Some(f.read(state, r, u)?);
                }
                // a key outside the domain holds the zero its register form pads with
                let elems = vals
                    .into_iter()
                    .map(|v| v.map_or_else(|| r.zero(u), Ok))
                    .collect::<BuildResult<Vec<_>>>()?;
                StagedVal::tuple(vec![
                    StagedVal::u64(mask),
                    StagedVal::array(r.ty(u), elems)?,
                ])
            }
            (Field::Seq { len, elems }, Rep::Seq(e, cap)) => {
                let n = raw(len)?;
                let mut parts = Vec::with_capacity(*cap as usize);
                for j in 0..*cap as usize {
                    parts.push(match elems.get(j) {
                        // a slot past the length reads as the zero its register form pads with
                        Some(f) => StagedVal::select(
                            StagedVal::u64(j as u64).lt(n.clone())?,
                            f.read(state, e, u)?,
                            e.zero(u)?,
                        )?,
                        None => e.zero(u)?,
                    });
                }
                StagedVal::tuple(vec![n, StagedVal::array(e.ty(u), parts)?])
            }
            (Field::Sparse { count, elems }, Rep::Set(k)) => {
                let n = raw(count)?;
                let scalar = scalar_rep(*k);
                let mut mask = StagedVal::u64(0);
                for (j, f) in elems.iter().enumerate() {
                    let x = f.read(state, &scalar, u)?;
                    let mut bit = StagedVal::u64(0);
                    for (g, _, c) in Field::sparse_members(f, *k, u)? {
                        bit = StagedVal::select(
                            eq(&scalar, &x, &c, u)?,
                            StagedVal::u64(1 << g),
                            bit,
                        )?;
                    }
                    let live = StagedVal::u64(j as u64).lt(n.clone())?;
                    mask = mask.bit_or(StagedVal::select(live, bit, StagedVal::u64(0))?)?;
                }
                mask
            }
            _ => return unmatched(),
        })
    }

    /// Whether the register value `v` (a pure expression) has this part's packed form
    pub fn fits(&self, v: &StagedVal, rep: &Rep, u: &Universes) -> LR<StagedVal> {
        Ok(match (self, rep) {
            (Field::Bool(_), Rep::Bool) => StagedVal::bool(true),
            (Field::Int { min, bits, .. }, Rep::Int) => {
                let lo = v.clone().ge(StagedVal::i64(*min))?;
                if *bits >= 63 {
                    return Ok(lo);
                }
                let hi = min.saturating_add((1i64 << bits) - 1);
                lo.and(v.clone().le(StagedVal::i64(hi))?)?
            }
            (Field::Enum { values, .. }, r) => {
                let mut any = StagedVal::bool(false);
                for x in values.all() {
                    let k = konst(r, x, u)?;
                    any = any.or(eq(r, v, &k, u)?)?;
                }
                any
            }
            (Field::BitSet { universe, .. }, Rep::Set(_)) => {
                let mut allowed = 0u64;
                for x in universe {
                    allowed |= 1 << position(u, x)?;
                }
                v.clone()
                    .bit_and(StagedVal::u64(!allowed))?
                    .eq(StagedVal::u64(0))?
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) if fs.len() == rs.len() => {
                let mut all = StagedVal::bool(true);
                for (i, (f, r)) in fs.iter().zip(rs).enumerate() {
                    all = all.and(f.fits(&v.clone().field(i as u32)?, r, u)?)?;
                }
                all
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                let mut all = StagedVal::bool(true);
                for (i, (n, r)) in rs.iter().enumerate() {
                    let f = named(fs, n)?;
                    all = all.and(f.fits(&v.clone().field(i as u32)?, r, u)?)?;
                }
                all
            }
            (Field::Fun { keys, range }, Rep::Fun(_, r)) => {
                let mut want = 0u64;
                for x in keys {
                    want |= 1 << position(u, x)?;
                }
                let mut all = v.clone().field(0)?.eq(StagedVal::u64(want))?;
                for (key, f) in keys.iter().zip(range) {
                    let g = position(u, key)? as u64;
                    let at = v.clone().field(1)?.index(StagedVal::u64(g))?;
                    all = all.and(f.fits(&at, r, u)?)?;
                }
                all
            }
            (Field::Seq { elems, .. }, Rep::Seq(e, _)) => {
                let n = v.clone().field(0)?;
                let mut all = n.clone().le(StagedVal::u64(elems.len() as u64))?;
                for (j, f) in elems.iter().enumerate() {
                    let at = v.clone().field(1)?.index(StagedVal::u64(j as u64))?;
                    let past = StagedVal::u64(j as u64).ge(n.clone())?;
                    all = all.and(past.or(f.fits(&at, e, u)?)?)?;
                }
                all
            }
            (Field::Sparse { elems, .. }, Rep::Set(k)) => {
                // every member is a value a slot holds, and no more members than slots
                let allowed = match elems.first() {
                    Some(f) => Field::sparse_members(f, *k, u)?
                        .iter()
                        .fold(0u64, |m, (g, _, _)| m | 1 << g),
                    None => 0,
                };
                let members = TypedVal::<u64>::from_val(v.clone())?
                    .count_ones()
                    .into_val();
                v.clone()
                    .bit_and(StagedVal::u64(!allowed))?
                    .eq(StagedVal::u64(0))?
                    .and(members.le(StagedVal::u32(elems.len() as u32))?)?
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
        v: &StagedVal,
        rep: &Rep,
        u: &Universes,
    ) -> LR<()> {
        match (self, rep) {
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
                let mut idx = StagedVal::u64(0);
                for (i, x) in values.all().enumerate().skip(1) {
                    let k = konst(r, x, u)?;
                    idx = StagedVal::select(eq(r, v, &k, u)?, StagedVal::u64(i as u64), idx)?;
                }
                Ok(write(b, place.clone(), *l, idx)?)
            }
            (Field::BitSet { leaf, universe }, Rep::Set(_)) => {
                let Some(l) = leaf else { return Ok(()) };
                let mut bits = StagedVal::u64(0);
                for (i, x) in universe.iter().enumerate() {
                    let g = position(u, x)?;
                    let bit = v
                        .clone()
                        .shift_right(StagedVal::u64(g as u64))?
                        .bit_and(StagedVal::u64(1))?
                        .shift_left(StagedVal::u64(i as u64))?;
                    bits = bits.bit_or(bit)?;
                }
                Ok(write(b, place.clone(), *l, bits)?)
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) if fs.len() == rs.len() => {
                for (i, (f, r)) in fs.iter().zip(rs).enumerate() {
                    f.store(b, place, &v.clone().field(i as u32)?, r, u)?;
                }
                Ok(())
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                for (i, (n, r)) in rs.iter().enumerate() {
                    named(fs, n)?.store(b, place, &v.clone().field(i as u32)?, r, u)?;
                }
                Ok(())
            }
            (Field::Fun { keys, range }, Rep::Fun(_, r)) => {
                for (key, f) in keys.iter().zip(range) {
                    let g = position(u, key)? as u64;
                    f.store(
                        b,
                        place,
                        &v.clone().field(1)?.index(StagedVal::u64(g))?,
                        r,
                        u,
                    )?;
                }
                Ok(())
            }
            (Field::Seq { len, elems }, Rep::Seq(e, _)) => {
                let n = v.clone().field(0)?;
                if let Some(l) = len {
                    write(b, place.clone(), *l, n.clone())?;
                }
                for (j, f) in elems.iter().enumerate() {
                    let at = v.clone().field(1)?.index(StagedVal::u64(j as u64))?;
                    carry(|k| {
                        b.if_else(
                            StagedVal::u64(j as u64).lt(n.clone())?,
                            |b| k.hold(f.store(b, place, &at, e, u)),
                            |b| f.clear(b, place),
                        )
                    })?;
                }
                Ok(())
            }
            (Field::Sparse { count, elems }, Rep::Set(k)) => {
                let scalar = scalar_rep(*k);
                // the members fill the slots in the universe's order, which is TLC's
                let filled = b.let_val("filled", StagedVal::u64(0))?;
                for f in elems {
                    f.clear(b, place)?;
                }
                let members = match elems.first() {
                    Some(f) => Field::sparse_members(f, *k, u)?,
                    None => Vec::new(),
                };
                for (g, _, c) in members {
                    let on = v
                        .clone()
                        .shift_right(StagedVal::u64(g))?
                        .bit_and(StagedVal::u64(1))?
                        .ne(StagedVal::u64(0))?;
                    carry(|h| {
                        b.if_then(on, |b| {
                            for (j, f) in elems.iter().enumerate() {
                                b.if_then(filled.get().eq(StagedVal::u64(j as u64))?, |b| {
                                    h.hold(f.store(b, place, &c, &scalar, u))
                                })?;
                            }
                            b.assign_local(&filled, filled.get().wrapping_add(StagedVal::u64(1))?)
                        })
                    })?;
                }
                match count {
                    Some(l) => Ok(write(b, place.clone(), *l, filled.get())?),
                    None => Ok(()),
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
            Field::Bool(l) => match v.node() {
                Node::Bool(x) => {
                    put(out, &Some(*l), u64::from(x));
                    Ok(())
                }
                _ => Err(format!("{v} is no Boolean")),
            },
            Field::Int { leaf, min, bits } => match v.node() {
                Node::Int(i) => {
                    let raw = i64::from(i) - min;
                    if raw < 0 || (*bits < 63 && raw >= 1i64 << bits) {
                        return Err(format!("{v} is outside the variable's range"));
                    }
                    put(out, leaf, raw as u64);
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
            Field::BitSet { leaf, universe } => {
                let Node::Set(xs) = v.node() else {
                    return Err(format!("{v} is no set"));
                };
                let mut bits = 0u64;
                for x in xs {
                    let i = universe
                        .iter()
                        .position(|y| y == x)
                        .ok_or_else(|| format!("{x} is outside the set's universe"))?;
                    bits |= 1 << i;
                }
                put(out, leaf, bits);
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
                for (key, f) in keys.iter().zip(range) {
                    let (_, x) = g
                        .iter()
                        .find(|(k, _)| k == key)
                        .ok_or_else(|| format!("{v} has another domain"))?;
                    f.pack(x, u, out)?;
                }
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
                // the run time fills the slots in the universe's order
                let mut members: Vec<(usize, &CanonValue)> = Vec::with_capacity(xs.len());
                for x in xs {
                    let g = u
                        .index(x)
                        .ok_or_else(|| format!("{x} is outside the set's universe"))?;
                    members.push((g, x));
                }
                members.sort_by_key(|(g, _)| *g);
                put(out, count, xs.len() as u64);
                elems
                    .iter()
                    .zip(members)
                    .try_for_each(|(f, (_, x))| f.pack(x, u, out))
            }
        }
    }
}

/// The register form of a scalar of kind `k`
pub fn scalar_rep(k: Kind) -> Rep {
    match k {
        Kind::Bool => Rep::Bool,
        Kind::Int => Rep::Int,
        Kind::Str | Kind::Model => Rep::Atom(k),
    }
}

/// Whether the register values `a` and `b` (pure expressions) of form `rep` are equal
pub fn eq(rep: &Rep, a: &StagedVal, b: &StagedVal, u: &Universes) -> BuildResult<StagedVal> {
    match rep {
        Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) => a.clone().eq(b.clone()),
        Rep::Tuple(rs) => {
            let mut all = StagedVal::bool(true);
            for (i, r) in rs.iter().enumerate() {
                let i = i as u32;
                all = all.and(eq(r, &a.clone().field(i)?, &b.clone().field(i)?, u)?)?;
            }
            Ok(all)
        }
        Rep::Record(fs) => {
            let mut all = StagedVal::bool(true);
            for (i, (_, r)) in fs.iter().enumerate() {
                let i = i as u32;
                all = all.and(eq(r, &a.clone().field(i)?, &b.clone().field(i)?, u)?)?;
            }
            Ok(all)
        }
        Rep::Seq(e, cap) => {
            // positions past the length hold the zero, so the elements compare whole
            let mut all = a.clone().field(0)?.eq(b.clone().field(0)?)?;
            for i in 0..u64::from(*cap) {
                let x = a.clone().field(1)?.index(StagedVal::u64(i))?;
                let y = b.clone().field(1)?.index(StagedVal::u64(i))?;
                all = all.and(eq(e, &x, &y, u)?)?;
            }
            Ok(all)
        }
        Rep::Fun(k, r) => {
            // absent entries hold the zero, so the entries compare whole
            let mut all = a.clone().field(0)?.eq(b.clone().field(0)?)?;
            for i in 0..u.values(*k).len() as u64 {
                let x = a.clone().field(1)?.index(StagedVal::u64(i))?;
                let y = b.clone().field(1)?.index(StagedVal::u64(i))?;
                all = all.and(eq(r, &x, &y, u)?)?;
            }
            Ok(all)
        }
    }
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
