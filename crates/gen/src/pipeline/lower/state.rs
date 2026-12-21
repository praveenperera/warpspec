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

use super::rep::{Kind, Rep, Universes, graph, index};
use super::stop::{LR, bug, carry};
use warpspec_sema::hir::VarId;

use crate::pipeline::schema::Placement;
use crate::pipeline::types::{DeclineReason, VarLayout, VarRepr, Width};

/// One part of a variable's packed form
#[derive(Clone, Debug)]
pub enum Field {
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

struct Fields<'a> {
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
                Field::BitSet {
                    leaf: self.leaf(*bits)?,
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

impl Field {
    /// The packed form of variable `v` in a state of `words` words
    pub fn of(v: &VarLayout, words: u64) -> LR<Field> {
        let placement = v.placement();
        if !placement.spans(v.bit_offset, v.bit_width) {
            return bug(format!(
                "the placement of {} disagrees with its span",
                v.name
            ));
        }
        let mut fields = Fields {
            var: v.var,
            words,
            placement,
            next: 0,
            // one leaf per bit of the largest state, plus room for container nodes around them
            remaining_leaves: warpspec_abi::MAX_WORDS * 64,
            remaining_nodes: warpspec_abi::MAX_WORDS * 64 * 4,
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
            (Field::Bool(l), Rep::Bool) => read(state.clone(), *l)?.ne(StagedVal::u64(0))?,
            (Field::Int { leaf, min, .. }, Rep::Int) => raw(leaf)?
                .cast(Int::I64)?
                .wrapping_add(StagedVal::i64(*min))?,
            (Field::Enum { leaf, values }, r) => {
                let idx = b.share("index", raw(leaf)?)?;
                let mut acc = konst(r, &values.last, u)?;
                for (i, v) in values.init.iter().enumerate().rev() {
                    let k = konst(r, v, u)?;
                    acc = StagedVal::select(idx.clone().eq(StagedVal::u64(i as u64))?, k, acc)?;
                    acc = b.share("decoded", acc)?;
                }
                acc
            }
            (Field::BitSet { leaf, universe }, Rep::Set(_)) => {
                let bits = b.share("bits", raw(leaf)?)?;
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
                    .map(|(f, r)| f.read(b, state, r, u))
                    .collect::<LR<_>>()?,
            ),
            (Field::Record(fs), Rep::Record(rs)) => StagedVal::tuple(
                rs.iter()
                    .map(|(n, r)| named(fs, n)?.read(b, state, r, u))
                    .collect::<LR<_>>()?,
            ),
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                let n = u.values(*k).len();
                let mut mask = 0u64;
                let mut vals: Vec<Option<StagedVal>> = vec![None; n];
                for (key, f) in keys.iter().zip(range) {
                    let g = position(u, key)?;
                    mask |= 1 << g;
                    vals[g] = Some(f.read(b, state, r, u)?);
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
                StagedVal::tuple(vec![n, StagedVal::array(e.ty(u), parts)?])
            }
            (Field::Sparse { count, elems }, Rep::Set(k)) => {
                let n = b.share("len", raw(count)?)?;
                let scalar = scalar_rep(*k);
                let mut mask = StagedVal::u64(0);
                for (j, f) in elems.iter().enumerate() {
                    let x = f.read(b, state, &scalar, u)?;
                    let x = b.share("member", x)?;
                    let mut bit = StagedVal::u64(0);
                    for (g, _, c) in Field::sparse_members(f, *k, u)? {
                        bit = StagedVal::select(
                            eq(b, &scalar, x.clone(), c, u)?,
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
    pub fn fits(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: StagedVal,
        rep: &Rep,
        u: &Universes,
    ) -> LR<StagedVal> {
        let v = b.share("checked", v)?;
        Ok(match (self, rep) {
            (Field::Bool(_), Rep::Bool) => StagedVal::bool(true),
            (Field::Int { min, max, .. }, Rep::Int) => {
                let lo = v.clone().ge(StagedVal::i64(*min))?;
                lo.and(v.clone().le(StagedVal::i64(*max))?)?
            }
            (Field::Enum { values, .. }, r) => {
                let mut any = StagedVal::bool(false);
                for x in values.all() {
                    let k = konst(r, x, u)?;
                    any = any.or(eq(b, r, v.clone(), k, u)?)?;
                    any = b.share("matches", any)?;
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
                    all = all.and(f.fits(b, v.clone().field(index(i)?)?, r, u)?)?;
                    all = b.share("fits", all)?;
                }
                all
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                let mut all = StagedVal::bool(true);
                for (i, (n, r)) in rs.iter().enumerate() {
                    let f = named(fs, n)?;
                    all = all.and(f.fits(b, v.clone().field(index(i)?)?, r, u)?)?;
                    all = b.share("fits", all)?;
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
                    all = all.and(f.fits(b, at, r, u)?)?;
                    all = b.share("fits", all)?;
                }
                all
            }
            (Field::Seq { elems, .. }, Rep::Seq(e, _)) => {
                let n = b.share("len", v.clone().field(0)?)?;
                let mut all = n.clone().le(StagedVal::u64(elems.len() as u64))?;
                for (j, f) in elems.iter().enumerate() {
                    let at = v.clone().field(1)?.index(StagedVal::u64(j as u64))?;
                    let past = StagedVal::u64(j as u64).ge(n.clone())?;
                    all = all.and(past.or(f.fits(b, at, e, u)?)?)?;
                    all = b.share("fits", all)?;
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
                    .and(members.le(StagedVal::u32(index(elems.len())?))?)?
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
                    idx = StagedVal::select(
                        eq(b, r, v.clone(), k, u)?,
                        StagedVal::u64(i as u64),
                        idx,
                    )?;
                    idx = b.share("encoded", idx)?;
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
            (Field::Fun { keys, range }, Rep::Fun(_, r)) => {
                for (key, f) in keys.iter().zip(range) {
                    let g = position(u, key)? as u64;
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
            (Field::Seq { len, elems }, Rep::Seq(e, _)) => {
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
                                    h.hold(f.store(b, place, c.clone(), &scalar, u))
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
            Field::Int { leaf, min, max } => match v.node() {
                Node::Int(i) => {
                    let n = i64::from(i);
                    if n < *min || n > *max {
                        return Err(format!("{v} is outside the variable's range"));
                    }
                    put(out, leaf, n.wrapping_sub(*min) as u64);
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
pub fn eq(
    block: &mut BlockBuilder<'_, '_>,
    rep: &Rep,
    a: StagedVal,
    b: StagedVal,
    u: &Universes,
) -> BuildResult<StagedVal> {
    let a = block.share("left", a)?;
    let b = block.share("right", b)?;
    match rep {
        Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) => a.eq(b),
        Rep::Tuple(rs) => {
            let mut all = StagedVal::bool(true);
            for (i, r) in rs.iter().enumerate() {
                let i = index(i)?;
                all = all.and(eq(block, r, a.clone().field(i)?, b.clone().field(i)?, u)?)?;
                all = block.share("equal", all)?;
            }
            Ok(all)
        }
        Rep::Record(fs) => {
            let mut all = StagedVal::bool(true);
            for (i, (_, r)) in fs.iter().enumerate() {
                let i = index(i)?;
                all = all.and(eq(block, r, a.clone().field(i)?, b.clone().field(i)?, u)?)?;
                all = block.share("equal", all)?;
            }
            Ok(all)
        }
        Rep::Seq(e, cap) => {
            // positions past the length hold the zero, so the elements compare whole
            let mut all = a.clone().field(0)?.eq(b.clone().field(0)?)?;
            for i in 0..u64::from(*cap) {
                let x = a.clone().field(1)?.index(StagedVal::u64(i))?;
                let y = b.clone().field(1)?.index(StagedVal::u64(i))?;
                all = all.and(eq(block, e, x, y, u)?)?;
                all = block.share("equal", all)?;
            }
            Ok(all)
        }
        Rep::Fun(k, r) => {
            // absent entries hold the zero, so the entries compare whole
            let mut all = a.clone().field(0)?.eq(b.clone().field(0)?)?;
            for i in 0..u.values(*k).len() as u64 {
                let x = a.clone().field(1)?.index(StagedVal::u64(i))?;
                let y = b.clone().field(1)?.index(StagedVal::u64(i))?;
                all = all.and(eq(block, r, x, y, u)?)?;
                all = block.share("equal", all)?;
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

#[cfg(test)]
mod tests {
    use warpspec_sema::hir::VarId;
    use warpspec_value::canon::{NameTable, Tree};

    use super::Field;
    use crate::pipeline::lower::stop::Stop;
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
            Field::of(&layout, 1),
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
        assert!(matches!(Field::of(&layout, 1), Err(Stop::Bug(_))));
    }

    #[test]
    fn wide_function_of_tuples_within_state_words_unrolls() {
        let tree = Tree::new(NameTable::new(std::iter::empty()));
        let keys: Vec<_> = (0..12_000).map(|i| tree.int(i)).collect();
        let repr = VarRepr::Function {
            keys,
            range: Box::new(VarRepr::Tuple(vec![VarRepr::Bool, VarRepr::Bool])),
        };
        let layout = var_layout("f", repr);
        assert_eq!(layout.bit_width.words_u64(), 375);
        assert!(Field::of(&layout, 375).is_ok());
    }
}
