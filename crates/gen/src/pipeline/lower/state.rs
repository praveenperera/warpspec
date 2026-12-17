//! Where each state variable's bits live and how they convert to and from the variable's
//! register form ([`Rep`]): reads at run time, checked writes at run time, and the static
//! packing of Init's states at compile time
//!
//! A variable's parts are laid out in order from its layout's bit offset, each scalar leaf
//! inside one word. A write first checks that the value has the layout's form (an integer in
//! its range, a member of its enumeration, a set inside its universe, a function on its
//! keys); a value without it stops the search with an encoding error

use warpspec_lir::build::state::{Leaf, read, write};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedPlace, StagedVal};
use warpspec_lir::ir::Int;
use warpspec_value::canon::{CanonValue, Node};

use super::rep::{Kind, Rep, Universes, graph};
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
        values: Vec<CanonValue>,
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
    fn leaf(&mut self, width: u32) -> Result<Option<Leaf>, DeclineReason> {
        if width == 0 {
            return Ok(None);
        }
        if width > 64 {
            return Err(limit(self.var, format!("a {width}-bit part")));
        }
        let (word, off) = (self.at / 64, (self.at % 64) as u32);
        if off + width > 64 {
            return Err(limit(self.var, "a part crossing a word"));
        }
        let end = self.at + u64::from(width);
        if end > self.end {
            return Err(limit(self.var, "parts wider than the layout's width"));
        }
        self.at = end;
        Leaf::new(self.words, word, off, width)
            .map(Some)
            .map_err(|e| limit(self.var, e.to_string()))
    }

    fn field(&mut self, r: &VarRepr) -> Result<Field, DeclineReason> {
        Ok(match r {
            VarRepr::Bool => Field::Bool(self.leaf(1)?.expect("one bit")),
            VarRepr::Int { min, bits } => Field::Int {
                leaf: self.leaf(bits.bits())?,
                min: *min,
                bits: bits.bits(),
            },
            VarRepr::Enum { values, bits } => {
                if bits.bits() < 64 && values.len() as u64 > 1u64 << bits.bits() {
                    return Err(limit(self.var, "an enumeration wider than its bits"));
                }
                Field::Enum {
                    leaf: self.leaf(bits.bits())?,
                    values: values.clone(),
                }
            }
            VarRepr::BitSet { universe, bits } => {
                if universe.len() as u64 > u64::from(bits.bits()) {
                    return Err(limit(self.var, "a bit set wider than its bits"));
                }
                Field::BitSet {
                    leaf: self.leaf(bits.bits())?,
                    universe: universe.clone(),
                }
            }
            VarRepr::Tuple(xs) => {
                Field::Tuple(xs.iter().map(|x| self.field(x)).collect::<Result<_, _>>()?)
            }
            VarRepr::Record(fs) => Field::Record(
                fs.iter()
                    .map(|(n, x)| Ok((n.clone(), self.field(x)?)))
                    .collect::<Result<_, DeclineReason>>()?,
            ),
            VarRepr::Function { keys, range } => Field::Fun {
                keys: keys.clone(),
                range: keys
                    .iter()
                    .map(|_| self.field(range))
                    .collect::<Result<_, _>>()?,
            },
            VarRepr::SparseSet { .. } | VarRepr::Seq { .. } | VarRepr::Interned => {
                return Err(limit(self.var, "a sparse set, sequence or interned value"));
            }
        })
    }
}

impl Field {
    /// The packed form of variable `v` in a state of `words` words
    pub fn of(v: &VarLayout, words: u64) -> Result<Field, DeclineReason> {
        let at = u64::from(v.bit_offset.bits());
        let mut a = Alloc {
            var: v.var,
            words,
            at,
            end: at + u64::from(v.bit_width.bits()),
        };
        a.field(&v.repr)
    }

    /// Whether the packed form and the register form `rep` agree on every value's shape
    pub fn fits_rep(&self, rep: &Rep, u: &Universes) -> bool {
        match (self, rep) {
            (Field::Bool(_), Rep::Bool) | (Field::Int { .. }, Rep::Int) => true,
            (Field::Enum { values, .. }, r) => values
                .iter()
                .all(|v| r.konst(v, u).ok().flatten().is_some()),
            (Field::BitSet { universe, .. }, Rep::Set(k)) => universe
                .iter()
                .all(|v| Kind::of_value(v) == Some(*k) && u.index(v).is_some()),
            (Field::Tuple(fs), Rep::Tuple(rs)) => {
                fs.len() == rs.len() && fs.iter().zip(rs).all(|(f, r)| f.fits_rep(r, u))
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                fs.len() == rs.len()
                    && rs.iter().all(|(n, r)| {
                        fs.iter()
                            .find(|(m, _)| m == n)
                            .is_some_and(|(_, f)| f.fits_rep(r, u))
                    })
            }
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                keys.iter().zip(range).all(|(key, f)| {
                    Kind::of_value(key) == Some(*k) && u.index(key).is_some() && f.fits_rep(r, u)
                })
            }
            _ => false,
        }
    }

    /// The value of this part of `state` in the register form `rep`
    pub fn read(&self, state: &StagedVal, rep: &Rep, u: &Universes) -> BuildResult<StagedVal> {
        let raw = |leaf: &Option<Leaf>| -> BuildResult<StagedVal> {
            match leaf {
                Some(l) => read(state.clone(), *l),
                None => Ok(StagedVal::u64(0)),
            }
        };
        match (self, rep) {
            (Field::Bool(l), _) => read(state.clone(), *l)?.ne(StagedVal::u64(0)),
            (Field::Int { leaf, min, .. }, _) => raw(leaf)?
                .cast(Int::I64)?
                .wrapping_add(StagedVal::i64(*min)),
            (Field::Enum { leaf, values }, r) => {
                let idx = raw(leaf)?;
                let mut acc = r
                    .konst(values.last().expect("an enumeration"), u)?
                    .expect("checked");
                for (i, v) in values.iter().enumerate().rev().skip(1) {
                    let k = r.konst(v, u)?.expect("checked");
                    acc = StagedVal::select(idx.clone().eq(StagedVal::u64(i as u64))?, k, acc)?;
                }
                Ok(acc)
            }
            (Field::BitSet { leaf, universe }, _) => {
                let bits = raw(leaf)?;
                let mut mask = StagedVal::u64(0);
                for (i, v) in universe.iter().enumerate() {
                    let g = u.index(v).expect("checked");
                    let bit = bits
                        .clone()
                        .shift_right(StagedVal::u64(i as u64))?
                        .bit_and(StagedVal::u64(1))?
                        .shift_left(StagedVal::u64(g as u64))?;
                    mask = mask.bit_or(bit)?;
                }
                Ok(mask)
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) => Ok(StagedVal::tuple(
                fs.iter()
                    .zip(rs)
                    .map(|(f, r)| f.read(state, r, u))
                    .collect::<BuildResult<_>>()?,
            )),
            (Field::Record(fs), Rep::Record(rs)) => Ok(StagedVal::tuple(
                rs.iter()
                    .map(|(n, r)| {
                        let (_, f) = fs.iter().find(|(m, _)| m == n).expect("checked");
                        f.read(state, r, u)
                    })
                    .collect::<BuildResult<_>>()?,
            )),
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                let n = u.values(*k).len();
                let mut mask = 0u64;
                let mut vals: Vec<Option<StagedVal>> = vec![None; n];
                for (key, f) in keys.iter().zip(range) {
                    let g = u.index(key).expect("checked");
                    mask |= 1 << g;
                    vals[g] = Some(f.read(state, r, u)?);
                }
                let elems = vals
                    .into_iter()
                    .map(|v| v.map_or_else(|| r.zero(u), Ok))
                    .collect::<BuildResult<Vec<_>>>()?;
                Ok(StagedVal::tuple(vec![
                    StagedVal::u64(mask),
                    StagedVal::array(r.ty(u), elems)?,
                ]))
            }
            _ => unreachable!("a field read in a form it was checked against"),
        }
    }

    /// Whether the register value `v` (a pure expression) has this part's packed form
    pub fn fits(&self, v: &StagedVal, rep: &Rep, u: &Universes) -> BuildResult<StagedVal> {
        match (self, rep) {
            (Field::Bool(_), _) => Ok(StagedVal::bool(true)),
            (Field::Int { min, bits, .. }, _) => {
                let lo = v.clone().ge(StagedVal::i64(*min))?;
                if *bits >= 63 {
                    return Ok(lo);
                }
                let hi = min.saturating_add((1i64 << bits) - 1);
                lo.and(v.clone().le(StagedVal::i64(hi))?)
            }
            (Field::Enum { values, .. }, r) => {
                let mut any = StagedVal::bool(false);
                for x in values {
                    let k = r.konst(x, u)?.expect("checked");
                    any = any.or(eq(r, v, &k, u)?)?;
                }
                Ok(any)
            }
            (Field::BitSet { universe, .. }, _) => {
                let allowed = universe
                    .iter()
                    .fold(0u64, |m, x| m | 1 << u.index(x).expect("checked"));
                v.clone()
                    .bit_and(StagedVal::u64(!allowed))?
                    .eq(StagedVal::u64(0))
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) => {
                let mut all = StagedVal::bool(true);
                for (i, (f, r)) in fs.iter().zip(rs).enumerate() {
                    all = all.and(f.fits(&v.clone().field(i as u32)?, r, u)?)?;
                }
                Ok(all)
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                let mut all = StagedVal::bool(true);
                for (i, (n, r)) in rs.iter().enumerate() {
                    let (_, f) = fs.iter().find(|(m, _)| m == n).expect("checked");
                    all = all.and(f.fits(&v.clone().field(i as u32)?, r, u)?)?;
                }
                Ok(all)
            }
            (Field::Fun { keys, range }, Rep::Fun(_, r)) => {
                let want = keys
                    .iter()
                    .fold(0u64, |m, x| m | 1 << u.index(x).expect("checked"));
                let mut all = v.clone().field(0)?.eq(StagedVal::u64(want))?;
                for (key, f) in keys.iter().zip(range) {
                    let g = u.index(key).expect("checked") as u64;
                    let at = v.clone().field(1)?.index(StagedVal::u64(g))?;
                    all = all.and(f.fits(&at, r, u)?)?;
                }
                Ok(all)
            }
            _ => unreachable!("a field written in a form it was checked against"),
        }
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
    ) -> BuildResult<()> {
        match (self, rep) {
            (Field::Bool(l), _) => write(b, place.clone(), *l, v.clone()),
            (Field::Int { leaf, min, .. }, _) => match leaf {
                Some(l) => write(
                    b,
                    place.clone(),
                    *l,
                    v.clone()
                        .wrapping_sub(StagedVal::i64(*min))?
                        .cast(Int::U64)?,
                ),
                None => Ok(()),
            },
            (Field::Enum { leaf, values }, r) => {
                let Some(l) = leaf else { return Ok(()) };
                let mut idx = StagedVal::u64(0);
                for (i, x) in values.iter().enumerate().skip(1) {
                    let k = r.konst(x, u)?.expect("checked");
                    idx = StagedVal::select(eq(r, v, &k, u)?, StagedVal::u64(i as u64), idx)?;
                }
                write(b, place.clone(), *l, idx)
            }
            (Field::BitSet { leaf, universe }, _) => {
                let Some(l) = leaf else { return Ok(()) };
                let mut bits = StagedVal::u64(0);
                for (i, x) in universe.iter().enumerate() {
                    let g = u.index(x).expect("checked");
                    let bit = v
                        .clone()
                        .shift_right(StagedVal::u64(g as u64))?
                        .bit_and(StagedVal::u64(1))?
                        .shift_left(StagedVal::u64(i as u64))?;
                    bits = bits.bit_or(bit)?;
                }
                write(b, place.clone(), *l, bits)
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) => {
                for (i, (f, r)) in fs.iter().zip(rs).enumerate() {
                    f.store(b, place, &v.clone().field(i as u32)?, r, u)?;
                }
                Ok(())
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                for (i, (n, r)) in rs.iter().enumerate() {
                    let (_, f) = fs.iter().find(|(m, _)| m == n).expect("checked");
                    f.store(b, place, &v.clone().field(i as u32)?, r, u)?;
                }
                Ok(())
            }
            (Field::Fun { keys, range }, Rep::Fun(_, r)) => {
                for (key, f) in keys.iter().zip(range) {
                    let g = u.index(key).expect("checked") as u64;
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
            _ => unreachable!("a field written in a form it was checked against"),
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
                    .iter()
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
        }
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
