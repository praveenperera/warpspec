//! Writing a variable to the state words, and whether its value fits

use warpspec_lir::build::state::{Leaf, write};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedPlace, StagedVal, TypedVal};
use warpspec_lir::ir::Int;
use warpspec_value::canon::{CanonValue, Node};

use super::super::compare::eq;
use super::super::mask;
use super::super::mask::Bits;
use super::super::rep::{MAX_UNIVERSE, Rep, Universes, bit_mask, graph, index};
use super::super::stop::{LR, carry};
use super::super::walk::u64v;
use super::coding::{Coding, encode_mask, key_position, konst, named, places, unmatched};
use super::runs::packed_seq_runs;
use super::{Field, WRITTEN_OUT};

/// Whether the first `n` members that `at` gives fit `elems`. A layout repeats one element form,
/// so every position takes the same values and one loop can check any number of them
fn first_fit<'b, 'm>(
    b: &mut BlockBuilder<'b, 'm>,
    elems: &[Field],
    n: StagedVal,
    (rep, u): (&Rep, &Universes),
    at: &dyn Fn(&mut BlockBuilder<'_, 'm>, StagedVal) -> BuildResult<StagedVal>,
) -> LR<StagedVal> {
    let room = u64v(elems.len() as u64);
    let mut all = n.clone().le(room)?;
    match elems.first() {
        Some(elem) if elems.len() > WRITTEN_OUT => {
            let fits = b.let_val("fits", all)?;
            carry(|held| {
                b.if_then(fits.get(), |b| {
                    b.for_range_val("j", u64v(0), n, |b, j| {
                        let x = at(b, j)?;
                        let fit = held.hold(elem.fits(b, &x, rep, u))?;
                        b.assign_local(&fits, fits.get().and(fit)?)
                    })
                })
            })?;
            Ok(fits.get())
        }
        _ => {
            for (j, f) in elems.iter().enumerate() {
                let j = u64v(j as u64);
                let x = at(b, j.clone())?;
                let past = j.ge(n.clone())?;
                all = all.and(past.or(f.fits(b, &x, rep, u)?)?)?;
                all = b.share("fits", all)?;
            }
            Ok(all)
        }
    }
}

/// The positions of `elems` that take bits. One of a single value takes none, so there is
/// nothing to write however many there are
fn written(elems: &[Field]) -> impl Iterator<Item = (usize, &Field)> {
    elems.iter().enumerate().filter(|(_, f)| f.leaves() > 0)
}

impl Field {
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
                let at = |_: &mut BlockBuilder<'_, '_>, j| v.clone().field(1)?.index(j);
                first_fit(b, elems, n, (e, u), &at)?
            }
            (Field::Seq { elems, .. }, Rep::Seq(e, spec)) => {
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    let n = b.share("len", pack.len(v)?)?;
                    if packed_seq_runs(elems, e, pack, u).is_some() {
                        return Ok(n.le(StagedVal::u64(elems.len() as u64))?);
                    }
                    let at = |b: &mut BlockBuilder<'_, '_>, j| pack.get(b, v, j);
                    first_fit(b, elems, n, (e, u), &at)?
                } else {
                    let n = b.share("len", v.clone().field(0)?)?;
                    let at = |_: &mut BlockBuilder<'_, '_>, j| v.clone().field(1)?.index(j);
                    first_fit(b, elems, n, (e, u), &at)?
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
        if self.leaves() == 0 {
            return Ok(());
        }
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
                for (j, f) in written(elems) {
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
                    for (j, f) in written(elems) {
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
                    for (j, f) in written(elems) {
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

/// Whether every part holds its register form, as [`Field::fits_rep`] answers
pub(super) fn all_fit<'r>(
    parts: impl IntoIterator<Item = (&'r Field, &'r Rep)>,
    u: &Universes,
) -> LR<bool> {
    for (f, r) in parts {
        if !f.fits_rep(r, u)? {
            return Ok(false);
        }
    }
    Ok(true)
}
