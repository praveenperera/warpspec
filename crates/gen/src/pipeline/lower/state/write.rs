//! Writing a variable to the state words, and whether its value fits

use warpspec_lir::build::state::{Leaf, write};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedPlace, StagedVal};
use warpspec_lir::ir::Int;
use warpspec_value::canon::{CanonValue, Node};

use super::super::compare::eq;
use super::super::mask;
use super::super::mask::Bits;
use super::super::rep::{Rep, Universes, bit_mask, graph, index};
use super::super::stop::{LR, carry};
use super::super::walk::u64v;
use super::coding::{
    Coding, encode_words, key_position, key_positions, konst, listed_within, named, places,
    unmatched,
};
use super::runs::packed_seq_runs;
use super::{Field, Length, WRITTEN_OUT};

/// Whether a list of `n` members has `room` and the first `n` members that `at` gives fit `elems`. A layout repeats one element form,
/// so every position takes the same values and one loop can check any number of them
fn first_fit<'b, 'm>(
    b: &mut BlockBuilder<'b, 'm>,
    elems: &[Field],
    (n, room): (StagedVal, StagedVal),
    (rep, u): (&Rep, &Universes),
    at: &dyn Fn(&mut BlockBuilder<'_, 'm>, StagedVal) -> BuildResult<StagedVal>,
) -> LR<StagedVal> {
    let mut all = room;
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
                let held = b.share("keys", v.clone().field(0)?)?;
                let mut all = u
                    .present(*k)
                    .is(&held, key_positions(u, *k, keys)?.into_iter())?;
                if let Some(table) = range.table() {
                    let fits = table.fits(b, &v.clone().field(1)?, None)?;
                    return Ok(all.and(fits)?);
                }
                for (key, f) in keys.iter().zip(range.iter()) {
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
                let present = u.present(*k);
                let places = key_positions(u, *k, universe)?;
                // a key the state has no slot for is never dropped
                let mut all = present.within(&mask, places.into_iter())?;
                for (key, f) in universe.iter().zip(range) {
                    let g = key_position(u, *k, key)? as u64;
                    let absent = present.has(mask.clone(), &u64v(g))?.logical_not()?;
                    let at = v.clone().field(1)?.index(u64v(g))?;
                    all = all.and(absent.or(f.fits(b, &at, r, u)?)?)?;
                    all = b.share("fits", all)?;
                }
                all
            }
            (Field::BitSet { universe, .. }, Rep::Members(e, _)) => {
                listed_within(b, v, universe, e, u)?
            }
            (Field::Sparse { elems, .. }, Rep::Members(e, _)) => {
                let n = b.share("len", v.clone().field(0)?)?;
                let room = n.clone().le(StagedVal::u64(elems.len() as u64))?;
                if let Some(table) = elems.table() {
                    let fits = table.fits(b, &v.clone().field(1)?, Some(&n))?;
                    return Ok(room.and(fits)?);
                }
                let at = |_: &mut BlockBuilder<'_, '_>, j| v.clone().field(1)?.index(j);
                first_fit(b, elems.as_slice(), (n, room), (e, u), &at)?
            }
            (Field::Seq { len, elems }, Rep::Seq(e, spec)) => {
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    let n = b.share("len", pack.len(v)?)?;
                    let room = len.fits(&n, elems.len())?;
                    if packed_seq_runs(elems.as_slice(), e, pack, u).is_some_and(|r| r.covers) {
                        return Ok(room);
                    }
                    let at = |b: &mut BlockBuilder<'_, '_>, j| pack.get(b, v, j);
                    first_fit(b, elems.as_slice(), (n, room), (e, u), &at)?
                } else {
                    let n = b.share("len", v.clone().field(0)?)?;
                    let room = len.fits(&n, elems.len())?;
                    if let Some(table) = elems.table() {
                        let fits = table.fits(b, &v.clone().field(1)?, Some(&n))?;
                        return Ok(room.and(fits)?);
                    }
                    let at = |_: &mut BlockBuilder<'_, '_>, j| v.clone().field(1)?.index(j);
                    first_fit(b, elems.as_slice(), (n, room), (e, u), &at)?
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
                let held = u.present(*k);
                let places = key_positions(u, *k, universe)?;
                for (key, f) in universe.iter().zip(range) {
                    let g = key_position(u, *k, key)? as u64;
                    let here = held.has(mask.clone(), &u64v(g))?;
                    let at = v.clone().field(1)?.index(u64v(g))?;
                    carry(|k| {
                        b.if_else(
                            here,
                            |b| k.hold(f.store(b, place, at, r, u)),
                            |b| f.clear(b, place),
                        )
                    })?;
                }
                let from = places.into_iter().enumerate().map(|(i, g)| (g, i));
                let words = mask::moved(held.bits(&mask)?.words(), from, present.len())?;
                for (l, w) in present.iter().zip(words) {
                    write(b, place.clone(), *l, w)?;
                }
                Ok(())
            }
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                if let Some(table) = range.table() {
                    return Ok(table.store(b, place, &v.field(1)?, None)?);
                }
                for (key, f) in keys.iter().zip(range.iter()) {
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
                let words = encode_words(b, &v, universe, e, u)?;
                for (l, bits) in leaves.iter().zip(words) {
                    write(b, place.clone(), *l, bits)?;
                }
                Ok(())
            }
            (Field::Sparse { count: len, elems }, Rep::Members(e, _)) => {
                let n = b.share("len", v.clone().field(0)?)?;
                if let Some(l) = len {
                    write(b, place.clone(), *l, n.clone())?;
                }
                if let Some(table) = elems.table() {
                    return Ok(table.store(b, place, &v.field(1)?, Some(&n))?);
                }
                for (j, f) in written(elems.as_slice()) {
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
                    if let Some(l) = len.leaf() {
                        write(b, place.clone(), l, n.clone())?;
                    }
                    if let Some(runs) = packed_seq_runs(elems.as_slice(), e, pack, u) {
                        for run in runs.runs {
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
                    for (j, f) in written(elems.as_slice()) {
                        if j >= pack.cap as usize {
                            f.clear(b, place)?;
                            continue;
                        }
                        let Some(held) = len.holds(&n, j)? else {
                            let at = pack.get_const(b, &v, j)?;
                            f.store(b, place, at, e, u)?;
                            continue;
                        };
                        carry(|k| {
                            b.if_else(
                                held,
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
                    if let Some(l) = len.leaf() {
                        write(b, place.clone(), l, n.clone())?;
                    }
                    if let Some(table) = elems.table() {
                        let held = len.leaf().is_some().then_some(&n);
                        return Ok(table.store(b, place, &v.field(1)?, held)?);
                    }
                    for (j, f) in written(elems.as_slice()) {
                        let at = v.clone().field(1)?.index(StagedVal::u64(j as u64))?;
                        let Some(held) = len.holds(&n, j)? else {
                            f.store(b, place, at, e, u)?;
                            continue;
                        };
                        carry(|k| {
                            b.if_else(
                                held,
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
                for (i, (key, f)) in keys.iter().zip(range.iter()).enumerate() {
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
                for (key, x) in &g {
                    let i = universe
                        .iter()
                        .position(|k| k == key)
                        .ok_or_else(|| format!("{key} is none of the variable's keys"))?;
                    put(out, &present.get(i / 64).copied(), 1 << (i % 64));
                    range[i].pack(x, u, out)?;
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
                match len {
                    Length::Stored(leaf) => put(out, &Some(*leaf), xs.len() as u64),
                    Length::Fixed(n) if xs.len() == *n as usize => {}
                    Length::Fixed(n) => {
                        return Err(format!("{v} has not the {n} elements every state's has"));
                    }
                }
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
