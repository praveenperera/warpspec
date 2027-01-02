//! Loading a variable from the state words

use warpspec_lir::build::state::{Leaf, read};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedVal};
use warpspec_lir::ir::{Int, Ty};
use warpspec_value::canon::{CanonValue, Node};

use super::super::compare::built_row;
use super::super::mask;
use super::super::rep::{Rep, Universes, index};
use super::super::stop::LR;
use super::super::walk::u64v;
use super::Field;
use super::coding::{
    Coding, Entry, Live, bit_words, expand_words, key_position, konst, named, places, unmatched,
};
use super::runs::packed_seq_runs;

impl Field {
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
                let listed = (values.all().enumerate())
                    .map(|(i, v)| Ok((i as u64, konst(r, v, u)?)))
                    .collect::<LR<Vec<_>>>()?;
                match r {
                    Rep::Variants(rows) => listed_variant(b, &idx, &listed, rows, u)?,
                    _ => chosen(b, &idx, listed, None)?,
                }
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
}

/// The value of `listed` whose code is `idx`. A code of none of them has the value `other`, and
/// without one the last, which every code but the others' then names
fn chosen(
    b: &mut BlockBuilder<'_, '_>,
    idx: &StagedVal,
    mut listed: Vec<(u64, StagedVal)>,
    other: Option<StagedVal>,
) -> LR<StagedVal> {
    let Some(mut acc) = other.or_else(|| listed.pop().map(|(_, v)| v)) else {
        return unmatched();
    };
    for (i, v) in listed.into_iter().rev() {
        acc = StagedVal::select(idx.clone().eq(u64v(i))?, v, acc)?;
        acc = b.share("decoded", acc)?;
    }
    Ok(acc)
}

/// [`chosen`] of records of several shapes. Each shape's part is chosen among the values of that
/// shape, so no value writes out the parts of the others
fn listed_variant(
    b: &mut BlockBuilder<'_, '_>,
    idx: &StagedVal,
    listed: &[(u64, StagedVal)],
    rows: &[Rep],
    u: &Universes,
) -> LR<StagedVal> {
    let mut of_row = vec![Vec::new(); rows.len()];
    let mut tags = Vec::with_capacity(listed.len());
    for (i, v) in listed {
        let Some(row) = built_row(v).filter(|row| *row < rows.len()) else {
            return unmatched();
        };
        tags.push((*i, v.part(0)?));
        of_row[row].push((*i, v.part(index(row + 1)?)?));
    }
    let mut parts = vec![chosen(b, idx, tags, None)?];
    for (row, values) in rows.iter().zip(of_row) {
        parts.push(chosen(b, idx, values, Some(row.zero(u)?))?);
    }
    Ok(StagedVal::tuple(parts))
}
