//! Loading a variable from the state words

use warpspec_lir::build::state::{Leaf, read};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedVal};
use warpspec_lir::ir::{Int, Ty};
use warpspec_value::canon::{CanonValue, Node};

use super::super::mask;
use super::super::rep::{Rep, Universes};
use super::super::stop::LR;
use super::super::walk::u64v;
use super::coding::{
    Coding, Entry, Live, bit_words, expand_words, key_position, key_positions, konst, named,
    places, unmatched,
};
use super::runs::packed_seq_runs;
use super::{Field, Length, WRITTEN_OUT};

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
                    live: Live::Present(*present.get(i / 64)?, i as u64 % 64),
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
                    live: match *len {
                        Length::Stored(len) => Live::Within(len, i as u64),
                        Length::Fixed(_) => Live::Always,
                    },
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
                if let Some(table) = range.table() {
                    let held = key_positions(u, *k, keys)?;
                    return Ok(StagedVal::tuple(vec![
                        u.present(*k).only(held.into_iter())?,
                        table.read(b, state, None, (r, n as u64), u)?,
                    ]));
                }
                let mut held = Vec::with_capacity(keys.len());
                let mut vals: Vec<Option<StagedVal>> = vec![None; n];
                for (key, f) in keys.iter().zip(range.iter()) {
                    let g = key_position(u, *k, key)?;
                    held.push(g);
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
                    u.present(*k).only(held.into_iter())?,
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
                let mut held = Vec::with_capacity(present.len());
                for l in present {
                    held.push(b.share("keys", read(state.clone(), *l)?)?);
                }
                let places = key_positions(u, *k, universe)?;
                let slots = u.present(*k);
                let words = mask::moved(&held, places.into_iter().enumerate(), slots.words())?;
                let mut vals: Vec<Option<StagedVal>> = vec![None; u.keys(*k).len()];
                for (i, (key, f)) in universe.iter().zip(range).enumerate() {
                    let g = key_position(u, *k, key)?;
                    let bit = (held[i / 64].clone())
                        .shift_right(u64v(i as u64 % 64))?
                        .bit_and(u64v(1))?;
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
                StagedVal::tuple(vec![slots.held(words)?, StagedVal::array(r.ty(u), elems)?])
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
                if let Some(table) = elems.table() {
                    let slots = table.read(b, state, Some(&n), (e, u64::from(*cap)), u)?;
                    return Ok(StagedVal::tuple(vec![n, slots]));
                }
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
                let n = b.share("len", len.read(state)?)?;
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    let mut words = vec![u64v(0); pack.data_words()];
                    if let Some(runs) = packed_seq_runs(elems.as_slice(), e, pack, u) {
                        for run in runs.runs {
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
                            let live = match len.holds(&n, j)? {
                                Some(held) => StagedVal::select(held, code, u64v(0))?,
                                None => code,
                            };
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
                } else if let Some(table) = elems.table() {
                    let held = len.leaf().is_some().then_some(&n);
                    let slots = table.read(b, state, held, (e, u64::from(spec.cap)), u)?;
                    StagedVal::tuple(vec![n, slots])
                } else if let Some(elem) = elems.as_slice().first()
                    && elems.len() > WRITTEN_OUT
                    && elem.leaves() == 0
                {
                    // every element is the one value its slot takes no bits for
                    let seq = b.let_val("seq", rep.zero(u)?)?;
                    b.assign(seq.place().field(0)?, n.clone())?;
                    let x = elem.read(b, state, e, u)?;
                    let x = b.share("elem", x)?;
                    b.for_range_val("j", u64v(0), n, |b, j| {
                        b.assign(seq.place().field(1)?.index(j)?, x)
                    })?;
                    seq.get()
                } else {
                    let mut parts = Vec::with_capacity(spec.cap as usize);
                    for j in 0..spec.cap as usize {
                        parts.push(match elems.get(j) {
                            // a slot past the length reads as the zero its register form pads with
                            Some(f) => {
                                let x = f.read(b, state, e, u)?;
                                match len.holds(&n, j)? {
                                    Some(held) => StagedVal::select(held, x, e.zero(u)?)?,
                                    None => x,
                                }
                            }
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
