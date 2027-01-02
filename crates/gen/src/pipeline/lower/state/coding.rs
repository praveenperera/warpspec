//! The bits an enumerated value or the members of a set take

use std::cell::OnceCell;

use warpspec_lir::build::state::{Leaf, read};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedVal, TypedVal};
use warpspec_lir::ir::{Int, Ty};
use warpspec_value::canon::{CanonValue, Node};

use super::super::compare::eq;
use super::super::mask;
use super::super::rep::{Keys, Kind, Rep, Universes};
use super::super::stop::{LR, bug, carry};
use super::super::walk::u64v;
use super::Field;
use super::plan::distinct;
use crate::pipeline::schema::WORD_MEMBERS;

/// An enumeration's values: at least one, no two equal, so each index names one value
#[derive(Clone, Debug)]
pub struct EnumValues {
    pub(super) init: Vec<CanonValue>,
    pub(super) last: CanonValue,
    pub(super) handles: OnceCell<String>,
}

impl EnumValues {
    /// The values of a layout's enumeration, none when it has no value or two equal ones
    pub(in crate::pipeline::lower) fn new(values: &[CanonValue]) -> Option<Self> {
        let (last, init) = values.split_last()?;
        distinct(values).then(|| EnumValues {
            init: init.to_vec(),
            last: last.clone(),
            handles: OnceCell::new(),
        })
    }

    /// Every value, in index order
    pub(in crate::pipeline::lower) fn all(&self) -> impl Iterator<Item = &CanonValue> {
        self.init.iter().chain(std::iter::once(&self.last))
    }

    pub(super) fn len(&self) -> usize {
        self.init.len() + 1
    }
}

/// The constant `v` in the register form `r`, which the layout check proved it has
pub(super) fn konst(r: &Rep, v: &CanonValue, u: &Universes) -> LR<StagedVal> {
    match r.konst(v, u)? {
        Some(x) => Ok(x),
        None => bug(format!(
            "the layout value {v} has no register form, which the check proves"
        )),
    }
}

/// The bit `v` has in a set of form `rep`, which the layout check proved it has
pub(super) fn bit(rep: &Rep, u: &Universes, v: &CanonValue) -> LR<usize> {
    match rep {
        Rep::Set(k) if Kind::of_value(v) == Some(*k) => placed(u.index(v), v),
        Rep::Mask(id) => placed(u.universe(*id).position(v), v),
        _ => bug("a bit set over values of another kind than its sort's members"),
    }
}

/// The bit each member of `universe` has in a set of form `rep`
pub(super) fn places(rep: &Rep, u: &Universes, universe: &[CanonValue]) -> LR<Vec<usize>> {
    universe.iter().map(|v| bit(rep, u, v)).collect()
}

/// The words a set of form `rep` takes
pub(super) fn bit_words(rep: &Rep, u: &Universes) -> usize {
    match rep {
        Rep::Mask(id) => mask::words(u.universe(*id).len()),
        _ => 1,
    }
}

/// The position of the key `v` among the keys of `k`, which the layout check proved it has
pub(super) fn key_position(u: &Universes, k: Keys, v: &CanonValue) -> LR<usize> {
    placed(u.key_index(k, v), v)
}

/// [`key_position`] of each of `keys`
pub(super) fn key_positions(u: &Universes, k: Keys, keys: &[CanonValue]) -> LR<Vec<usize>> {
    keys.iter().map(|v| key_position(u, k, v)).collect()
}

pub(super) fn placed(at: Option<usize>, v: &CanonValue) -> LR<usize> {
    match at {
        Some(g) => Ok(g),
        None => bug(format!(
            "the layout value {v} is outside the universes, which the check proves"
        )),
    }
}

/// The field of record `fs` named `n`, which the layout check proved it has
pub(super) fn named<'f>(fs: &'f [(String, Field)], n: &str) -> LR<&'f Field> {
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
    pub(super) live: Live,
}

/// When a state holds an entry, whose bits are zero in a state that does not
pub(super) enum Live {
    Always,
    /// Where the length in this leaf reaches this position
    Within(Leaf, u64),
    /// Where the presence bits in this leaf have this one
    Present(Leaf, u64),
}

impl<'f> Entry<'f> {
    /// A part every state has
    pub fn always(field: &'f Field, rep: &'f Rep) -> Self {
        Self {
            field,
            rep,
            live: Live::Always,
        }
    }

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
pub(super) enum Coding {
    /// The values are consecutive from this one
    Consecutive { first: i64, last: i64 },
    /// The values are these bits of a universe of at most 64, in its order
    Ranked(u64),
}

impl Coding {
    /// The coding of `values` held as `rep`, none where a code has to be searched for
    pub(super) fn of(values: &EnumValues, rep: &Rep, u: &Universes) -> Option<Self> {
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
    pub(super) fn fits(&self, v: &StagedVal) -> BuildResult<StagedVal> {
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
    pub(super) fn code(&self, v: &StagedVal) -> BuildResult<StagedVal> {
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
pub(super) fn unmatched<T>() -> LR<T> {
    bug("a layout part used in a form the check proved it agrees with")
}

/// The members of `universe` whose bits are set in `words`, listed in its order
pub(in crate::pipeline::lower) fn expand_words(
    b: &mut BlockBuilder<'_, '_>,
    words: &[StagedVal],
    universe: &[CanonValue],
    rep: &Rep,
    u: &Universes,
) -> LR<StagedVal> {
    let Rep::Members(elem, cap) = rep else {
        return unmatched();
    };
    if universe.len() > *cap as usize || universe.len().div_ceil(WORD_MEMBERS) > words.len() {
        return bug("mask wider than its temporary");
    }
    let out = b.let_val("ordered", rep.zero(u)?)?;
    // a walk over the bits takes a few instructions for any number of integers
    if words.len() > 1
        && matches!(**elem, Rep::Int)
        && let Some((min, _)) = interval(universe)
    {
        for (word, first) in words.iter().zip((min..).step_by(WORD_MEMBERS)) {
            let left = b.let_val("left", word.clone())?;
            b.while_loop(left.get().ne(StagedVal::u64(0))?, |b| {
                let bit = TypedVal::<u64>::from_val(left.get())?.trailing_zeros();
                let x = (bit.into_val().cast(Int::I64)?).wrapping_add(StagedVal::i64(first))?;
                let n = b.share("n", out.get().field(0)?)?;
                b.assign(out.place().field(1)?.index(n.clone())?, x)?;
                b.assign(out.place().field(0)?, n.wrapping_add(StagedVal::u64(1))?)?;
                let rest = left.get().wrapping_sub(StagedVal::u64(1))?;
                b.assign_local(&left, left.get().bit_and(rest)?)
            })?;
        }
        return Ok(out.get());
    }
    for (j, x) in universe.iter().enumerate() {
        let v = konst(elem, x, u)?;
        let live = words[j / WORD_MEMBERS]
            .clone()
            .bit_and(StagedVal::u64(1u64 << (j % WORD_MEMBERS)))?
            .ne(StagedVal::u64(0))?;
        b.if_then(live, |b| {
            let n = out.get().field(0)?;
            b.assign(out.place().field(1)?.index(n.clone())?, v)?;
            b.assign(out.place().field(0)?, n.wrapping_add(StagedVal::u64(1))?)
        })?;
    }
    Ok(out.get())
}

/// Whether every member of the sorted list `set` is in `universe`
pub(super) fn listed_within(
    b: &mut BlockBuilder<'_, '_>,
    set: &StagedVal,
    universe: &[CanonValue],
    elem: &Rep,
    u: &Universes,
) -> LR<StagedVal> {
    let n = b.share("len", set.clone().field(0)?)?;
    if let Some((min, max)) = interval(universe) {
        // the members are in order, so the least and the greatest tell of the rest
        let at = |i: StagedVal| set.clone().field(1)?.index(i);
        let last = StagedVal::select(
            n.clone().eq(u64v(0))?,
            u64v(0),
            n.clone().wrapping_sub(u64v(1))?,
        )?;
        let within =
            (at(u64v(0))?.ge(StagedVal::i64(min))?).and(at(last)?.le(StagedVal::i64(max))?)?;
        return Ok(n.eq(u64v(0))?.or(within)?);
    }
    let mut count = u64v(0);
    for word in encode_words(b, set, universe, elem, u)? {
        let ones = TypedVal::<u64>::from_val(word)?.count_ones();
        count = count.wrapping_add(ones.cast::<u64>().into_val())?;
    }
    Ok(count.eq(n)?)
}

/// The sorted list `set` as one bit for each of `universe`, 64 to a word. A member that is not
/// one of them has no bit
pub(super) fn encode_words(
    b: &mut BlockBuilder<'_, '_>,
    set: &StagedVal,
    universe: &[CanonValue],
    elem: &Rep,
    u: &Universes,
) -> LR<Vec<StagedVal>> {
    let count = universe.len().div_ceil(WORD_MEMBERS);
    if count > 1
        && let Some((min, max)) = interval(universe)
    {
        let words = b.let_val(
            "bits",
            StagedVal::array(Ty::Int(Int::U64), vec![u64v(0); count])?,
        )?;
        b.for_range_val("j", u64v(0), set.clone().field(0)?, |b, j| {
            let x = b.share("member", set.clone().field(1)?.index(j)?)?;
            let within =
                (x.clone().ge(StagedVal::i64(min))?).and(x.clone().le(StagedVal::i64(max))?)?;
            b.if_then(within, |b| {
                let at = x.wrapping_sub(StagedVal::i64(min))?.cast(Int::U64)?;
                let at = b.share("at", at)?;
                let word = b.share("word", at.clone().shift_right(u64v(6))?)?;
                let bit = u64v(1).shift_left(at.bit_and(u64v(63))?)?;
                let held = words.get().index(word.clone())?.bit_or(bit)?;
                b.assign(words.place().index(word)?, held)
            })
        })?;
        return (0..count)
            .map(|i| Ok(words.get().index(u64v(i as u64))?))
            .collect();
    }
    (universe.chunks(WORD_MEMBERS))
        .map(|chunk| encode_mask(b, set, chunk, elem, u))
        .collect()
}

fn encode_mask(
    b: &mut BlockBuilder<'_, '_>,
    set: &StagedVal,
    universe: &[CanonValue],
    elem: &Rep,
    u: &Universes,
) -> LR<StagedVal> {
    if universe.len() > WORD_MEMBERS {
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
pub(in crate::pipeline::lower) fn interval(values: &[CanonValue]) -> Option<(i64, i64)> {
    let int = |v: &CanonValue| match v.node() {
        Node::Int(i) => Some(i64::from(i)),
        _ => None,
    };
    let (min, max) = (int(values.first()?)?, int(values.last()?)?);
    (values.iter().map(int).eq((min..=max).map(Some))).then_some((min, max))
}
