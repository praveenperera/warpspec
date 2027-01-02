//! Many slots of one scalar form, read and written by a loop over a table of their places
//!
//! Code for each slot would take thousands of statements for a sequence of a thousand numbers.
//! A slot keeps the word, the offset, the width and the range its own layout gives it

use std::cell::OnceCell;

use warpspec_lir::build::state::Leaf;
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedPlace, StagedVal};
use warpspec_lir::ir::Int;

use super::super::rep::{Rep, Universes, bit_mask, index};
use super::super::walk::u64v;
use super::Field;
use super::coding::Coding;

/// The fewest slots a table is made for
const LOOPED: usize = 64;

/// The slots of a sequence, a sparse set or a function, in order
#[derive(Clone, Debug)]
pub struct Slots {
    fields: Vec<Field>,
    table: OnceCell<Table>,
}

impl Slots {
    pub(super) fn new(fields: Vec<Field>) -> Self {
        Self {
            fields,
            table: OnceCell::new(),
        }
    }

    pub(in crate::pipeline::lower) fn as_slice(&self) -> &[Field] {
        &self.fields
    }

    pub(in crate::pipeline::lower) fn get(&self, i: usize) -> Option<&Field> {
        self.fields.get(i)
    }

    pub(in crate::pipeline::lower) fn iter(&self) -> std::slice::Iter<'_, Field> {
        self.fields.iter()
    }

    pub(in crate::pipeline::lower) fn len(&self) -> usize {
        self.fields.len()
    }

    /// Makes the table of slots held as `rep`, the slot `i` at place `places[i]` of the register
    /// form. Too few slots, or slots whose parts are not all scalars, have none
    pub(super) fn index(&self, rep: &Rep, places: impl Iterator<Item = usize>, u: &Universes) {
        if self.fields.len() < LOOPED || self.table.get().is_some() {
            return;
        }
        let slots: Vec<&Field> = self.fields.iter().collect();
        if let Some(item) = Item::of(&slots, rep, u) {
            let place = Column::of(places.map(|g| g as u64).collect(), u);
            self.table.get_or_init(|| Table {
                slots: slots.len() as u64,
                place,
                item,
            });
        }
    }

    /// The table, where [`Self::index`] made one
    pub(super) fn table(&self) -> Option<&Table> {
        self.table.get()
    }
}

/// How a loop finds each of many slots
#[derive(Clone, Debug)]
pub(super) struct Table {
    slots: u64,
    /// The place of a slot's value in the register form
    place: Column,
    item: Item,
}

impl Table {
    /// The slots a value of `n` elements has, which a state never exceeds
    fn live(&self, b: &mut BlockBuilder<'_, '_>, n: Option<&StagedVal>) -> BuildResult<StagedVal> {
        let Some(n) = n else {
            return Ok(u64v(self.slots));
        };
        let within = n.clone().lt(u64v(self.slots))?;
        b.share(
            "live",
            StagedVal::select(within, n.clone(), u64v(self.slots))?,
        )
    }

    /// The first `n` slots of `state`, or all, as an array of `len` of `rep`, zero elsewhere
    pub(super) fn read(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        state: &StagedVal,
        n: Option<&StagedVal>,
        (rep, len): (&Rep, u64),
        u: &Universes,
    ) -> BuildResult<StagedVal> {
        let out = b.let_val("slots", StagedVal::fill(rep.zero(u)?, len))?;
        let live = self.live(b, n)?;
        b.for_range_val("j", u64v(0), live, |b, j| {
            let value = self.item.read(b, state, &j)?;
            b.assign(out.place().index(self.place.at(b, &j)?)?, value)
        })?;
        Ok(out.get())
    }

    /// Whether the first `n` slots, or all, can hold the values of the array `xs`
    pub(super) fn fits(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        xs: &StagedVal,
        n: Option<&StagedVal>,
    ) -> BuildResult<StagedVal> {
        let all = b.let_val("all", StagedVal::bool(true))?;
        let live = self.live(b, n)?;
        b.for_range_val("j", u64v(0), live, |b, j| {
            let x = xs.clone().index(self.place.at(b, &j)?)?;
            let fits = self.item.fits(b, &x, &j)?;
            b.assign_local(&all, all.get().and(fits)?)
        })?;
        Ok(all.get())
    }

    /// Writes the values of the array `xs` into the first `n` slots of the state at `state`, or
    /// into all, and zero bits into the rest
    pub(super) fn store(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        state: &StagedPlace,
        xs: &StagedVal,
        n: Option<&StagedVal>,
    ) -> BuildResult<()> {
        let live = self.live(b, n)?;
        b.for_range_val("j", u64v(0), live.clone(), |b, j| {
            let x = xs.clone().index(self.place.at(b, &j)?)?;
            self.item.store(b, state, Some(&x), &j)
        })?;
        if n.is_none() {
            return Ok(());
        }
        b.for_range_val("j", live, u64v(self.slots), |b, j| {
            self.item.store(b, state, None, &j)
        })
    }
}

/// The form all the slots have
#[derive(Clone, Debug)]
enum Item {
    Scalar(Scalar),
    /// The parts of a tuple or record, in the register form's order
    Parts(Vec<Item>),
}

impl Item {
    fn of(slots: &[&Field], rep: &Rep, u: &Universes) -> Option<Self> {
        let parts = |reps: &[&Rep], part: &dyn Fn(&Field, usize) -> Option<Field>| {
            let item = |(i, r): (usize, &&Rep)| {
                let own = (slots.iter().map(|f| part(f, i))).collect::<Option<Vec<_>>>()?;
                Item::of(&own.iter().collect::<Vec<_>>(), r, u)
            };
            (reps.iter().enumerate().map(item))
                .collect::<Option<Vec<_>>>()
                .map(Item::Parts)
        };
        match rep {
            Rep::Bool | Rep::Int | Rep::Atom(_) => Scalar::of(slots, rep, u).map(Item::Scalar),
            Rep::Tuple(rs) => parts(&rs.iter().collect::<Vec<_>>(), &|f, i| match f {
                Field::Tuple(fs) => fs.get(i).cloned(),
                _ => None,
            }),
            Rep::Record(rs) => parts(
                &rs.iter().map(|(_, r)| r).collect::<Vec<_>>(),
                &|f, i| match f {
                    Field::Record(fs) => {
                        (fs.iter().find(|(n, _)| *n == rs[i].0)).map(|(_, f)| f.clone())
                    }
                    _ => None,
                },
            ),
            _ => None,
        }
    }

    fn read(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        state: &StagedVal,
        j: &StagedVal,
    ) -> BuildResult<StagedVal> {
        match self {
            Item::Scalar(x) => x.read(b, state, j),
            Item::Parts(xs) => Ok(StagedVal::tuple(
                xs.iter()
                    .map(|x| x.read(b, state, j))
                    .collect::<BuildResult<_>>()?,
            )),
        }
    }

    fn fits(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: &StagedVal,
        j: &StagedVal,
    ) -> BuildResult<StagedVal> {
        match self {
            Item::Scalar(x) => x.fits(b, v, j),
            Item::Parts(xs) => {
                let mut all = StagedVal::bool(true);
                for (i, x) in xs.iter().enumerate() {
                    let fits = x.fits(b, &v.clone().field(index(i)?)?, j)?;
                    all = b.share("fits", all.and(fits)?)?;
                }
                Ok(all)
            }
        }
    }

    /// Writes `v` into slot `j`, or zero bits
    fn store(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        state: &StagedPlace,
        v: Option<&StagedVal>,
        j: &StagedVal,
    ) -> BuildResult<()> {
        match self {
            Item::Scalar(x) => x.store(b, state, v, j),
            Item::Parts(xs) => xs.iter().enumerate().try_for_each(|(i, x)| {
                let part = v.map(|v| v.clone().field(index(i)?)).transpose()?;
                x.store(b, state, part.as_ref(), j)
            }),
        }
    }
}

/// One scalar of each slot: an integer from `min` to `max`, stored as its distance from `min`
#[derive(Clone, Debug)]
struct Scalar {
    word: Column,
    offset: Column,
    /// The bits the scalar takes, before they are moved to their offset
    mask: Column,
    min: Column,
    max: Column,
    rep: Rep,
}

impl Scalar {
    fn of(slots: &[&Field], rep: &Rep, u: &Universes) -> Option<Self> {
        let mut columns: [Vec<u64>; 5] = Default::default();
        for field in slots {
            let (leaf, min, max): (Option<Leaf>, i64, i64) = match (field, rep) {
                (Field::Bool(leaf), Rep::Bool) => (Some(*leaf), 0, 1),
                (Field::Int { leaf, min, max }, Rep::Int) => (*leaf, *min, *max),
                (Field::Enum { leaf, values }, Rep::Int | Rep::Atom(_)) => {
                    match Coding::of(values, rep, u)? {
                        Coding::Consecutive { first, last } => (*leaf, first, last),
                        Coding::Ranked(_) => return None,
                    }
                }
                _ => return None,
            };
            let (word, offset, mask) = leaf.map_or((0, 0, 0), |l| {
                (l.word(), u64::from(l.off()), bit_mask(l.width()))
            });
            let row = [word, offset, mask, min.cast_unsigned(), max.cast_unsigned()];
            (columns.iter_mut().zip(row)).for_each(|(column, x)| column.push(x));
        }
        let [word, offset, mask, min, max] = columns.map(|column| Column::of(column, u));
        Some(Self {
            word,
            offset,
            mask,
            min,
            max,
            rep: rep.clone(),
        })
    }

    fn read(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        state: &StagedVal,
        j: &StagedVal,
    ) -> BuildResult<StagedVal> {
        let code = (state.clone().index(self.word.at(b, j)?)?)
            .shift_right(self.offset.at(b, j)?)?
            .bit_and(self.mask.at(b, j)?)?;
        let value = (code.cast(Int::I64)?).wrapping_add(self.min.at(b, j)?.cast(Int::I64)?)?;
        match self.rep {
            Rep::Bool => value.ne(StagedVal::i64(0)),
            Rep::Atom(_) => value.cast(Int::U32),
            _ => Ok(value),
        }
    }

    fn fits(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: &StagedVal,
        j: &StagedVal,
    ) -> BuildResult<StagedVal> {
        if matches!(self.rep, Rep::Bool) {
            return Ok(StagedVal::bool(true));
        }
        let v = b.share("checked", v.clone().cast(Int::I64)?)?;
        let above = v.clone().ge(self.min.at(b, j)?.cast(Int::I64)?)?;
        above.and(v.le(self.max.at(b, j)?.cast(Int::I64)?)?)
    }

    fn store(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        state: &StagedPlace,
        v: Option<&StagedVal>,
        j: &StagedVal,
    ) -> BuildResult<()> {
        let at = b.share("at", self.word.at(b, j)?)?;
        let offset = b.share("offset", self.offset.at(b, j)?)?;
        let mask = b.share("mask", self.mask.at(b, j)?)?;
        let word = state.clone().index(at)?;
        let kept = (word.get()).bit_and(mask.clone().shift_left(offset.clone())?.bit_not()?)?;
        let Some(v) = v else {
            return b.assign(word, kept);
        };
        let code = (v.clone().cast(Int::I64)?)
            .wrapping_sub(self.min.at(b, j)?.cast(Int::I64)?)?
            .cast(Int::U64)?
            .bit_and(mask)?;
        b.assign(word, kept.bit_or(code.shift_left(offset)?)?)
    }
}

/// One number for each slot
#[derive(Clone, Debug)]
enum Column {
    /// The same for every slot
    Same(u64),
    /// The slot's own position
    Position,
    /// The numbers in this constant table
    Listed(String),
}

impl Column {
    fn of(values: Vec<u64>, u: &Universes) -> Self {
        match values.first() {
            Some(first) if values.iter().all(|x| x == first) => Column::Same(*first),
            _ if values.iter().zip(0..).all(|(x, i)| *x == i) => Column::Position,
            _ => Column::Listed(u.slot_table(values)),
        }
    }

    fn at(&self, b: &BlockBuilder<'_, '_>, j: &StagedVal) -> BuildResult<StagedVal> {
        match self {
            Column::Same(x) => Ok(u64v(*x)),
            Column::Position => Ok(j.clone()),
            Column::Listed(name) => b.const_val(name)?.index(j.clone()),
        }
    }
}
