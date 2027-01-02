//! The factors `canon` sorts instead of walking
//!
//! Where a factor holds every permutation of its model values, and each part of a state its
//! members move belongs to one of those values, a member only gives the parts of one value to
//! another: the bit of each in a set, or what a function holds at each. The parts in order are
//! then the same in every state of an orbit and, since every order is some member's image, they
//! stand for the orbit. That order is not TLC's least image, so a VIEW, which TLC evaluates on
//! the least image, still walks the members

use warpspec_lir::build::state::{Leaf, read, write};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedLocal, StagedVal as V};
use warpspec_value::canon::CanonValue;

use super::super::state::{Field, Length, Slots};
use super::super::stop::LR;
use super::super::walk::{Lowering, u64v};
use crate::pipeline::symmetry::Group;

/// The most leaves the values of a factor have together, past which reading and writing each
/// outgrows a walk's code
const MAX_SORTED_LEAVES: usize = 256;

/// For each model value of a factor, the leaves of the state that belong to it. The leaves at
/// one place of two values encode alike, so exchanging all of them exchanges the values
pub(super) struct Columns(Vec<Vec<Leaf>>);

impl Columns {
    /// The leaves of factor `f`'s model values in the variables `moving`, none where its members
    /// do more than exchange them or where they take more than a word
    pub(super) fn of(
        l: &Lowering<'_>,
        group: &Group,
        moving: &[usize],
        f: usize,
    ) -> LR<Option<Self>> {
        if !group.is_symmetric(f) {
            return Ok(None);
        }
        let mut columns = Gather {
            l,
            group,
            f,
            leaves: vec![Vec::new(); group.factor_atoms(f).len()],
        };
        for &i in moving {
            if !columns.add(&l.fields[i])? {
                return Ok(None);
            }
        }
        let leaves = columns.leaves;
        let widths = |c: &Vec<Leaf>| c.iter().map(|l| l.width()).sum::<u32>();
        let count: usize = leaves.iter().map(Vec::len).sum();
        let fits = count <= MAX_SORTED_LEAVES && leaves.iter().all(|c| widths(c) <= 64);
        Ok(fits.then_some(Self(leaves)))
    }

    /// Whether each of the model values has one leaf at most
    pub(super) fn is_narrow(&self) -> bool {
        self.0.iter().all(|leaves| leaves.len() < 2)
    }

    /// Puts what the state `t` holds for each of the model values in order
    pub(super) fn sort(&self, b: &mut BlockBuilder<'_, '_>, t: &StagedLocal) -> BuildResult<()> {
        if self.0.iter().all(Vec::is_empty) {
            return Ok(());
        }
        let mut held = Vec::with_capacity(self.0.len());
        for column in &self.0 {
            let mut all: Option<V> = None;
            let mut at = 0;
            for &leaf in column {
                let x = read(t.get(), leaf)?;
                all = Some(match all {
                    None => x,
                    Some(lower) => lower.bit_or(x.shift_left(V::u32(at))?)?,
                });
                at += leaf.width();
            }
            held.push(b.let_val("held", all.unwrap_or_else(|| u64v(0)))?);
        }
        // a network, so sorting branches on no state
        for i in 1..held.len() {
            for j in (0..i).rev() {
                let a = b.let_val("a", held[j].get())?;
                let c = held[j + 1].get();
                let ordered = b.share("ordered", a.get().le(c.clone())?)?;
                let low = V::select(ordered.clone(), a.get(), c.clone())?;
                let high = V::select(ordered, c, a.get())?;
                b.assign_local(&held[j], low)?;
                b.assign_local(&held[j + 1], high)?;
            }
        }
        for (column, held) in self.0.iter().zip(&held) {
            let mut at = 0;
            for &leaf in column {
                // the write drops the bits above the leaf's
                let x = match at {
                    0 => held.get(),
                    _ => held.get().shift_right(V::u32(at))?,
                };
                write(b, t.place(), leaf, x)?;
                at += leaf.width();
            }
        }
        Ok(())
    }
}

struct Gather<'a> {
    l: &'a Lowering<'a>,
    group: &'a Group,
    f: usize,
    leaves: Vec<Vec<Leaf>>,
}

impl Gather<'_> {
    fn moved<'v>(&self, values: impl IntoIterator<Item = &'v CanonValue>) -> bool {
        let mut values = values.into_iter();
        values.any(|v| self.group.touches(v, Some(self.f)))
    }

    /// Adds the leaves of `field` that belong to a model value of the factor, or gives false
    /// where a member moves it in any other way
    fn add(&mut self, field: &Field) -> LR<bool> {
        match field {
            Field::BitSet { leaves, universe } => self.add_bits(leaves, universe),
            Field::Fun { keys, range } => self.add_slots(keys, range),
            Field::Map {
                present,
                universe,
                range,
            } => {
                Ok(self.add_bits(present.as_slice(), universe)?
                    && self.add_slots(universe, range)?)
            }
            Field::Tuple(parts) => self.add_all(parts.iter()),
            Field::Record(parts) => self.add_all(parts.iter().map(|(_, part)| part)),
            Field::Handle(_)
            | Field::Bool(_)
            | Field::Int { .. }
            | Field::Enum { .. }
            | Field::Seq { .. }
            | Field::Sparse { .. } => Ok(self.fixed(field)),
        }
    }

    fn add_all<'f>(&mut self, mut parts: impl Iterator<Item = &'f Field>) -> LR<bool> {
        parts.try_fold(true, |local, part| Ok(local && self.add(part)?))
    }

    /// Adds the bit of each member of `universe`, 64 to a leaf
    fn add_bits(&mut self, leaves: &[Leaf], universe: &[CanonValue]) -> LR<bool> {
        let Some(owned) = self.group.owned(self.f, universe, self.l.tree)? else {
            return Ok(false);
        };
        for (column, owned) in self.leaves.iter_mut().zip(owned) {
            for i in owned {
                let Some(leaf) = leaves.get(i / 64) else {
                    return Ok(false);
                };
                let at = leaf.off() + (i % 64) as u32;
                column.push(Leaf::new(leaf.state_words(), leaf.word(), at, 1)?);
            }
        }
        Ok(true)
    }

    /// Adds what is held at each of `keys`
    fn add_slots(&mut self, keys: &[CanonValue], slots: &Slots) -> LR<bool> {
        let Some(owned) = self.group.owned(self.f, keys, self.l.tree)? else {
            return Ok(false);
        };
        if let [first, others @ ..] = owned.as_slice() {
            let slots = slots.as_slice();
            let slots = |keys: &[usize]| keys.iter().map(|&i| &slots[i]).collect::<Vec<_>>();
            let first = slots(first);
            let alike = |other: &Vec<usize>| {
                let other = slots(other);
                first.iter().zip(other).all(|(a, b)| same_encoding(a, b))
            };
            if !first.iter().all(|x| self.fixed(x)) || !others.iter().all(alike) {
                return Ok(false);
            }
        }
        let mut held = vec![false; slots.len()];
        for (column, owned) in self.leaves.iter_mut().zip(owned) {
            for i in owned {
                held[i] = true;
                slots.as_slice()[i].each_leaf(&mut |leaf| {
                    column.push(leaf);
                    Ok(())
                })?;
            }
        }
        let others = slots.iter().zip(held).filter(|(_, held)| !held);
        self.add_all(others.map(|(slot, _)| slot))
    }

    /// Whether no member of the factor gives a value of `field` another one
    fn fixed(&self, field: &Field) -> bool {
        let all = |parts: &[Field]| parts.iter().all(|x| self.fixed(x));
        match field {
            // a handle may hold any value
            Field::Handle(_) => false,
            Field::Bool(_) | Field::Int { .. } => true,
            Field::Enum { values, .. } => !self.moved(values.all()),
            Field::BitSet { universe, .. } => !self.moved(universe),
            Field::Tuple(parts) => all(parts),
            Field::Seq { elems, .. } | Field::Sparse { elems, .. } => all(elems.as_slice()),
            Field::Record(parts) => parts.iter().all(|(_, x)| self.fixed(x)),
            Field::Fun { keys, range } => !self.moved(keys) && all(range.as_slice()),
            Field::Map {
                universe, range, ..
            } => !self.moved(universe) && all(range.as_slice()),
        }
    }
}

/// Whether two parts of a state encode every value alike, leaf by leaf
pub(super) fn same_encoding(a: &Field, b: &Field) -> bool {
    let all = |xs: &[Field], ys: &[Field]| {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same_encoding(x, y))
    };
    let slots = |xs: &Slots, ys: &Slots| all(xs.as_slice(), ys.as_slice());
    let leaf = |x: &Option<Leaf>, y: &Option<Leaf>| x.map(Leaf::width) == y.map(Leaf::width);
    match (a, b) {
        (Field::Bool(x), Field::Bool(y)) => x.width() == y.width(),
        (
            Field::Int {
                leaf: x,
                min: a,
                max: c,
            },
            Field::Int {
                leaf: y,
                min: b,
                max: d,
            },
        ) => leaf(x, y) && a == b && c == d,
        (Field::Enum { leaf: x, values: a }, Field::Enum { leaf: y, values: b }) => {
            leaf(x, y) && a.all().eq(b.all())
        }
        (
            Field::BitSet {
                leaves: x,
                universe: a,
            },
            Field::BitSet {
                leaves: y,
                universe: b,
            },
        ) => a == b && x.iter().map(|l| l.width()).eq(y.iter().map(|l| l.width())),
        (Field::Tuple(a), Field::Tuple(b)) => all(a, b),
        (Field::Record(a), Field::Record(b)) => {
            let alike = |((m, x), (n, y)): (&(String, Field), &(String, Field))| {
                m == n && same_encoding(x, y)
            };
            a.len() == b.len() && a.iter().zip(b).all(alike)
        }
        (Field::Fun { keys: a, range: x }, Field::Fun { keys: b, range: y }) => {
            a == b && slots(x, y)
        }
        (
            Field::Map {
                present: m,
                universe: a,
                range: x,
            },
            Field::Map {
                present: n,
                universe: b,
                range: y,
            },
        ) => leaf(m, n) && a == b && slots(x, y),
        (Field::Seq { len: m, elems: x }, Field::Seq { len: n, elems: y }) => {
            let alike = match (m, n) {
                (Length::Stored(m), Length::Stored(n)) => m.width() == n.width(),
                (Length::Fixed(m), Length::Fixed(n)) => m == n,
                (Length::Stored(_), Length::Fixed(_)) | (Length::Fixed(_), Length::Stored(_)) => {
                    false
                }
            };
            alike && slots(x, y)
        }
        (Field::Sparse { count: m, elems: x }, Field::Sparse { count: n, elems: y }) => {
            leaf(m, n) && slots(x, y)
        }
        _ => false,
    }
}
