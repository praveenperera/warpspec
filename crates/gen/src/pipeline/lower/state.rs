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
//! count holds zero bits, so equal values pack to equal words. A function whose domain changes
//! is one presence bit per key of its universe then one value slot per key, zero bits where
//! the key is absent

mod coding;
mod plan;
mod read;
mod runs;
mod table;
mod write;

use std::collections::BTreeMap;

use coding::EnumValues;
use plan::Fields;
use runs::packed_seq_runs;
use warpspec_lir::build::state::{Leaf, read, write};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedPlace, StagedVal};
use warpspec_sema::hir::VarId;
use warpspec_value::canon::CanonValue;

use super::rep::{Rep, Universes};
use super::stop::{LR, bug};
use super::walk::u64v;
use crate::pipeline::control::Polling;
use crate::pipeline::types::{DeclineReason, LayoutDecision};

pub use coding::Entry;
pub(super) use coding::expand_words;
pub use plan::scalar_rep;
pub(super) use table::Slots;

/// One part of a variable's packed form
#[derive(Clone, Debug)]
pub enum Field {
    Handle(Leaf),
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
    /// One bit per member of `universe`, 64 to a leaf
    BitSet {
        leaves: Vec<Leaf>,
        universe: Vec<CanonValue>,
    },
    Tuple(Vec<Field>),
    Record(Vec<(String, Field)>),
    /// The value at each key, in key order
    Fun {
        keys: Vec<CanonValue>,
        range: Slots,
    },
    /// One presence bit per key of `universe`, 64 to a leaf, then the value at each, zero where
    /// absent
    Map {
        present: Vec<Leaf>,
        universe: Vec<CanonValue>,
        range: Vec<Field>,
    },
    /// The length, then one slot per position up to the capacity
    Seq {
        len: Length,
        elems: Slots,
    },
    /// The member count, then the members in TLC's order, one slot each up to the capacity
    Sparse {
        count: Option<Leaf>,
        elems: Slots,
    },
}

/// How many elements a packed sequence has
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Length {
    Stored(Leaf),
    /// Every sequence of this field has this many, so no state stores it
    Fixed(u32),
}

impl Length {
    pub fn leaf(self) -> Option<Leaf> {
        match self {
            Self::Stored(leaf) => Some(leaf),
            Self::Fixed(_) => None,
        }
    }

    /// The length in `state`
    pub fn read(self, state: &StagedVal) -> BuildResult<StagedVal> {
        match self {
            Self::Stored(leaf) => read(state.clone(), leaf),
            Self::Fixed(n) => Ok(StagedVal::u64(n.into())),
        }
    }

    /// Whether a sequence of length `n` has an element at `j`, none where every one has
    fn holds(self, n: &StagedVal, j: usize) -> BuildResult<Option<StagedVal>> {
        match self {
            Self::Fixed(len) if j < len as usize => Ok(None),
            Self::Stored(_) | Self::Fixed(_) => StagedVal::u64(j as u64).lt(n.clone()).map(Some),
        }
    }

    /// Whether the field holds a sequence of length `n`, whose elements have `slots` places
    fn fits(self, n: &StagedVal, slots: usize) -> BuildResult<StagedVal> {
        match self {
            Self::Stored(_) => n.clone().le(StagedVal::u64(slots as u64)),
            Self::Fixed(len) => n.clone().eq(StagedVal::u64(len.into())),
        }
    }
}

impl Field {
    /// The packed form of `v` in `words` words with the register form it loads into, which holds
    /// every value the packed form does. No other module reads a layout into a packed form, and a
    /// layout with more slots than the register form is refused, naming `var` where there is one
    pub fn loaded(
        v: &LayoutDecision,
        var: Option<VarId>,
        words: u64,
        u: &Universes,
        control: Polling<'_>,
    ) -> LR<(Field, Rep)> {
        let field = Field::of(v, words, control)?;
        let rep = Rep::of(&v.sort, u)?;
        if !field.fits_rep(&rep, u)? {
            return Err(DeclineReason::LayoutLimit {
                var,
                why: format!("the layout of {} holds more than its register form", v.name),
            }
            .into());
        }
        Ok((field, rep))
    }

    fn of(v: &LayoutDecision, words: u64, control: Polling<'_>) -> LR<Field> {
        let placement = v.placement();
        let mut fields = Fields {
            control,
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

    /// Calls `f` on every leaf of this part of the state, in layout order
    pub(super) fn each_leaf(&self, f: &mut dyn FnMut(Leaf) -> BuildResult<()>) -> BuildResult<()> {
        match self {
            Field::Handle(l) | Field::Bool(l) => f(*l),
            Field::Int { leaf, .. } | Field::Enum { leaf, .. } => leaf.map_or(Ok(()), f),
            Field::BitSet { leaves, .. } => leaves.iter().try_for_each(|l| f(*l)),
            Field::Tuple(fs) => fs.iter().try_for_each(|x| x.each_leaf(f)),
            Field::Record(fs) => fs.iter().try_for_each(|(_, x)| x.each_leaf(f)),
            Field::Fun { range, .. } => range.iter().try_for_each(|x| x.each_leaf(f)),
            Field::Map { present, range, .. } => {
                present.iter().try_for_each(|l| f(*l))?;
                range.iter().try_for_each(|x| x.each_leaf(f))
            }
            Field::Sparse { count: n, elems } => {
                n.map_or(Ok(()), &mut *f)?;
                elems.iter().try_for_each(|x| x.each_leaf(f))
            }
            Field::Seq { len, elems } => {
                len.leaf().map_or(Ok(()), &mut *f)?;
                elems.iter().try_for_each(|x| x.each_leaf(f))
            }
        }
    }

    /// Each state word this part has bits in, with their mask. Two values the part holds are
    /// equal exactly where these bits are
    pub fn masks(&self) -> BuildResult<Vec<(u64, u64)>> {
        let mut words: BTreeMap<u64, u64> = BTreeMap::new();
        self.each_leaf(&mut |l| {
            *words.entry(l.word()).or_default() |= l.bits();
            Ok(())
        })?;
        Ok(words.into_iter().collect())
    }

    /// How many leaves this part has
    pub fn leaves(&self) -> usize {
        match self {
            Field::Handle(_) | Field::Bool(_) => 1,
            Field::Int { leaf, .. } | Field::Enum { leaf, .. } => usize::from(leaf.is_some()),
            Field::BitSet { leaves, .. } => leaves.len(),
            Field::Tuple(fs) => fs.iter().map(Field::leaves).sum(),
            Field::Record(fs) => fs.iter().map(|(_, f)| f.leaves()).sum(),
            Field::Fun { range, .. } => range.iter().map(Field::leaves).sum(),
            Field::Map { present, range, .. } => {
                present.len() + range.iter().map(Field::leaves).sum::<usize>()
            }
            Field::Sparse { count: n, elems } => {
                usize::from(n.is_some()) + elems.iter().map(Field::leaves).sum::<usize>()
            }
            Field::Seq { len, elems } => {
                usize::from(len.leaf().is_some()) + elems.iter().map(Field::leaves).sum::<usize>()
            }
        }
    }

    /// Effective leaf count when reading or storing in register form `rep`
    pub fn effective_leaves(&self, rep: &Rep, u: &Universes) -> usize {
        match (self, rep) {
            (Field::Seq { len, elems }, Rep::Seq(e, spec)) => {
                if let Some(id) = spec.pack
                    && let Some(runs) = packed_seq_runs(elems.as_slice(), e, u.seq_pack(id), u)
                {
                    return usize::from(len.leaf().is_some()) + runs.runs.len();
                }
                self.leaves()
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) if fs.len() == rs.len() => fs
                .iter()
                .zip(rs)
                .map(|(f, r)| f.effective_leaves(r, u))
                .sum(),
            (Field::Record(fs), Rep::Record(rs)) => rs
                .iter()
                .filter_map(|(n, r)| fs.iter().find(|(m, _)| m == n).map(|(_, f)| (f, r)))
                .map(|(f, r)| f.effective_leaves(r, u))
                .sum(),
            (Field::Fun { range, .. }, Rep::Fun(_, r)) => {
                range.iter().map(|f| f.effective_leaves(r, u)).sum()
            }
            (Field::Map { present, range, .. }, Rep::Fun(_, r)) => {
                present.len()
                    + range
                        .iter()
                        .map(|f| f.effective_leaves(r, u))
                        .sum::<usize>()
            }
            _ => self.leaves(),
        }
    }

    /// Writes zero bits into every leaf of this part of the state at `place`
    fn clear(&self, b: &mut BlockBuilder<'_, '_>, place: &StagedPlace) -> BuildResult<()> {
        for (word, bits) in self.masks()? {
            let at = place.clone().index(u64v(word))?;
            b.assign(at.clone(), at.get().bit_and(u64v(!bits))?)?;
        }
        Ok(())
    }

    /// Writes this part of `state` into the state at `place` as the bits it is packed in,
    /// which a value a state holds already fits
    pub fn copy(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        place: &StagedPlace,
        state: &StagedVal,
    ) -> BuildResult<()> {
        let mut words: BTreeMap<u64, (u64, u64)> = BTreeMap::new();
        self.each_leaf(&mut |l| {
            words.entry(l.word()).or_insert((l.state_words(), 0)).1 |= l.bits();
            Ok(())
        })?;
        for (word, (state_words, bits)) in words {
            let whole = Leaf::new(state_words, word, 0, 64)?;
            let mut value = read(state.clone(), whole)?;
            if bits != u64::MAX {
                let kept = place
                    .clone()
                    .index(u64v(word))?
                    .get()
                    .bit_and(u64v(!bits))?;
                value = kept.bit_or(value.bit_and(u64v(bits))?)?;
            }
            write(b, place.clone(), whole, value)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use warpspec_sema::hir::VarId;
    use warpspec_value::canon::{NameTable, Tree};

    use super::Field;
    use crate::pipeline::control::{PollState, Polling, Unbounded};
    use crate::pipeline::lower::stop::{LR, Stop};
    use crate::pipeline::types::{
        Bounds, DeclineReason, LayoutDecision, Slots, Sort, VarRepr, Width,
    };

    fn var_layout(name: &str, repr: VarRepr) -> LayoutDecision {
        LayoutDecision::placed(
            VarId::from_index(0),
            name.into(),
            Sort::Int,
            Bounds::None,
            repr,
            Width::ZERO,
        )
        .expect("placement fits")
    }

    fn of(layout: &LayoutDecision, words: u64) -> LR<Field> {
        let state = PollState::default();
        Field::of(layout, words, Polling::new(&Unbounded, &state))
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
                range: Slots::alike(repr),
            };
        }
        let layout = var_layout("f", repr);
        assert!(matches!(
            of(&layout, 1),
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
        assert!(matches!(of(&layout, 1), Err(Stop::Bug(_))));
    }

    #[test]
    fn wide_function_of_tuples_within_state_words_unrolls() {
        let tree = Tree::new(NameTable::new(std::iter::empty()));
        let keys: Vec<_> = (0..12_000).map(|i| tree.int(i)).collect();
        let repr = VarRepr::Function {
            keys,
            range: Slots::alike(VarRepr::Tuple(vec![VarRepr::Bool, VarRepr::Bool])),
        };
        let layout = var_layout("f", repr);
        assert_eq!(layout.bit_width().words_u64(), 375);
        assert!(of(&layout, 375).is_ok());
    }
}
