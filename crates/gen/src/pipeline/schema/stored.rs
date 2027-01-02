//! What a layout stores, each part with the sort at its place, and the register form the sets
//! of one member sort take from it
//!
//! A [`Stored`] is made only by pairing a sort with its storage ([`Stored::of`]), which fails
//! with a [`FormMismatch`] where the two describe different values. Every pass that picks or
//! sizes a register reads the layout through a [`StoredLayout`], so none of them meets a sort
//! beside another's storage, and [`StoredLayout::set_form`] is the one rule for the form of a
//! set outside the state

use std::fmt;

use warpspec_value::canon::CanonValue;

use super::decision::{LayoutDecision, LayoutPlan};
use super::sort::{Sort, VarRepr};
use crate::pipeline::admission::LowerError;
use crate::pipeline::specialize::sorts;

/// Most values one 64-bit word holds a bit for each of
pub(crate) const WORD_MEMBERS: usize = 64;

/// A sort and a storage that hold different values, which only a defect in the compiler pairs
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FormMismatch {
    sort: Sort,
    repr: VarRepr,
}

impl fmt::Display for FormMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "a layout whose form disagrees with its sort: {:?} stored as {:?}",
            self.sort, self.repr
        )
    }
}

impl From<FormMismatch> for LowerError {
    fn from(mismatch: FormMismatch) -> Self {
        LowerError::Internal(mismatch.to_string())
    }
}

/// One part of a layout: the sort of the values at its place and the storage that holds them
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Stored<'l> {
    sort: &'l Sort,
    form: StoredForm<'l>,
}

/// How a layout stores the values of one place
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum StoredForm<'l> {
    /// No value is ever at the place
    Empty,
    /// A handle into the run's arena
    Handle,
    Bool,
    Int {
        min: i64,
        max: i64,
    },
    /// One of these values
    Listed(&'l [CanonValue]),
    /// A set as a bit for each of these members it may have
    Bits {
        elem: &'l Sort,
        universe: &'l [CanonValue],
    },
    /// A set as its members, at most `cap` of them
    Members {
        cap: u32,
        elem: Box<Stored<'l>>,
    },
    Seq {
        max_len: u32,
        elem: Box<Stored<'l>>,
    },
    Tuple(Vec<Stored<'l>>),
    /// Fields in name order
    Record(Vec<(&'l str, Stored<'l>)>),
    /// A function on some or all of `keys`
    Function {
        dom: &'l Sort,
        keys: &'l [CanonValue],
        range: Box<Stored<'l>>,
    },
}

impl<'l> Stored<'l> {
    /// The values of `sort` stored as `repr`
    pub(crate) fn of(sort: &'l Sort, repr: &'l VarRepr) -> Result<Self, FormMismatch> {
        let part = |sort, repr| Self::of(sort, repr).map(Box::new);
        let form = match (sort, repr) {
            (Sort::Bottom, _) => StoredForm::Empty,
            (_, VarRepr::Interned) => StoredForm::Handle,
            (Sort::Bool, VarRepr::Bool) => StoredForm::Bool,
            (Sort::Int, VarRepr::Int { min, max, .. }) => StoredForm::Int {
                min: *min,
                max: *max,
            },
            (_, VarRepr::Enum { values, .. }) => StoredForm::Listed(values),
            (Sort::Set(elem), VarRepr::BitSet { universe, .. }) => {
                StoredForm::Bits { elem, universe }
            }
            // both Booleans always fit in a word, which no register lists
            (Sort::Set(elem), VarRepr::SparseSet { cap, elem: repr }) if **elem != Sort::Bool => {
                StoredForm::Members {
                    cap: *cap,
                    elem: part(elem, repr)?,
                }
            }
            (
                Sort::Seq(elem),
                VarRepr::Seq {
                    max_len,
                    elem: repr,
                    ..
                },
            ) => StoredForm::Seq {
                max_len: *max_len,
                elem: part(elem, repr)?,
            },
            (Sort::Tuple(sorts), VarRepr::Tuple(reprs)) if sorts.len() == reprs.len() => {
                StoredForm::Tuple(
                    sorts
                        .iter()
                        .zip(reprs)
                        .map(|(sort, repr)| Self::of(sort, repr))
                        .collect::<Result<_, _>>()?,
                )
            }
            (Sort::Record(sorts), VarRepr::Record(reprs))
                if sorts.keys().eq(reprs.iter().map(|(name, _)| name)) =>
            {
                StoredForm::Record(
                    sorts
                        .iter()
                        .zip(reprs)
                        .map(|((name, sort), (_, repr))| Ok((name.as_str(), Self::of(sort, repr)?)))
                        .collect::<Result<_, _>>()?,
                )
            }
            (Sort::Function { dom, range }, VarRepr::Function { keys, range: repr }) => {
                StoredForm::Function {
                    dom,
                    keys,
                    range: part(range, repr)?,
                }
            }
            (
                Sort::Function { dom, range },
                VarRepr::Map {
                    universe: keys,
                    range: repr,
                },
            ) => StoredForm::Function {
                dom,
                keys,
                range: part(range, repr)?,
            },
            (
                Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Model
                | Sort::Symbol
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. }
                | Sort::Dynamic,
                VarRepr::Bool
                | VarRepr::Int { .. }
                | VarRepr::BitSet { .. }
                | VarRepr::SparseSet { .. }
                | VarRepr::Seq { .. }
                | VarRepr::Tuple(_)
                | VarRepr::Record(_)
                | VarRepr::Function { .. }
                | VarRepr::Map { .. },
            ) => {
                return Err(FormMismatch {
                    sort: sort.clone(),
                    repr: repr.clone(),
                });
            }
        };
        Ok(Self { sort, form })
    }

    /// The sort of every value at this place
    pub(crate) fn sort(&self) -> &'l Sort {
        self.sort
    }

    pub(crate) fn form(&self) -> &StoredForm<'l> {
        &self.form
    }

    /// Calls `f` on this part and every part inside it, each before those it holds
    pub(crate) fn each_part(&self, f: &mut impl FnMut(&Stored<'l>)) {
        f(self);
        match &self.form {
            StoredForm::Empty
            | StoredForm::Handle
            | StoredForm::Bool
            | StoredForm::Int { .. }
            | StoredForm::Listed(_)
            | StoredForm::Bits { .. } => {}
            StoredForm::Members { elem: part, .. }
            | StoredForm::Seq { elem: part, .. }
            | StoredForm::Function { range: part, .. } => part.each_part(f),
            StoredForm::Tuple(parts) => parts.iter().for_each(|part| part.each_part(f)),
            StoredForm::Record(fields) => fields.iter().for_each(|(_, part)| part.each_part(f)),
        }
    }

    /// The values this part lists, apart from those inside it, and the sort of their place: an
    /// enumeration's values, a bit set's possible members or a function's keys
    pub(crate) fn listed(&self) -> (&'l Sort, &'l [CanonValue]) {
        match &self.form {
            StoredForm::Listed(values) => (self.sort, values),
            StoredForm::Bits { elem, universe } => (elem, universe),
            StoredForm::Function { dom, keys, .. } => (dom, keys),
            StoredForm::Empty
            | StoredForm::Handle
            | StoredForm::Bool
            | StoredForm::Int { .. }
            | StoredForm::Members { .. }
            | StoredForm::Seq { .. }
            | StoredForm::Tuple(_)
            | StoredForm::Record(_) => (self.sort, &[]),
        }
    }
}

/// How many strings and model values a model names, which decide whether a set of them fits in
/// one word
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AtomCounts {
    pub strs: usize,
    pub models: usize,
}

impl AtomCounts {
    /// Whether one word has a bit for every value of the sort `elem`
    pub(crate) fn fit_word(self, elem: &Sort) -> bool {
        match elem {
            Sort::Bool => true,
            Sort::Str => self.strs <= WORD_MEMBERS,
            Sort::Model => self.models <= WORD_MEMBERS,
            Sort::Int
            | Sort::Symbol
            | Sort::Bottom
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. }
            | Sort::Dynamic => false,
        }
    }
}

/// The form of every set of one member sort outside the state. Sets of one sort share it, since
/// any of them may be loaded from the state, stored in it or compared with one that is
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum SetForm<'l> {
    /// One word with a bit for every value of the sort the model names
    Word,
    /// Bits over at least these members, each list the universe of a set the layout stores as
    /// bits. It stores no set of the sort any other way
    Bits(Vec<&'l [CanonValue]>),
    /// Integers, which the layout stores as bits alone. Arithmetic makes integers no layout
    /// lists, so bits hold the sets only where the run's own integers are all known
    Integers,
    /// The layout stores no set of the sort, so bits hold them where the run's own members are
    /// proven few
    Unstored,
    /// The members, as the layout stores some set of the sort, or as no order of the members is
    /// known before the run
    Members,
}

/// A layout whose every part is stored in a form of its sort
pub(crate) struct StoredLayout<'l> {
    vars: Vec<Stored<'l>>,
    view: Option<Vec<Stored<'l>>>,
}

impl<'l> StoredLayout<'l> {
    /// The parts of the state variables, by `VarId`
    pub(crate) fn vars(&self) -> &[Stored<'l>] {
        &self.vars
    }

    /// The part of the VIEW's value, none without a VIEW
    pub(crate) fn view(&self) -> &[Stored<'l>] {
        self.view.as_deref().unwrap_or_default()
    }

    /// The state variables, then the VIEW's value
    pub(crate) fn slots(&self) -> impl Iterator<Item = &Stored<'l>> {
        self.vars.iter().chain(self.view.iter().flatten())
    }

    /// The form of the sets of `elem` in a model that names `atoms`
    pub(crate) fn set_form(&self, elem: &Sort, atoms: AtomCounts) -> SetForm<'l> {
        if atoms.fit_word(elem) {
            return SetForm::Word;
        }
        if sorts::has_dynamic(elem) {
            return SetForm::Members;
        }
        let mut universes = Vec::new();
        let mut listed = false;
        for slot in self.slots() {
            slot.each_part(&mut |part| match part.form() {
                StoredForm::Bits { elem: e, universe } if *e == elem => universes.push(*universe),
                StoredForm::Members { elem: e, .. } if e.sort() == elem => listed = true,
                StoredForm::Bits { .. }
                | StoredForm::Members { .. }
                | StoredForm::Empty
                | StoredForm::Handle
                | StoredForm::Bool
                | StoredForm::Int { .. }
                | StoredForm::Listed(_)
                | StoredForm::Seq { .. }
                | StoredForm::Tuple(_)
                | StoredForm::Record(_)
                | StoredForm::Function { .. } => {}
            });
        }
        let integers = *elem == Sort::Int;
        // the values of a VIEW are of no bounded range the run's integers are known from
        if listed || (integers && self.view.is_some()) {
            SetForm::Members
        } else if universes.is_empty() {
            SetForm::Unstored
        } else if integers {
            SetForm::Integers
        } else {
            SetForm::Bits(universes)
        }
    }
}

impl LayoutPlan {
    /// The layout with each part's storage checked against its sort
    pub(crate) fn stored(&self) -> Result<StoredLayout<'_>, FormMismatch> {
        fn parts(vars: &[LayoutDecision]) -> Result<Vec<Stored<'_>>, FormMismatch> {
            vars.iter().map(|v| Stored::of(&v.sort, &v.repr)).collect()
        }
        Ok(StoredLayout {
            vars: parts(&self.schema.vars)?,
            view: self.view.as_ref().map(|v| parts(&v.vars)).transpose()?,
        })
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use warpspec_sema::hir::VarId;
    use warpspec_value::canon::{CanonValue, NameTable, Tree};

    use super::{AtomCounts, SetForm, Stored, StoredForm};
    use crate::pipeline::schema::{
        Bounds, LayoutDecision, LayoutPlan, Slots, Sort, StateSchema, VarRepr, Width,
    };

    const FEW: AtomCounts = AtomCounts {
        strs: 3,
        models: 64,
    };
    const MANY: AtomCounts = AtomCounts {
        strs: 65,
        models: 65,
    };

    fn set(elem: Sort) -> Sort {
        Sort::Set(Box::new(elem))
    }

    fn pair() -> Sort {
        Sort::Tuple(vec![Sort::Int, Sort::Int])
    }

    fn int() -> VarRepr {
        VarRepr::Int {
            min: 0,
            max: 3,
            bits: Width::new(2),
        }
    }

    fn bits(universe: Vec<CanonValue>) -> VarRepr {
        let bits = Width::new(u32::try_from(universe.len()).unwrap());
        VarRepr::BitSet { universe, bits }
    }

    fn list(elem: VarRepr) -> VarRepr {
        VarRepr::SparseSet {
            cap: 2,
            elem: Box::new(elem),
        }
    }

    fn schema(vars: Vec<(Sort, VarRepr)>) -> StateSchema {
        let mut start = Width::ZERO;
        let placed = vars.into_iter().enumerate().map(|(i, (sort, repr))| {
            let var = VarId::from_index(i);
            let v = LayoutDecision::placed(var, "v".into(), sort, Bounds::None, repr, start)
                .expect("the variable fits");
            start = v.placement().last();
            v
        });
        StateSchema::of(placed.collect())
    }

    fn plan(vars: Vec<(Sort, VarRepr)>, view: Option<(Sort, VarRepr)>) -> LayoutPlan {
        LayoutPlan {
            schema: schema(vars),
            view: view.map(|v| schema(vec![v])),
            has_symmetry: false,
            has_constraints: false,
            has_action_constraints: false,
            has_pruned_checks: false,
            has_liveness: false,
        }
    }

    #[test]
    fn a_sort_beside_another_sorts_storage_is_no_part_of_a_layout() {
        let record = Sort::Record(BTreeMap::from([("a".to_owned(), Sort::Int)]));
        for (sort, repr) in [
            (Sort::Int, VarRepr::Bool),
            (Sort::Int, list(int())),
            (Sort::Int, bits(Vec::new())),
            (Sort::Bool, int()),
            (set(Sort::Bool), list(VarRepr::Bool)),
            (set(Sort::Int), int()),
            (pair(), VarRepr::Tuple(vec![int()])),
            (
                pair(),
                VarRepr::Function {
                    keys: Vec::new(),
                    range: Slots::alike(int()),
                },
            ),
            (record, VarRepr::Record(vec![("b".into(), int())])),
            // a mismatch inside a part is one of the whole
            (
                set(pair()),
                list(VarRepr::Tuple(vec![int(), VarRepr::Bool])),
            ),
        ] {
            let mismatch = Stored::of(&sort, &repr).expect_err("no value has both forms");
            assert!(
                plan(vec![(sort.clone(), repr.clone())], None)
                    .stored()
                    .is_err(),
                "{mismatch}"
            );
        }
        let (sort, repr) = (set(pair()), list(VarRepr::Tuple(vec![int(), int()])));
        let part = Stored::of(&sort, &repr).expect("a list of pairs holds a set of pairs");
        assert!(matches!(part.form(), StoredForm::Members { cap: 2, .. }));
    }

    #[test]
    fn a_set_has_bits_only_where_the_layout_lists_no_set_of_its_sort() {
        let tree = Tree::new(NameTable::new([]));
        let at = |x: i32, y: i32| tree.seq(vec![tree.int(x), tree.int(y)]).unwrap();
        let (one, two) = (vec![at(1, 1)], vec![at(1, 2), at(2, 2)]);
        let as_bits = |u: &Vec<CanonValue>| (set(pair()), bits(u.clone()));
        let as_list = (set(pair()), list(VarRepr::Tuple(vec![int(), int()])));

        let stored = plan(vec![as_bits(&one), as_bits(&two)], None);
        assert_eq!(
            stored.stored().unwrap().set_form(&pair(), MANY),
            SetForm::Bits(vec![&one, &two])
        );
        let mixed = plan(vec![as_bits(&one), as_list.clone()], None);
        assert_eq!(
            mixed.stored().unwrap().set_form(&pair(), MANY),
            SetForm::Members
        );
        // the list may be inside another part, or in the VIEW
        let nested = (
            Sort::Seq(Box::new(as_list.0.clone())),
            VarRepr::Seq {
                max_len: 1,
                fixed: false,
                elem: Slots::alike(as_list.1.clone()),
                word_bits: Width::new(10),
            },
        );
        let inside = plan(vec![as_bits(&one), nested], None);
        assert_eq!(
            inside.stored().unwrap().set_form(&pair(), MANY),
            SetForm::Members
        );
        let viewed = plan(vec![as_bits(&one)], Some(as_list));
        assert_eq!(
            viewed.stored().unwrap().set_form(&pair(), MANY),
            SetForm::Members
        );
        assert_eq!(
            viewed.stored().unwrap().set_form(&set(pair()), MANY),
            SetForm::Unstored
        );
    }

    #[test]
    fn scalar_sets_take_a_word_where_it_has_a_bit_for_each_atom() {
        let tree = Tree::new(NameTable::new([]));
        let ints = || (set(Sort::Int), bits(vec![tree.int(0), tree.int(1)]));
        let plain = plan(vec![ints()], None);
        let stored = plain.stored().unwrap();
        for elem in [Sort::Bool, Sort::Str, Sort::Model] {
            assert_eq!(stored.set_form(&elem, FEW), SetForm::Word, "{elem:?}");
        }
        assert_eq!(stored.set_form(&Sort::Bool, MANY), SetForm::Word);
        assert_eq!(stored.set_form(&Sort::Str, MANY), SetForm::Unstored);
        assert_eq!(stored.set_form(&Sort::Dynamic, FEW), SetForm::Members);
        assert_eq!(stored.set_form(&Sort::Int, FEW), SetForm::Integers);
        let viewed = plan(vec![ints()], Some((Sort::Int, int())));
        assert_eq!(
            viewed.stored().unwrap().set_form(&Sort::Int, FEW),
            SetForm::Members
        );
    }
}
