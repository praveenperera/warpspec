//! Sorts: what TLC's comparison of two canonical values may depend on, and the one rule for
//! when two values compare whichever is the receiver
//!
//! Every canonical value has a sort, interned in its store's [`Sorts`] as a [`SortId`]. Two
//! values are comparable when their sorts join ([`Sorts::join`]): then TLC's `compareTo` and
//! `equals` give one answer whichever value is the receiver, with no error, and that answer is
//! this crate's order. Where they do not join, [`super::compare`] walks the two values to tell.
//! A sorted collection whose members (or a function's keys) have a joint sort has it as its
//! element sort, so any two of them are comparable, not only neighbours.
//!
//! The rule is conservative, from what TLC's Java classes do with the class each canonical
//! form stands for (`TupleValue`, `RecordValue`, `FcnRcdValue` on a listed domain and a
//! normalized `SetEnumValue`):
//!
//! - Booleans, integers and strings compare only within their kind. A model value typed by a
//!   letter (`a_1`) compares only with model values of its letter or untyped ones; an untyped
//!   model value compares with every value, so its sort is [`Sort::UntypedModel`], which joins
//!   with every sort without erasing its constraint (`{a_1, z, 1}` joins `a`-typed model values
//!   with integers, which fails whatever `z` adds). Joining it with [`Sort::Int`] yields
//!   [`Sort::IntOrModel`], kept distinct from pure [`Sort::Int`]: TLC's `FcnRcdValue` on an
//!   integer interval checks `instanceof IntValue` on every key of a same-sized function with a
//!   listed domain, failing even on an untyped model value, while one canonical form stands for
//!   both interval and listed integer domains. So same-sized [`FcnClass::Funs`] functions with
//!   pure integer keys do not join with functions whose keys are untyped model values or a mix
//!   of integers and untyped model values. [`Sort::Never`] is reserved for empty collections
//!   (no value at all).
//! - Two sets compare by size and then member by member, so their element sorts must join.
//! - Tuples, records and other functions are kept apart: TLC's `RecordValue` converts the other
//!   operand to a record before comparing sizes, failing on a nonempty tuple or a function
//!   with a key that is no string, while the other operand as receiver compares sizes first,
//!   so `[a |-> 1] = <<1, 2>>` fails where `<<1, 2>> = [a |-> 1]` is FALSE. A `TupleValue`
//!   receiver converts a function on keys other than `1..n` into a function on an interval,
//!   which fails on a key that is no integer. `<<>>` joins the sorts of tuples and other
//!   functions, whose receivers compare it by size, which differs. It joins no record's:
//!   `[a |-> 1] = <<>>` is FALSE, but `[a |-> 1] = [i \in 1..0 |-> 0]` fails, as TLC converts
//!   no function on an interval to a record, and one canonical form stands for both.
//! - Within one class, values of different sizes compare by size alone, so tuples are kept
//!   by length, records by their field names and other functions by domain size. Values of
//!   one size compare position by position: each position's sorts must join, and a
//!   function's keys share one sort.

use std::collections::HashMap;
use std::sync::{PoisonError, RwLock};

/// A sort interned in a store's [`Sorts`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SortId(u32);

impl SortId {
    /// No constraint: the members of the empty set, or no value at all
    pub const NEVER: SortId = SortId(0);
    /// `TRUE` and `FALSE`
    pub const BOOL: SortId = SortId(1);
    /// Integers
    pub const INT: SortId = SortId(2);
    /// Strings
    pub const STR: SortId = SortId(3);
    /// `<<>>`, the function on the empty set
    pub const EMPTY_FCN: SortId = SortId(4);
    /// `{}`
    pub const EMPTY_SET: SortId = SortId(5);
    /// Untyped model values
    pub const UNTYPED_MODEL: SortId = SortId(6);
    /// Integers mixed with untyped model values
    pub const INT_OR_MODEL: SortId = SortId(7);
    /// Members or keys that TLC compares with each other though their sorts do not join, such
    /// as `<<1, "a">>` and `<<2, TRUE>>`
    pub const MIXED: SortId = SortId(8 | SortId::UNPROVEN);
    /// Members that no sort of TLC's gets through, such as `1` and `"a"`
    pub const UNSORTED: SortId = SortId(9 | SortId::UNPROVEN | SortId::HOLDS_UNSORTED);
    /// A set of [`SortId::UNSORTED`] members ([`super::Node::Unsorted`])
    pub const UNSORTED_SET: SortId = SortId(10 | SortId::UNPROVEN | SortId::HOLDS_UNSORTED);

    /// The bit of a sort that [`SortId::MIXED`] or [`SortId::UNSORTED`] is part of: two values
    /// of one such sort may still not compare, so it joins with no sort
    const UNPROVEN: u32 = 1 << 31;
    /// The bit of a sort that [`SortId::UNSORTED`] is part of: TLC fails to compare even a
    /// value with itself when it reaches such a set
    const HOLDS_UNSORTED: u32 = 1 << 30;
    /// The bit of a sort that a set of records of several shapes is part of
    const SHAPES: u32 = 1 << 29;
    /// Every bit of a sort that says something of its parts
    const MARKS: u32 = SortId::UNPROVEN | SortId::HOLDS_UNSORTED | SortId::SHAPES;

    fn index(self) -> usize {
        (self.0 & !SortId::MARKS) as usize
    }

    /// Whether two sets of this sort, or two sets in values of it, may hold records with other
    /// fields. Those never fail to compare, but two sets of records TLC has not listed do where
    /// the kinds of a field they share differ
    pub fn mixes_shapes(self) -> bool {
        self.0 & SortId::SHAPES != 0
    }

    /// Whether the value is or holds a set TLC cannot sort
    pub fn holds_unsorted(self) -> bool {
        self.0 & SortId::HOLDS_UNSORTED != 0
    }

    fn unproven(self) -> bool {
        self.0 & SortId::UNPROVEN != 0
    }
}

/// What TLC's comparison of values of this sort may depend on (see the module documentation)
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    /// No value at all (the members of `{}` or an empty accumulator)
    Never,
    /// Untyped model values
    UntypedModel,
    /// Integers mixed with untyped model values
    IntOrModel,
    /// Values of sorts that do not join, which their collection compared pair by pair
    Mixed,
    /// The members of a set TLC cannot sort
    Unsorted,
    Bool,
    Int,
    Str,
    /// A model value typed by this letter
    Model(char),
    /// Sets whose members have this sort
    Set(SortId),
    /// Functions: sequences, records and other functions
    Fcn(FcnSort),
}

impl Sort {
    /// The [`SortId::MARKS`] of the sort's parts
    fn bits(&self) -> u32 {
        let of = |s: &SortId| s.0 & SortId::MARKS;
        let row = |r: &Row| r.head.iter().fold(of(&r.rest), |bits, s| bits | of(s));
        match self {
            Sort::Mixed => of(&SortId::MIXED),
            Sort::Unsorted => of(&SortId::UNSORTED),
            Sort::Never
            | Sort::UntypedModel
            | Sort::IntOrModel
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Model(_) => 0,
            Sort::Set(elem) => of(elem),
            Sort::Fcn(f) => match &f.class {
                FcnClass::Empty => 0,
                FcnClass::Tuples(xs) => xs.iter().fold(0, |bits, (_, r)| bits | row(r)),
                FcnClass::Records(xs) => xs.iter().fold(0, |bits, (_, r)| bits | row(r)),
                FcnClass::Funs(xs) => xs.iter().fold(0, |bits, (_, k, r)| bits | of(k) | row(r)),
            },
        }
    }
}

/// The sort of a collection of functions
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FcnSort {
    /// Whether `<<>>` is among them
    pub empty: bool,
    /// The one class the nonempty ones are of
    pub class: FcnClass,
}

/// The nonempty functions of a [`FcnSort`], of one class, by their size or field names
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FcnClass {
    /// None: only `<<>>`
    Empty,
    /// Tuples by length, with each position's sort
    Tuples(Box<[(u32, Row)]>),
    /// Records by their field names (the store's keys for them, in TLC's order), with each
    /// field's sort
    Records(Box<[(Box<[u32]>, Row)]>),
    /// Other functions by domain size, with their keys' sort and each position's value sort
    Funs(Box<[(u32, SortId, Row)]>),
}

/// The sorts of a row of positions of a known length: `head[i]` at position `i`, and `rest`
/// at every later one, so a long run of one sort takes no room
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Row {
    head: Box<[SortId]>,
    rest: SortId,
}

impl Row {
    /// The row of these positions' sorts
    pub fn of(sorts: &[SortId]) -> Row {
        Row::canonical(sorts.to_vec(), None)
    }

    /// The sort at position `i`
    pub fn at(&self, i: usize) -> SortId {
        self.head.get(i).copied().unwrap_or(self.rest)
    }

    /// The row whose positions are `prefix` followed, when `tail` is given, by one or more
    /// positions of that sort: the shortest head whose remaining positions share `rest`
    fn canonical(mut prefix: Vec<SortId>, tail: Option<SortId>) -> Row {
        let rest = tail
            .or_else(|| prefix.last().copied())
            .unwrap_or(SortId::NEVER);
        while prefix.last() == Some(&rest) {
            prefix.pop();
        }
        Row {
            head: prefix.into(),
            rest,
        }
    }
}

/// A store's sorts, interned so a value keeps only a [`SortId`], with their joins remembered.
/// Shared by every thread that builds values in the store
#[derive(Debug)]
pub struct Sorts {
    table: RwLock<Table>,
}

#[derive(Debug, Default)]
struct Table {
    sorts: Vec<Sort>,
    ids: HashMap<Sort, SortId>,
    /// The join of each pair asked for, the smaller id first
    joins: HashMap<(SortId, SortId), Option<SortId>>,
}

impl Default for Sorts {
    fn default() -> Self {
        Sorts::new()
    }
}

impl Sorts {
    /// A table holding the sorts every store needs, at their fixed ids
    pub fn new() -> Self {
        let mut t = Table::default();
        for (want, s) in [
            (SortId::NEVER, Sort::Never),
            (SortId::BOOL, Sort::Bool),
            (SortId::INT, Sort::Int),
            (SortId::STR, Sort::Str),
            (
                SortId::EMPTY_FCN,
                Sort::Fcn(FcnSort {
                    empty: true,
                    class: FcnClass::Empty,
                }),
            ),
            (SortId::EMPTY_SET, Sort::Set(SortId::NEVER)),
            (SortId::UNTYPED_MODEL, Sort::UntypedModel),
            (SortId::INT_OR_MODEL, Sort::IntOrModel),
            (SortId::MIXED, Sort::Mixed),
            (SortId::UNSORTED, Sort::Unsorted),
            (SortId::UNSORTED_SET, Sort::Set(SortId::UNSORTED)),
        ] {
            assert_eq!(t.intern(s), want, "the fixed sorts take their ids in order");
        }
        Sorts {
            table: RwLock::new(t),
        }
    }

    fn read(&self) -> std::sync::RwLockReadGuard<'_, Table> {
        self.table.read().unwrap_or_else(PoisonError::into_inner)
    }

    fn write(&self) -> std::sync::RwLockWriteGuard<'_, Table> {
        self.table.write().unwrap_or_else(PoisonError::into_inner)
    }

    /// The sort an id names
    ///
    /// # Panics
    ///
    /// When the id is not one of this table's
    pub fn get(&self, id: SortId) -> Sort {
        self.read().sorts[id.index()].clone()
    }

    /// How many sorts the table holds
    pub fn len(&self) -> usize {
        self.read().sorts.len()
    }

    /// Whether the table holds no sorts; never, as it starts with the fixed ones
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The id of `sort`, interning it
    pub fn intern(&self, sort: Sort) -> SortId {
        if let Some(&id) = self.read().ids.get(&sort) {
            return id;
        }
        self.write().intern(sort)
    }

    /// The sort of a model value: typed by its letter, or [`SortId::UNTYPED_MODEL`] when untyped
    pub fn model(&self, typed: Option<char>) -> SortId {
        match typed {
            Some(c) => self.intern(Sort::Model(c)),
            None => SortId::UNTYPED_MODEL,
        }
    }

    /// The sort of a set whose members join to `elem`
    pub fn set(&self, elem: SortId) -> SortId {
        match elem {
            SortId::NEVER => SortId::EMPTY_SET,
            _ => self.intern(Sort::Set(elem)),
        }
    }

    /// The sort of a tuple whose elements have these sorts
    pub fn tuple(&self, elems: &[SortId]) -> SortId {
        if elems.is_empty() {
            return SortId::EMPTY_FCN;
        }
        self.intern(Sort::Fcn(FcnSort {
            empty: false,
            class: FcnClass::Tuples(Box::new([(len(elems.len()), Row::of(elems))])),
        }))
    }

    /// The sort of a record whose fields, keyed by the store's keys for their names in TLC's
    /// order, have these sorts
    pub fn record(&self, names: &[u32], vals: &[SortId]) -> SortId {
        if names.is_empty() {
            return SortId::EMPTY_FCN;
        }
        self.intern(Sort::Fcn(FcnSort {
            empty: false,
            class: FcnClass::Records(Box::new([(names.into(), Row::of(vals))])),
        }))
    }

    /// The sort of a function, neither a tuple nor a record, whose keys join to `key` and whose
    /// values have these sorts in key order
    pub fn fun(&self, key: SortId, vals: &[SortId]) -> SortId {
        if vals.is_empty() {
            return SortId::EMPTY_FCN;
        }
        self.intern(Sort::Fcn(FcnSort {
            empty: false,
            class: FcnClass::Funs(Box::new([(len(vals.len()), key, Row::of(vals))])),
        }))
    }

    /// The sort of the members of a set of sort `set`, or `None` when it is no set's sort
    pub fn elem(&self, set: SortId) -> Option<SortId> {
        match set {
            SortId::EMPTY_SET => Some(SortId::NEVER),
            _ => match &self.read().sorts[set.index()] {
                Sort::Set(e) => Some(*e),
                _ => None,
            },
        }
    }

    /// The sort of the keys of one function of sort `fun` other than a tuple or record, or
    /// `None` when it is no such sort
    pub fn fun_key(&self, fun: SortId) -> Option<SortId> {
        match &self.read().sorts[fun.index()] {
            Sort::Fcn(FcnSort {
                class: FcnClass::Funs(by_size),
                ..
            }) if by_size.len() == 1 => Some(by_size[0].1),
            _ => None,
        }
    }

    /// The sort of every value of sort `a` or `b`, or `None` when TLC's comparison of one
    /// value of each is not proven to agree in both directions without error
    pub fn join(&self, a: SortId, b: SortId) -> Option<SortId> {
        if let Some(j) = fast_join(a, b) {
            return Some(j);
        }
        if a.unproven() || b.unproven() {
            return None;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&j) = self.read().joins.get(&key) {
            return j;
        }
        self.write().join(a, b)
    }

    /// Whether values of sorts `a` and `b` are comparable
    pub fn compatible(&self, a: SortId, b: SortId) -> bool {
        self.join(a, b).is_some()
    }

    /// The join of every sort in `sorts`, or `None` when two of them do not join
    pub fn join_all(&self, sorts: impl IntoIterator<Item = SortId>) -> Option<SortId> {
        let mut acc = SortId::NEVER;
        for s in sorts {
            acc = self.join(acc, s)?;
        }
        Some(acc)
    }
}

/// Joins that depend only on fixed sort ids and need no table lookup
fn fast_join(a: SortId, b: SortId) -> Option<SortId> {
    if b == SortId::NEVER {
        return Some(a);
    }
    if a == SortId::NEVER {
        return Some(b);
    }
    if a == b {
        return (!a.unproven()).then_some(a);
    }
    match (a, b) {
        _ if a.unproven() || b.unproven() => None,
        (SortId::INT, SortId::UNTYPED_MODEL | SortId::INT_OR_MODEL)
        | (SortId::UNTYPED_MODEL | SortId::INT_OR_MODEL, SortId::INT)
        | (SortId::UNTYPED_MODEL, SortId::INT_OR_MODEL)
        | (SortId::INT_OR_MODEL, SortId::UNTYPED_MODEL) => Some(SortId::INT_OR_MODEL),
        (SortId::UNTYPED_MODEL, other) | (other, SortId::UNTYPED_MODEL) => Some(other),
        _ => None,
    }
}

/// A size as a sort key, saturating: no collection a store holds reaches `u32::MAX`
fn len(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

impl Table {
    fn intern(&mut self, sort: Sort) -> SortId {
        if let Some(&id) = self.ids.get(&sort) {
            return id;
        }
        let index = u32::try_from(self.sorts.len())
            .ok()
            .filter(|i| i & SortId::MARKS == 0)
            .expect("fewer than 2^29 sorts");
        let id = SortId(index | sort.bits() | self.shapes(&sort));
        self.sorts.push(sort.clone());
        self.ids.insert(sort, id);
        id
    }

    /// [`SortId::SHAPES`] where `sort` is that of a set of records of several shapes
    fn shapes(&self, sort: &Sort) -> u32 {
        let Sort::Set(elem) = sort else { return 0 };
        match &self.sorts[elem.index()] {
            Sort::Fcn(FcnSort {
                class: FcnClass::Records(rows),
                ..
            }) if rows.len() > 1 => SortId::SHAPES,
            _ => 0,
        }
    }

    fn join(&mut self, a: SortId, b: SortId) -> Option<SortId> {
        if let Some(j) = fast_join(a, b) {
            return Some(j);
        }
        if a.unproven() || b.unproven() {
            return None;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&j) = self.joins.get(&key) {
            return j;
        }
        let (x, y) = (self.sorts[a.index()].clone(), self.sorts[b.index()].clone());
        let joined = match (x, y) {
            (Sort::Set(p), Sort::Set(q)) => self.join(p, q).map(|e| self.intern(Sort::Set(e))),
            (Sort::Fcn(f), Sort::Fcn(g)) => self.join_fcn(f, g).map(|s| self.intern(Sort::Fcn(s))),
            // equal scalar sorts have one id, so these differ
            _ => None,
        };
        self.joins.insert(key, joined);
        joined
    }

    fn join_fcn(&mut self, f: FcnSort, g: FcnSort) -> Option<FcnSort> {
        let class = match (f.class, g.class) {
            // TLC's record fails on an empty function over an interval but is unequal to
            // `<<>>`, and the canonical form stands for both
            (FcnClass::Empty, FcnClass::Records(_)) | (FcnClass::Records(_), FcnClass::Empty) => {
                return None;
            }
            (FcnClass::Empty, c) | (c, FcnClass::Empty) => c,
            (FcnClass::Tuples(x), FcnClass::Tuples(y)) => FcnClass::Tuples(self.merge(
                &x,
                &y,
                |(n, _)| *n,
                |t, (n, r), (_, q)| Some((*n, t.join_row(r, q, *n)?)),
            )?),
            (FcnClass::Records(x), FcnClass::Records(y)) => FcnClass::Records(self.merge(
                &x,
                &y,
                |(names, _)| names.clone(),
                |t, (names, r), (_, q)| Some((names.clone(), t.join_row(r, q, len(names.len()))?)),
            )?),
            (FcnClass::Funs(x), FcnClass::Funs(y)) => FcnClass::Funs(self.merge(
                &x,
                &y,
                |(n, _, _)| *n,
                |t, (n, k, r), (_, l, q)| {
                    // TLC's interval-backed FcnRcdValue checks `instanceof IntValue` on every
                    // key of a same-sized listed-domain function, failing even on an untyped
                    // model value, and one canonical form stands for both integer domains
                    if matches!(
                        (*k, *l),
                        (SortId::INT, SortId::UNTYPED_MODEL | SortId::INT_OR_MODEL)
                            | (SortId::UNTYPED_MODEL | SortId::INT_OR_MODEL, SortId::INT)
                    ) {
                        return None;
                    }
                    Some((*n, t.join(*k, *l)?, t.join_row(r, q, *n)?))
                },
            )?),
            _ => return None,
        };
        Some(FcnSort {
            empty: f.empty || g.empty,
            class,
        })
    }

    /// The entries of two key-sorted lists, those under one key joined by `both`
    fn merge<E: Clone, K: Ord>(
        &mut self,
        x: &[E],
        y: &[E],
        key: impl Fn(&E) -> K,
        both: impl Fn(&mut Self, &E, &E) -> Option<E>,
    ) -> Option<Box<[E]>> {
        let mut out = Vec::with_capacity(x.len() + y.len());
        let (mut i, mut j) = (0, 0);
        while i < x.len() && j < y.len() {
            match key(&x[i]).cmp(&key(&y[j])) {
                std::cmp::Ordering::Less => {
                    out.push(x[i].clone());
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    out.push(y[j].clone());
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    out.push(both(self, &x[i], &y[j])?);
                    i += 1;
                    j += 1;
                }
            }
        }
        out.extend_from_slice(&x[i..]);
        out.extend_from_slice(&y[j..]);
        Some(out.into())
    }

    /// Two rows of length `n` joined position by position
    fn join_row(&mut self, r: &Row, q: &Row, n: u32) -> Option<Row> {
        let m = r.head.len().max(q.head.len());
        let mut prefix = Vec::with_capacity(m);
        for i in 0..m {
            prefix.push(self.join(r.at(i), q.at(i))?);
        }
        // positions past both heads, when the row reaches them
        let tail = match (m as u64) < u64::from(n) {
            true => Some(self.join(r.rest, q.rest)?),
            false => None,
        };
        Some(Row::canonical(prefix, tail))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn untyped_model_values_never_erase_a_constraint() {
        let s = Sorts::new();
        let a = s.model(Some('a'));
        let z = s.model(None);
        // {a_1, z} joins, {a_1, z, 1} does not, in any order
        assert_eq!(s.join(a, z), Some(a));
        assert_eq!(s.join_all([z, a, SortId::INT]), None);
        assert_eq!(s.join_all([SortId::INT, z, a]), None);
        assert_eq!(s.join_all([z, z, SortId::INT]), Some(SortId::INT_OR_MODEL));
        assert_eq!(s.join(SortId::INT_OR_MODEL, a), None);
        assert_eq!(s.join(SortId::INT_OR_MODEL, SortId::BOOL), None);
    }

    #[test]
    fn interval_keyed_funs_stay_apart_from_untyped_model_keys() {
        let s = Sorts::new();
        let z = s.model(None);
        let mixed = s.join(SortId::INT, z).unwrap();
        assert_eq!(mixed, SortId::INT_OR_MODEL);

        let f_int_1 = s.fun(SortId::INT, &[SortId::INT]);
        let f_model_1 = s.fun(z, &[SortId::INT]);
        let f_int_2 = s.fun(SortId::INT, &[SortId::INT, SortId::INT]);
        let f_mixed_2 = s.fun(mixed, &[SortId::INT, SortId::INT]);
        let f_model_2 = s.fun(z, &[SortId::INT, SortId::INT]);

        // same-sized integer-keyed funs do not join with untyped-model or mixed int/model keys
        assert_eq!(s.join(f_int_1, f_model_1), None);
        assert_eq!(s.join(f_model_1, f_int_1), None);
        assert_eq!(s.join(f_int_2, f_mixed_2), None);
        assert_eq!(s.join(f_mixed_2, f_int_2), None);

        // different sizes compare by size alone
        assert!(s.compatible(f_int_1, f_model_2));
        assert!(s.compatible(f_int_1, f_mixed_2));

        // mixed/model-keyed funs cannot be interval-backed, so they join with each other
        assert!(s.compatible(f_mixed_2, f_mixed_2));
        assert!(s.compatible(f_mixed_2, f_model_2));
        assert!(s.compatible(f_model_1, f_model_1));

        // set keys ({}, {m}, {2}) are not confused with scalar integer or model keys
        let f_empty_set_key = s.fun(SortId::EMPTY_SET, &[SortId::INT]);
        let f_model_set_key = s.fun(s.set(z), &[SortId::INT]);
        let f_int_set_key = s.fun(s.set(SortId::INT), &[SortId::INT]);
        assert_eq!(s.join(f_int_1, f_empty_set_key), None);
        assert_eq!(s.join(f_int_1, f_model_set_key), None);
        assert!(s.compatible(f_empty_set_key, f_int_set_key));
        assert!(s.compatible(f_empty_set_key, f_model_set_key));
        assert!(s.compatible(f_model_set_key, f_int_set_key));
    }

    #[test]
    fn function_classes_stay_apart_and_only_records_from_the_empty_function() {
        let s = Sorts::new();
        let tup = s.tuple(&[SortId::INT, SortId::INT]);
        let rec = s.record(&[7], &[SortId::INT]);
        let fun = s.fun(SortId::INT, &[SortId::INT, SortId::INT]);
        for (x, y) in [(tup, rec), (rec, fun), (tup, fun)] {
            assert_eq!(s.join(x, y), None);
            assert_eq!(s.join(y, x), None);
        }
        for x in [tup, fun] {
            assert!(s.compatible(SortId::EMPTY_FCN, x));
        }
        assert_eq!(s.join(SortId::EMPTY_FCN, rec), None);
        assert_eq!(s.join(rec, SortId::EMPTY_FCN), None);
        // tuples of different lengths compare by length alone
        let other = s.tuple(&[SortId::STR]);
        assert!(s.compatible(tup, other));
        // of one length, position by position
        let mixed = s.tuple(&[SortId::INT, SortId::STR]);
        assert_eq!(s.join(tup, mixed), None);
    }

    #[test]
    fn long_rows_of_one_sort_stay_small() {
        let s = Sorts::new();
        let ints = vec![SortId::INT; 1000];
        let Sort::Fcn(FcnSort {
            class: FcnClass::Tuples(by_len),
            ..
        }) = s.get(s.tuple(&ints))
        else {
            panic!("a tuple's sort");
        };
        assert!(by_len[0].1.head.is_empty());
        let mut lead = ints.clone();
        lead[0] = SortId::STR;
        let t = s.tuple(&lead);
        assert!(s.compatible(t, t));
        assert_eq!(s.join(t, s.tuple(&ints)), None);
    }
}
