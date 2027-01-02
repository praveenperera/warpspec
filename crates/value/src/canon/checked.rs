//! Checked collections: the only inputs a store builds a compound value from
//!
//! Each holds the parts of one value of one store, checked against that store: every part is
//! the store's, a set's members and a function's keys are strictly in TLC's order with no
//! repeat and join to one sort across the whole collection, and a function is in its one
//! canonical form (a sequence on `1..n`, a record on a nonempty set of strings, a graph
//! otherwise). Each also carries the exact sort of the value it builds, computed from the
//! parts alone, so equal values get one sort whatever built them. `build` stores the value
//! in the store the collection was checked against, through the store's sealed constructors

use std::cmp::Ordering;
use std::fmt;

use super::order::{Sorting, cmp_proven, every_two, listed, sort};
use super::{Build, Decline, Node, OpFault, Read, ResourceStop, SortId, Store, to_tlc_string};

/// The token a store's `store_*` constructors take, which only this module makes, so a
/// compound value reaches a store only through a checked collection
#[derive(Debug)]
pub struct Sealed(());

/// Declines a part that is not `s`'s
fn owned<'s, S: Store + ?Sized>(s: &'s S, v: S::Ref<'s>) -> Result<(), Decline> {
    match s.owns(v) {
        true => Ok(()),
        false => Err(Decline::Layout("a part of another store".into())),
    }
}

/// The one sort the values of `xs` have, or none where they have no such sort and TLC's
/// comparison of every two of them has to be looked at
fn one_sort<'s, S: Store + ?Sized>(
    s: &'s S,
    xs: impl Iterator<Item = S::Ref<'s>>,
) -> Result<Option<SortId>, Decline> {
    let mut acc = Some(SortId::NEVER);
    for x in xs {
        owned(s, x)?;
        acc = acc.and_then(|acc| s.sorts().join(acc, s.sort(x)));
    }
    Ok(acc)
}

fn mixed<S: Store + ?Sized>(s: &S, xs: &[S::Child], what: &'static str) -> Decline {
    let parts: Vec<String> = xs.iter().map(|x| to_tlc_string(s, s.child(x))).collect();
    Decline::Mixed {
        what,
        value: format!("{{{}}}", parts.join(", ")),
    }
}

/// Declines `xs` unless each is strictly before the next in TLC's order, which, with every
/// pair comparable, puts the whole collection strictly in order
fn strictly_ordered<'s, S: Store + ?Sized>(
    s: &'s S,
    xs: impl Iterator<Item = S::Ref<'s>> + Clone,
    what: &'static str,
) -> Result<(), Decline> {
    let mut next = xs.clone();
    next.next();
    for (x, y) in xs.zip(next) {
        if cmp_proven(s, x, y) != Ordering::Less {
            return Err(Decline::Layout(format!(
                "{what} {} is not before {}",
                to_tlc_string(s, x),
                to_tlc_string(s, y)
            )));
        }
    }
    Ok(())
}

/// The members of a set: unique and strictly in TLC's order, or as written where TLC fails to
/// sort them
pub struct CheckedSet<'s, S: Store + ?Sized> {
    store: &'s S,
    members: Vec<S::Child>,
    sort: SortId,
}

impl<'s, S: Store + ?Sized> CheckedSet<'s, S> {
    /// The set of `members`, in the order TLC lists them and with any repeats. TLC may never
    /// sort it, so one it fails to sort is a value too ([`Node::Unsorted`])
    pub fn new(store: &'s S, members: Vec<S::Child>) -> Result<Self, Decline> {
        Self::made(store, members, sort)
    }

    /// The set of `members` TLC lists in an order that is not known: declined where TLC's sort
    /// of them depends on it
    pub(crate) fn in_any_order(store: &'s S, members: Vec<S::Child>) -> Result<Self, Decline> {
        let set = Self::made(store, members, every_two)?;
        match set.is_sorted() {
            true => Ok(set),
            false => Err(mixed(store, &set.members, "the set")),
        }
    }

    fn made(
        store: &'s S,
        members: Vec<S::Child>,
        sort: impl FnOnce(&S, &[S::Child]) -> Sorting<S::Child>,
    ) -> Result<Self, Decline> {
        if let Some(elem) = one_sort(store, members.iter().map(|x| store.child(x)))? {
            return Ok(Self::with_elem(store, listed(store, &members), elem));
        }
        match sort(store, &members) {
            Sorting::Sorted(members) => Ok(Self::with_elem(store, members, SortId::MIXED)),
            Sorting::Fails => Ok(CheckedSet {
                store,
                members,
                sort: SortId::UNSORTED_SET,
            }),
            Sorting::Unfixed => Err(mixed(store, &members, "the set")),
        }
    }

    /// The set of `members` as a store lists them, which must be strictly in TLC's order:
    /// declined otherwise, as when a snapshot is restored
    pub fn sorted(store: &'s S, members: Vec<S::Child>) -> Result<Self, Decline> {
        for x in &members {
            owned(store, store.child(x))?;
        }
        strictly_ordered(store, members.iter().map(|x| store.child(x)), "member")?;
        Self::part(store, members)
    }

    /// The set of `members` as a store holds one TLC fails to sort: declined where TLC sorts them
    /// in any order, as when a snapshot is restored. The store held it knowing which classes its
    /// program builds ([`super::Held`]) and the order the members were written in, which a
    /// restored value does not tell, so a sort that depends on those may have failed
    pub fn unsorted(store: &'s S, members: Vec<S::Child>) -> Result<Self, Decline> {
        if let [part] = members.as_slice() {
            return Self::unlisted(store, part.clone());
        }
        let sorts = one_sort(store, members.iter().map(|x| store.child(x)))?.is_some()
            || matches!(every_two(store, &members), Sorting::Sorted(_));
        match sorts {
            true => Err(Decline::Layout("a set TLC sorts is held unsorted".into())),
            false => Ok(CheckedSet {
                store,
                members,
                sort: SortId::UNSORTED_SET,
            }),
        }
    }

    /// A set of functions, records, tuples or subsets that TLC holds as written and that is made
    /// of `part`, a set it fails to sort or another such set ([`Node::Unlisted`])
    pub fn unlisted(store: &'s S, part: S::Child) -> Result<Self, Decline> {
        owned(store, store.child(&part))?;
        match store.node(store.child(&part)) {
            Node::Unsorted(_) | Node::Unlisted(_) => Ok(CheckedSet {
                store,
                members: vec![part],
                sort: SortId::UNSORTED_SET,
            }),
            _ => Err(Decline::Layout(
                "a set that TLC lists is held as one it cannot list".into(),
            )),
        }
    }

    /// Members of sets that TLC sorted, distinct and in TLC's order
    pub(crate) fn part(store: &'s S, members: Vec<S::Child>) -> Result<Self, Decline> {
        let elem = one_sort(store, members.iter().map(|x| store.child(x)))?;
        Ok(Self::with_elem(
            store,
            members,
            elem.unwrap_or(SortId::MIXED),
        ))
    }

    fn with_elem(store: &'s S, members: Vec<S::Child>, elem: SortId) -> Self {
        debug_assert!(
            strictly_ordered(store, members.iter().map(|x| store.child(x)), "member").is_ok()
        );
        CheckedSet {
            store,
            members,
            sort: store.sorts().set(elem),
        }
    }

    /// Whether TLC sorts the set
    pub fn is_sorted(&self) -> bool {
        self.sort != SortId::UNSORTED_SET
    }

    /// The members, in TLC's order where TLC sorts them
    pub fn members(&self) -> &[S::Child] {
        &self.members
    }

    /// The sort of the set
    pub fn sort(&self) -> SortId {
        self.sort
    }
}

impl<S: Build + ?Sized> CheckedSet<'_, S> {
    /// The set, stored in the store it was checked against
    pub fn build(self) -> Result<S::Child, ResourceStop> {
        match self.is_sorted() {
            true => self.store.store_set(&self.members, self.sort, Sealed(())),
            false => self.store.store_unsorted(&self.members, Sealed(())),
        }
    }
}

/// The elements of a sequence, of any sorts
pub struct CheckedSeq<'s, S: Store + ?Sized> {
    store: &'s S,
    elems: Vec<S::Child>,
    sort: SortId,
}

impl<'s, S: Store + ?Sized> CheckedSeq<'s, S> {
    /// The sequence `<<elems[0], elems[1], ...>>`
    pub fn new(store: &'s S, elems: Vec<S::Child>) -> Result<Self, Decline> {
        let mut sorts = Vec::with_capacity(elems.len());
        for x in &elems {
            let x = store.child(x);
            owned(store, x)?;
            sorts.push(store.sort(x));
        }
        Ok(CheckedSeq {
            store,
            sort: store.sorts().tuple(&sorts),
            elems,
        })
    }

    /// The elements, head first
    pub fn elems(&self) -> &[S::Child] {
        &self.elems
    }

    /// The sort of the sequence
    pub fn sort(&self) -> SortId {
        self.sort
    }
}

impl<S: Build + ?Sized> CheckedSeq<'_, S> {
    /// The sequence, stored in the store it was checked against
    pub fn build(self) -> Result<S::Child, ResourceStop> {
        self.store.store_seq(&self.elems, self.sort, Sealed(()))
    }
}

/// The fields of a record: nonempty, strictly by name in TLC's order
pub struct CheckedFields<'s, S: Store + ?Sized> {
    store: &'s S,
    fields: Vec<(S::Str, S::Child)>,
    sort: SortId,
}

/// Why parts make no record or function, or two values no comparison: an error TLC raises
/// too, such as a field name given twice or a comparison of kinds TLC never compares, or
/// parts this core declines
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckError {
    Tlc(OpFault),
    Decline(Decline),
}

impl From<OpFault> for CheckError {
    fn from(f: OpFault) -> Self {
        CheckError::Tlc(f)
    }
}

impl From<Decline> for CheckError {
    fn from(d: Decline) -> Self {
        CheckError::Decline(d)
    }
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            CheckError::Tlc(e) => e.fmt(f),
            CheckError::Decline(d) => d.fmt(f),
        }
    }
}

impl std::error::Error for CheckError {}

/// Declines fields named by another store's strings, which this store cannot rank
fn foreign_name<S: Store + ?Sized>(
    store: &S,
    fields: &[(S::Str, S::Child)],
) -> Result<(), Decline> {
    match fields.iter().all(|(n, _)| store.owns_str(n)) {
        true => Ok(()),
        false => Err(Decline::Layout("a field name of another store".into())),
    }
}

impl<'s, S: Store + ?Sized> CheckedFields<'s, S> {
    /// The record of `fields`, in any order, sorted by name; a name given twice is TLC's
    /// error. No fields make no record: the function on `{}` is `<<>>`
    pub fn new(store: &'s S, mut fields: Vec<(S::Str, S::Child)>) -> Result<Self, CheckError> {
        foreign_name(store, &fields)?;
        fields.sort_by(|a, b| store.str_cmp(&a.0, &b.0));
        if let Some(w) = fields.windows(2).find(|w| w[0].0 == w[1].0) {
            return Err(CheckError::Tlc(OpFault::DuplicateKey {
                key: format!("field {}", store.str_text(&w[0].0)),
            }));
        }
        CheckedFields::ordered(store, fields).map_err(CheckError::Decline)
    }

    /// The record of `fields` as a store lists them, strictly by name in TLC's order:
    /// declined otherwise
    pub fn sorted(store: &'s S, fields: Vec<(S::Str, S::Child)>) -> Result<Self, Decline> {
        foreign_name(store, &fields)?;
        if let Some(w) = fields
            .windows(2)
            .find(|w| store.str_cmp(&w[0].0, &w[1].0) != Ordering::Less)
        {
            return Err(Decline::Layout(format!(
                "field {} is not before {}",
                store.str_text(&w[0].0),
                store.str_text(&w[1].0)
            )));
        }
        CheckedFields::ordered(store, fields)
    }

    pub(crate) fn ordered(store: &'s S, fields: Vec<(S::Str, S::Child)>) -> Result<Self, Decline> {
        if fields.is_empty() {
            return Err(Decline::Layout(
                "a record with no fields, which is the sequence <<>>".into(),
            ));
        }
        let mut names = Vec::with_capacity(fields.len());
        let mut sorts = Vec::with_capacity(fields.len());
        for (n, x) in &fields {
            let x = store.child(x);
            owned(store, x)?;
            names.push(store.str_rank(n));
            sorts.push(store.sort(x));
        }
        Ok(CheckedFields {
            store,
            sort: store.sorts().record(&names, &sorts),
            fields,
        })
    }

    /// The fields, by name in TLC's order
    pub fn fields(&self) -> &[(S::Str, S::Child)] {
        &self.fields
    }

    /// The sort of the record
    pub fn sort(&self) -> SortId {
        self.sort
    }
}

impl<S: Build + ?Sized> CheckedFields<'_, S> {
    /// The record, stored in the store it was checked against
    pub fn build(self) -> Result<S::Child, ResourceStop> {
        self.store.store_rec(&self.fields, self.sort, Sealed(()))
    }
}

/// The graph of a function that is neither a sequence nor a record: nonempty, keys strictly in
/// TLC's order and of one sort
pub struct CheckedGraph<'s, S: Store + ?Sized> {
    store: &'s S,
    graph: Vec<(S::Child, S::Child)>,
    sort: SortId,
}

impl<'s, S: Store + ?Sized> CheckedGraph<'s, S> {
    /// The function of `graph` as a store lists it, keys strictly in TLC's order: declined
    /// otherwise, or when it is a sequence or record in the form of a graph. The store held it
    /// knowing which classes its program builds ([`super::Held`]), so it may have sorted keys
    /// that not every order sorts
    pub fn sorted(store: &'s S, graph: Vec<(S::Child, S::Child)>) -> Result<Self, Decline> {
        for (k, _) in &graph {
            owned(store, store.child(k))?;
        }
        strictly_ordered(store, graph.iter().map(|(k, _)| store.child(k)), "key")?;
        let key = match one_sort(store, graph.iter().map(|(k, _)| store.child(k)))? {
            Some(sort) => sort,
            None => {
                let keys: Vec<_> = graph.iter().map(|(k, _)| k.clone()).collect();
                if matches!(every_two(store, &keys), Sorting::Fails) {
                    return Err(mixed(store, &keys, "the domain"));
                }
                SortId::MIXED
            }
        };
        match Shape::of(store, &graph) {
            Shape::Fun => CheckedGraph::with_key(store, graph, key),
            Shape::Seq | Shape::Rec => Err(Decline::Layout(
                "a function on 1..n or on strings held as a graph".into(),
            )),
        }
    }

    fn with_key(
        store: &'s S,
        graph: Vec<(S::Child, S::Child)>,
        key: SortId,
    ) -> Result<Self, Decline> {
        let mut vals = Vec::with_capacity(graph.len());
        for (_, x) in &graph {
            let x = store.child(x);
            owned(store, x)?;
            vals.push(store.sort(x));
        }
        Ok(CheckedGraph {
            store,
            sort: store.sorts().fun(key, &vals),
            graph,
        })
    }

    /// The graph, by key in TLC's order
    pub fn graph(&self) -> &[(S::Child, S::Child)] {
        &self.graph
    }

    /// The sort of the function
    pub fn sort(&self) -> SortId {
        self.sort
    }
}

impl<S: Build + ?Sized> CheckedGraph<'_, S> {
    /// The function, stored in the store it was checked against
    pub fn build(self) -> Result<S::Child, ResourceStop> {
        self.store.store_fun(&self.graph, self.sort, Sealed(()))
    }
}

/// Which canonical form a graph sorted by key takes
enum Shape {
    /// On `1..n`, the empty domain included
    Seq,
    /// On a nonempty set of strings
    Rec,
    Fun,
}

impl Shape {
    fn of<S: Read + ?Sized, V>(s: &S, graph: &[(S::Child, V)]) -> Shape {
        let on_1_to_n = graph.iter().enumerate().all(|(i, (k, _))| {
            matches!(s.node(s.child(k)), Node::Int(n) if i32::try_from(i + 1) == Ok(n))
        });
        if on_1_to_n {
            return Shape::Seq;
        }
        match graph
            .iter()
            .all(|(k, _)| matches!(s.node(s.child(k)), Node::Str(_)))
        {
            true => Shape::Rec,
            false => Shape::Fun,
        }
    }
}

/// Puts payloads in the order of their keys
fn sort_keys<S: Store + ?Sized, V>(store: &S, graph: &mut [(S::Child, V)]) -> Result<(), Decline> {
    for (k, _) in graph.iter() {
        owned(store, store.child(k))?;
    }
    graph.sort_by(|a, b| cmp_proven(store, store.child(&a.0), store.child(&b.0)));
    Ok(())
}

/// The sort the distinct keys of `graph` have together. Declined when TLC may fail to sort
/// them: it holds such a function as built, and may look a key up in it unsorted
fn key_sort<S: Store + ?Sized, V>(store: &S, graph: &[(S::Child, V)]) -> Result<SortId, Decline> {
    if let Some(sort) = one_sort(store, graph.iter().map(|(k, _)| store.child(k)))? {
        return Ok(sort);
    }
    let keys: Vec<_> = graph.iter().map(|(k, _)| k.clone()).collect();
    match every_two(store, &keys) {
        Sorting::Sorted(_) => Ok(SortId::MIXED),
        Sorting::Fails | Sorting::Unfixed => Err(mixed(store, &keys, "the domain")),
    }
}

/// A function with known keys whose results need not be canonical values yet
#[derive(Debug, PartialEq, Eq)]
pub enum FunctionParts<K, N, V> {
    /// Values at consecutive indices starting at one
    Sequence(Vec<V>),
    /// Fields in TLC name order
    Record(Vec<(N, V)>),
    /// Other entries in TLC key order
    Graph(Vec<(K, V)>),
}

impl<K, N: Clone, V> FunctionParts<K, N, V> {
    /// Classifies distinct keys without inspecting their payloads
    ///
    /// A repeated key needs a comparison of results, so this path must decline it
    pub fn new<S: Store<Child = K, Str = N> + ?Sized>(
        store: &S,
        mut graph: Vec<(K, V)>,
    ) -> Result<Self, Decline> {
        sort_keys(store, &mut graph)?;
        strictly_ordered(store, graph.iter().map(|(k, _)| store.child(k)), "key")?;
        key_sort(store, &graph)?;
        Ok(Self::ordered(store, graph))
    }

    fn ordered<S: Read<Child = K, Str = N> + ?Sized>(store: &S, graph: Vec<(K, V)>) -> Self {
        match Shape::of(store, &graph) {
            Shape::Seq => Self::Sequence(graph.into_iter().map(|(_, v)| v).collect()),
            Shape::Rec => Self::Record(
                graph
                    .into_iter()
                    .map(|(k, v)| match store.node(store.child(&k)) {
                        Node::Str(n) => (n.clone(), v),
                        _ => unreachable!("every key is a string"),
                    })
                    .collect(),
            ),
            Shape::Fun => Self::Graph(graph),
        }
    }
}

/// A function in its canonical form, checked, from a graph in any order
pub enum Function<'s, S: Store + ?Sized> {
    Seq(CheckedSeq<'s, S>),
    Rec(CheckedFields<'s, S>),
    Fun(CheckedGraph<'s, S>),
}

impl<'s, S: Store + ?Sized> Function<'s, S> {
    /// The function with this graph, in any order: on `1..n` or the empty set a sequence, on a
    /// nonempty set of strings a record, otherwise a graph sorted by key in TLC's order. A key
    /// given twice with one value counts once; with two it is TLC's error. Declined when two
    /// keys are not comparable
    pub fn new(store: &'s S, mut graph: Vec<(S::Child, S::Child)>) -> Result<Self, CheckError> {
        sort_keys(store, &mut graph)?;
        let mut out: Vec<(S::Child, S::Child)> = Vec::with_capacity(graph.len());
        for (k, v) in graph {
            match out.last() {
                Some((pk, pv)) if store.identical(store.child(pk), store.child(&k)) => {
                    if !store.identical(store.child(pv), store.child(&v)) {
                        return Err(CheckError::Tlc(OpFault::DuplicateKey {
                            key: format!("function key {}", to_tlc_string(store, store.child(&k))),
                        }));
                    }
                }
                _ => out.push((k, v)),
            }
        }
        let key = key_sort(store, &out)?;
        Function::ordered(store, out, key).map_err(CheckError::Decline)
    }

    /// A graph an operator here made strictly in key order from checked functions' keys, whose
    /// keys join to `key`, in its canonical form
    pub(crate) fn ordered(
        store: &'s S,
        graph: Vec<(S::Child, S::Child)>,
        key: SortId,
    ) -> Result<Self, Decline> {
        debug_assert!(
            strictly_ordered(store, graph.iter().map(|(k, _)| store.child(k)), "key").is_ok()
        );
        Ok(match FunctionParts::ordered(store, graph) {
            FunctionParts::Sequence(xs) => Function::Seq(CheckedSeq::new(store, xs)?),
            FunctionParts::Record(fs) => Function::Rec(CheckedFields::ordered(store, fs)?),
            FunctionParts::Graph(kv) => Function::Fun(CheckedGraph::with_key(store, kv, key)?),
        })
    }

    /// The sort of the function
    pub fn sort(&self) -> SortId {
        match self {
            Function::Seq(s) => s.sort(),
            Function::Rec(r) => r.sort(),
            Function::Fun(f) => f.sort(),
        }
    }
}

impl<S: Build + ?Sized> Function<'_, S> {
    /// The function, stored in the store it was checked against
    pub fn build(self) -> Result<S::Child, ResourceStop> {
        match self {
            Function::Seq(s) => s.build(),
            Function::Rec(r) => r.build(),
            Function::Fun(f) => f.build(),
        }
    }
}

impl From<CheckError> for super::OpError {
    fn from(e: CheckError) -> Self {
        match e {
            CheckError::Tlc(f) => super::OpError::Tlc(f),
            CheckError::Decline(d) => super::OpError::Decline(d),
        }
    }
}
