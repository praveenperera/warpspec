//! Owned canonical values, held in a [`Tree`] store
//!
//! A [`CanonValue`] shares its parts between clones and keeps its sort beside it. It is built
//! only by its store, from checked collections, and belongs to that store: its names are the
//! store's [`NameTable`]'s and its sort the store's [`Sorts`]'. Another store declines it

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use super::{
    Build, CheckError, Decline, Name, NameTable, Node, OpError, Read, ResourceStop, Sealed, SortId,
    Sorts, Store, TableId, cmp, eq, ops, order::listed, write_tlc,
};

/// An immutable canonical value that owns its parts: the form the compiler sees a constant in,
/// and a stored state's values. Clones share the parts of a collection
///
/// `==` and hashing are of the values themselves, since each has one form: whether two values
/// are one value, not TLC's `=`, which a [`Tree`] answers. `Display` prints the value as TLC does
#[derive(Clone)]
pub struct CanonValue {
    store: TableId,
    sort: SortId,
    repr: Repr,
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Repr {
    Bool(bool),
    Int(i32),
    Str(Name),
    Model(Name),
    Set(Rc<[CanonValue]>),
    Unsorted(Rc<[CanonValue]>),
    Seq(Rc<[CanonValue]>),
    Rec(Rc<[(Name, CanonValue)]>),
    Fun(Rc<[(CanonValue, CanonValue)]>),
}

impl Repr {
    /// Whether the two are one scalar, or share the parts of one collection
    fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Set(a), Self::Set(b))
            | (Self::Unsorted(a), Self::Unsorted(b))
            | (Self::Seq(a), Self::Seq(b)) => Rc::ptr_eq(a, b),
            (Self::Rec(a), Self::Rec(b)) => Rc::ptr_eq(a, b),
            (Self::Fun(a), Self::Fun(b)) => Rc::ptr_eq(a, b),
            (Self::Set(_) | Self::Unsorted(_) | Self::Seq(_) | Self::Rec(_) | Self::Fun(_), _) => {
                false
            }
            (Self::Bool(_) | Self::Int(_) | Self::Str(_) | Self::Model(_), _) => self == other,
        }
    }
}

impl CanonValue {
    /// The value as a node, its parts borrowed
    pub fn node(&self) -> Node<'_, Reader> {
        Reader.node(self)
    }

    /// The sort of the value, in its store's [`Sorts`]
    pub fn sort(&self) -> SortId {
        self.sort
    }

    /// The store the value belongs to
    pub fn store(&self) -> TableId {
        self.store
    }
}

impl PartialEq for CanonValue {
    fn eq(&self, other: &Self) -> bool {
        self.store == other.store && (self.repr.same(&other.repr) || self.repr == other.repr)
    }
}

impl Eq for CanonValue {}

impl Hash for CanonValue {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.store.hash(state);
        self.repr.hash(state);
    }
}

impl fmt::Display for CanonValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_tlc(&Reader, self, f)
    }
}

impl fmt::Debug for CanonValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}

/// Reads owned values, which carry their names, without a store: for printing them and taking
/// them apart
#[derive(Clone, Copy, Debug, Default)]
pub struct Reader;

macro_rules! impl_canon_read {
    ($ty:ty) => {
        impl Read for $ty {
            type Ref<'s> = &'s CanonValue;
            type Child = CanonValue;
            type Str = Name;
            type Model = Name;

            fn node<'s>(&'s self, v: &'s CanonValue) -> Node<'s, Self> {
                match &v.repr {
                    Repr::Bool(b) => Node::Bool(*b),
                    Repr::Int(i) => Node::Int(*i),
                    Repr::Str(s) => Node::Str(s),
                    Repr::Model(m) => Node::Model(m),
                    Repr::Set(xs) => Node::Set(xs),
                    Repr::Unsorted(xs) => Node::Unsorted(xs),
                    Repr::Seq(xs) => Node::Seq(xs),
                    Repr::Rec(fs) => Node::Rec(fs),
                    Repr::Fun(kv) => Node::Fun(kv),
                }
            }

            fn child<'s>(&'s self, c: &'s CanonValue) -> &'s CanonValue {
                c
            }

            fn shorten<'a: 'b, 'b>(v: &'a CanonValue) -> &'b CanonValue {
                v
            }

            fn same<'s>(&'s self, a: &'s CanonValue, b: &'s CanonValue) -> bool {
                a.store == b.store && a.repr.same(&b.repr)
            }

            fn identical<'s>(&'s self, a: &'s CanonValue, b: &'s CanonValue) -> bool {
                a == b
            }

            fn str_text<'s>(&'s self, s: &'s Name) -> &'s str {
                s.as_str()
            }

            fn model_name<'s>(&'s self, m: &'s Name) -> &'s str {
                m.as_str()
            }

            fn made_string(&self, s: &Name) -> bool {
                s.made()
            }

            fn note_name_order(&self, s: &Name) {
                s.note_order();
            }

            fn str_rank(&self, s: &Name) -> u32 {
                s.rank()
            }

            fn model_rank(&self, m: &Name) -> u32 {
                m.rank()
            }

            fn model_type(&self, m: &Name) -> Option<char> {
                m.model_type()
            }
        }
    };
}

impl_canon_read!(Reader);

/// The store of owned [`CanonValue`]s: one table of ranked names and the sorts of its values.
/// Every value it builds belongs to it; it declines a value of another store
#[derive(Debug)]
pub struct Tree {
    names: NameTable,
    sorts: Sorts,
}

impl Tree {
    /// A store whose names are ranked as `names` ranks them
    pub fn new(names: NameTable) -> Self {
        Tree {
            names,
            sorts: Sorts::new(),
        }
    }

    /// The store's names
    pub fn names(&self) -> &NameTable {
        &self.names
    }

    fn value(&self, sort: SortId, repr: Repr) -> CanonValue {
        CanonValue {
            store: self.names.id(),
            sort,
            repr,
        }
    }

    /// `TRUE` or `FALSE`
    pub fn bool(&self, b: bool) -> CanonValue {
        self.value(SortId::BOOL, Repr::Bool(b))
    }

    /// An integer
    pub fn int(&self, i: i32) -> CanonValue {
        self.value(SortId::INT, Repr::Int(i))
    }

    /// The string of `name`, which must be one of this store's names
    pub fn str(&self, name: Name) -> Result<CanonValue, Decline> {
        self.own_name(&name)?;
        Ok(self.value(SortId::STR, Repr::Str(name)))
    }

    /// The model value of `name`, which must be one of this store's names
    pub fn model(&self, name: Name) -> Result<CanonValue, Decline> {
        self.own_name(&name)?;
        let sort = self.sorts.model(name.model_type());
        Ok(self.value(sort, Repr::Model(name)))
    }

    fn own_name(&self, name: &Name) -> Result<(), Decline> {
        match name.table() == self.names.id() {
            true => Ok(()),
            false => Err(Decline::NameOrder(format!(
                "{name:?} is ranked by another table"
            ))),
        }
    }

    /// The set of `members`, in any order and with any repeats
    pub fn set(&self, members: Vec<CanonValue>) -> Result<CanonValue, OpError> {
        ops::set(self, members)
    }

    /// The sequence of `elems`
    pub fn seq(&self, elems: Vec<CanonValue>) -> Result<CanonValue, OpError> {
        ops::seq(self, elems)
    }

    /// The record of these fields, in any order; a name given twice is TLC's error
    pub fn record(&self, fields: Vec<(Name, CanonValue)>) -> Result<CanonValue, OpError> {
        for (n, _) in &fields {
            self.own_name(n)?;
        }
        ops::record(self, fields)
    }

    /// The function of this graph, in any order, in its canonical form
    pub fn function(&self, graph: Vec<(CanonValue, CanonValue)>) -> Result<CanonValue, OpError> {
        ops::function(self, graph)
    }

    /// TLC's order on `a` and `b`, or its error, as [`super::compare`] says
    pub fn cmp(&self, a: &CanonValue, b: &CanonValue) -> Result<Ordering, CheckError> {
        cmp(self, a, b)
    }

    /// Whether TLC orders every two of `xs`, so that it can sort any set of them
    pub fn orders_all<'v>(&self, xs: impl IntoIterator<Item = &'v CanonValue>) -> bool {
        self.sorts
            .join_all(xs.into_iter().map(CanonValue::sort))
            .is_some()
    }

    /// `xs` once each, in an order that agrees with TLC's on every two it orders
    pub fn listed(&self, xs: &[CanonValue]) -> Vec<CanonValue> {
        listed(self, xs)
    }

    /// TLC's equality on `a` and `b`, or its error, as [`super::compare`] says
    pub fn eq(&self, a: &CanonValue, b: &CanonValue) -> Result<bool, CheckError> {
        eq(self, a, b)
    }
}

impl_canon_read!(Tree);

impl Store for Tree {
    fn sorts(&self) -> &Sorts {
        &self.sorts
    }

    fn sort<'s>(&'s self, v: &'s CanonValue) -> SortId {
        v.sort
    }

    fn owns<'s>(&'s self, v: &'s CanonValue) -> bool {
        v.store == self.names.id()
    }

    fn owns_str(&self, s: &Name) -> bool {
        s.table() == self.names.id()
    }
}

impl Build for Tree {
    fn own<'s>(&'s self, v: &'s CanonValue) -> CanonValue {
        v.clone()
    }

    fn make_bool(&self, b: bool) -> Result<CanonValue, ResourceStop> {
        Ok(self.bool(b))
    }

    fn make_int(&self, i: i32) -> Result<CanonValue, ResourceStop> {
        Ok(self.int(i))
    }

    fn make_str(&self, text: &str) -> Result<CanonValue, ResourceStop> {
        Ok(self.value(SortId::STR, Repr::Str(self.names.name(text))))
    }

    fn make_field(&self, s: &Name) -> Result<CanonValue, ResourceStop> {
        Ok(self.value(SortId::STR, Repr::Str(s.clone())))
    }

    fn store_set(
        &self,
        members: &[CanonValue],
        sort: SortId,
        _: Sealed,
    ) -> Result<CanonValue, ResourceStop> {
        Ok(self.value(sort, Repr::Set(members.into())))
    }

    fn store_unsorted(
        &self,
        members: &[CanonValue],
        _: Sealed,
    ) -> Result<CanonValue, ResourceStop> {
        Ok(self.value(SortId::UNSORTED_SET, Repr::Unsorted(members.into())))
    }

    fn store_seq(
        &self,
        elems: &[CanonValue],
        sort: SortId,
        _: Sealed,
    ) -> Result<CanonValue, ResourceStop> {
        Ok(self.value(sort, Repr::Seq(elems.into())))
    }

    fn store_rec(
        &self,
        fields: &[(Name, CanonValue)],
        sort: SortId,
        _: Sealed,
    ) -> Result<CanonValue, ResourceStop> {
        Ok(self.value(sort, Repr::Rec(fields.into())))
    }

    fn store_fun(
        &self,
        graph: &[(CanonValue, CanonValue)],
        sort: SortId,
        _: Sealed,
    ) -> Result<CanonValue, ResourceStop> {
        Ok(self.value(sort, Repr::Fun(graph.into())))
    }
}
