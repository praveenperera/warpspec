//! Canonical values: immutable TLA+ values in their one normalized form, checked as they are
//! built, and compared as TLC compares them
//!
//! A canonical value is a mathematical value with none of the history TLC's Java heap keeps
//! beside it: sets are sorted in TLC's order without duplicates, a function on `1..n` (or on
//! the empty set) is a sequence, one on a nonempty set of strings a record sorted by field
//! name in TLC's order, and any other function a graph sorted by key in TLC's order. Two equal
//! values have one form. It is not a promise to rebuild any Java object TLC held.
//!
//! Two invariants hold by construction:
//!
//! - A value proves its representation valid. Every compound value is built from a checked
//!   collection ([`CheckedSet`], [`CheckedSeq`], [`CheckedFields`], [`CheckedGraph`]), whose
//!   members or keys are strictly ordered and unique. A set TLC fails to sort is a value too
//!   ([`Node::Unsorted`]), as TLC raises nothing for a set it never sorts. A store's
//!   constructors for compound values take a token only this module can make, so no other path
//!   builds one.
//! - One function compares. [`compare`] walks two values, the first the receiver, as TLC's
//!   `equals` and `compareTo` do and returns a [`Compared`]: an order, TLC's error, or
//!   [`Compared::Unfixed`] where the answer depends on the class TLC holds a value in, the only
//!   answer a caller may decline ([`Decline`]). Whether two values are one value
//!   ([`Read::identical`]) is a separate question, for storage.
//!
//! [`Store`] is what holds canonical values: the hash-consed arena of `warpspec-intern`, whose
//! values are 32-bit handles, or owned trees ([`CanonValue`] in a [`Tree`]). Order, printing
//! ([`write_tlc`]) and operators ([`ops`]) are defined here once over any store, so the arena
//! and the compiler cannot drift apart. Operators that build a value need a [`Build`] store;
//! their errors are TLC's ([`OpFault`]), this core's declines ([`Decline`]) or the store's
//! limits ([`ResourceStop`]).

mod checked;
mod fault;
mod fmt;
mod name;
pub mod ops;
mod order;
mod ranked;
pub mod sort;
mod told;
mod tree;

use std::cmp::Ordering;

pub use checked::{
    CheckError, CheckedFields, CheckedGraph, CheckedSeq, CheckedSet, Function, Sealed,
};
pub use fault::{AdmissionError, Decline, OpError, OpErrorClass, OpFault};
pub use fmt::{prints_as_record, to_tlc_string, write_tlc};
pub use name::{MadeStrings, Name, NameTable, TableId};
pub use order::{Compared, Fcn, Key, cmp, compare, eq};
pub use ranked::{Lockstep, Pair, RankError, RankedFields, WalkEnd};
pub use sort::{FcnClass, FcnSort, Sort, SortId, Sorts};
pub use told::Told;
pub use tree::{CanonValue, Reader, Tree};

pub use crate::error::ResourceStop;
pub use crate::operation::Held;

/// Reads canonical values: their parts, names and printing, without their sorts
pub trait Read {
    /// Names one value of the store for as long as the store is borrowed: a handle, or a
    /// borrowed tree
    type Ref<'s>: Copy
    where
        Self: 's;
    /// What a compound value holds for each part, which also owns a value an operator builds
    type Child: Clone;
    /// The name of a string, which TLC orders by when it first interned it
    type Str: Clone + Eq;
    /// The name of a model value
    type Model: Clone + Eq;

    /// The value `v` names
    fn node<'s>(&'s self, v: Self::Ref<'s>) -> Node<'s, Self>;

    /// The value a part names
    fn child<'s>(&'s self, c: &'s Self::Child) -> Self::Ref<'s>;

    /// `v`, for a shorter borrow of the store, to use beside a value made within it
    fn shorten<'a: 'b, 'b>(v: Self::Ref<'a>) -> Self::Ref<'b>
    where
        Self: 'a;

    /// Whether `a` and `b` certainly name one value, found cheaply: one handle, or one shared
    /// tree. In a store that is not hash-consed, false says nothing
    fn same<'s>(&'s self, a: Self::Ref<'s>, b: Self::Ref<'s>) -> bool;

    /// Whether `a` and `b` name one value. Canonical forms are unique, so this is equality of
    /// the values part by part, defined on any pair, unlike TLC's `=`. A hash-consed store
    /// answers it with [`Read::same`]
    fn identical<'s>(&'s self, a: Self::Ref<'s>, b: Self::Ref<'s>) -> bool {
        self.same(a, b) || order::identical_nodes(self, self.node(a), self.node(b))
    }

    /// The text of a string
    fn str_text<'s>(&'s self, s: &'s Self::Str) -> &'s str;

    /// The name of a model value
    fn model_name<'s>(&'s self, m: &'s Self::Model) -> &'s str;

    /// The place of a string in TLC's order (`UniqueString`), unique to its text
    fn str_rank(&self, s: &Self::Str) -> u32;

    /// The place of a model value's name in TLC's order, unique to its name
    fn model_rank(&self, m: &Self::Model) -> u32;

    /// The type of a model value ([`model_type`])
    fn model_type(&self, m: &Self::Model) -> Option<char> {
        model_type(self.model_name(m))
    }

    /// Whether the name came after the known startup prefix
    fn made_string(&self, s: &Self::Str) -> bool;

    /// Record that the comparison used an order the search cannot prove
    fn note_name_order(&self, s: &Self::Str);

    /// TLC's order on two strings: by when TLC first interned each
    fn str_cmp(&self, a: &Self::Str, b: &Self::Str) -> Ordering {
        let order = self.str_rank(a).cmp(&self.str_rank(b));
        if !order.is_eq() && self.made_string(a) && self.made_string(b) {
            self.note_name_order(a);
        }
        order
    }

    /// TLC's order on two model values, by their names as strings are ordered
    fn model_cmp(&self, a: &Self::Model, b: &Self::Model) -> Ordering {
        self.model_rank(a).cmp(&self.model_rank(b))
    }
}

/// Holds canonical values with their sorts, so it can prove two of them comparable
pub trait Store: Read {
    /// The store's sorts
    fn sorts(&self) -> &Sorts;

    /// The sort of `v`, which the store keeps beside it
    fn sort<'s>(&'s self, v: Self::Ref<'s>) -> SortId;

    /// Whether `v` is a value of this store, as far as the store can tell: a value of another
    /// store has sorts and names this one does not rank
    fn owns<'s>(&'s self, v: Self::Ref<'s>) -> bool;

    /// Whether `s` is a string or field name of this store, which ranks it
    fn owns_str(&self, s: &Self::Str) -> bool;

    /// Which classes TLC may hold the functions of an operation's operands in, as far as the
    /// store knows. [`Told`] is a store that was told more
    fn held(&self) -> Held {
        Held::ANY
    }
}

/// A [`Store`] that can hold new values, which TLC's operators build
///
/// A compound value is stored only from a checked collection, through `store_*` methods that
/// take a [`Sealed`] token: a store implements them, and only this module calls them
pub trait Build: Store {
    /// The part that names `v`, to hold in a value being built or return from an operator
    fn own<'s>(&'s self, v: Self::Ref<'s>) -> Self::Child;

    /// `TRUE` or `FALSE`
    fn make_bool(&self, b: bool) -> Result<Self::Child, ResourceStop>;

    /// An integer
    fn make_int(&self, i: i32) -> Result<Self::Child, ResourceStop>;

    /// A string with this text, ranked after every name the store holds when it is new
    fn make_str(&self, text: &str) -> Result<Self::Child, ResourceStop>;

    /// The string a record field is named by
    fn make_field(&self, s: &Self::Str) -> Result<Self::Child, ResourceStop>;

    /// Stores the set a [`CheckedSet`] checked: `members` strictly in TLC's order, of `sort`
    fn store_set(
        &self,
        members: &[Self::Child],
        sort: SortId,
        _: Sealed,
    ) -> Result<Self::Child, ResourceStop>;

    /// Stores the set a [`CheckedSet`] found TLC cannot sort: `members` as written, of
    /// [`SortId::UNSORTED_SET`]. It is never the value [`Build::store_set`] stores
    fn store_unsorted(
        &self,
        members: &[Self::Child],
        _: Sealed,
    ) -> Result<Self::Child, ResourceStop>;

    /// Stores the sequence a [`CheckedSeq`] checked, of `sort`
    fn store_seq(
        &self,
        elems: &[Self::Child],
        sort: SortId,
        _: Sealed,
    ) -> Result<Self::Child, ResourceStop>;

    /// Stores the record a [`CheckedFields`] checked: nonempty, fields strictly by name in
    /// TLC's order, of `sort`
    fn store_rec(
        &self,
        fields: &[(Self::Str, Self::Child)],
        sort: SortId,
        _: Sealed,
    ) -> Result<Self::Child, ResourceStop>;

    /// Stores the function a [`CheckedGraph`] checked: keys strictly in TLC's order, of one
    /// sort, neither `1..n` nor all strings, of `sort`
    fn store_fun(
        &self,
        graph: &[(Self::Child, Self::Child)],
        sort: SortId,
        _: Sealed,
    ) -> Result<Self::Child, ResourceStop>;
}

/// One canonical value of store `S`, with its parts as the store holds them
pub enum Node<'s, S: Read + ?Sized + 's> {
    Bool(bool),
    Int(i32),
    Str(&'s S::Str),
    Model(&'s S::Model),
    /// Members sorted in TLC's order, without duplicates
    Set(&'s [S::Child]),
    /// A set enumeration TLC fails to sort, such as `{1, "a"}`, with its members as written.
    /// TLC holds it so until something sorts it. So every operation that lists, counts,
    /// compares, prints or stores it fails, and only a test of membership, or an operation that
    /// passes it on, answers
    Unsorted(&'s [S::Child]),
    /// A set of functions, records, tuples or subsets that is not empty and made of a set TLC
    /// fails to sort, which the node names. TLC holds such a set as written and sorts that part
    /// once it lists the set: every operation that reads a member fails. A store holds it as a
    /// set of that one member it cannot sort, which no enumeration is
    Unlisted(&'s S::Child),
    /// A sequence or tuple: the function on `1..n`, the empty one included
    Seq(&'s [S::Child]),
    /// A function on a nonempty set of strings, sorted by field name in TLC's order
    Rec(&'s [(S::Str, S::Child)]),
    /// Any other function, sorted by key in TLC's order
    Fun(&'s [(S::Child, S::Child)]),
}

/// What a store that holds `members` as a set TLC fails to sort holds
pub fn held_node<S: Read + ?Sized>(members: &[S::Child]) -> Node<'_, S> {
    match members {
        [part] => Node::Unlisted(part),
        _ => Node::Unsorted(members),
    }
}

impl<'s, S: Read + ?Sized> Clone for Node<'s, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'s, S: Read + ?Sized> Copy for Node<'s, S> {}

impl<S: Read + ?Sized> Node<'_, S> {
    /// What TLC calls a value of this kind in an error
    pub fn kind_name(&self) -> &'static str {
        match self {
            Node::Bool(_) => "a Boolean",
            Node::Int(_) => "an integer",
            Node::Str(_) => "a string",
            Node::Model(_) => "a model value",
            Node::Set(_) | Node::Unsorted(_) | Node::Unlisted(_) => "a set",
            Node::Seq(_) => "a sequence",
            Node::Rec(_) => "a record",
            Node::Fun(_) => "a function",
        }
    }

    /// Whether the value is a function: a sequence, a record or another function
    pub fn is_fcn(&self) -> bool {
        matches!(self, Node::Seq(_) | Node::Rec(_) | Node::Fun(_))
    }
}

/// The type TLC gives a model value named `name`: a name longer than two characters with `_`
/// second, such as `a_1`, is typed by its first character, and compares only with model
/// values of its type or untyped ones
pub fn model_type(name: &str) -> Option<char> {
    let mut cs = name.chars();
    match (cs.next(), cs.next(), cs.next()) {
        (Some(c), Some('_'), Some(_)) => Some(c),
        _ => None,
    }
}
