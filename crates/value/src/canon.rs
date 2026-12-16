//! TLC's semantics on canonical values, written once for every store that holds them
//!
//! A canonical value is a TLA+ value in its one normalized form, with none of the history
//! TLC's Java heap keeps beside it: sets are sorted in TLC's order without duplicates, a
//! function on `1..n` (or on the empty set) is a sequence, one on a nonempty set of strings a
//! record sorted by field name in TLC's order, and any other function a graph sorted by key in
//! TLC's order. There are no lazy sets, no insertion orders waiting to be normalized, and no
//! Java class beside the value, so two equal values have one form.
//!
//! [`Store`] is what holds canonical values: the hash-consed arena of `warpspec-intern`, whose
//! values are 32-bit handles, or owned trees ([`CanonValue`]). Its order and equality
//! ([`cmp`], [`eq`]), printing ([`write_tlc`]) and operators ([`ops`]) are TLC's, defined here
//! once over any store, so the arena and the compiler cannot drift apart. Operators that build
//! a value need a [`Build`] store; their errors are TLC's ([`OpFault`]) or the store's limits
//! ([`ResourceStop`]).
//!
//! [`Value::to_canon`](crate::Value::to_canon) is the one boundary from TLC's full object
//! model into canonical values: it refuses a value whose behavior depends on that history
//! ([`CanonError::IdentitySensitive`]).

mod fault;
mod fmt;
pub mod ops;
mod order;
#[cfg(feature = "object-model")]
mod tree;

use std::cmp::Ordering;

pub use fault::{OpError, OpFault};
pub use fmt::{prints_as_record, to_tlc_string, write_tlc};
pub use order::{Fcn, Key, cmp, eq, in_stored_order, search, sort_graph, sort_set, try_sort};
#[cfg(feature = "object-model")]
pub use tree::{CanonError, CanonValue, IdentitySensitive, NoNames, Tree};

pub use crate::error::ResourceStop;

/// Holds canonical values: the arena of `warpspec-intern` (handles), or owned trees
/// ([`Tree`]). Each value is a [`Node`] whose parts are [`Store::Child`]ren
pub trait Store {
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
    /// the values part by part, not TLC's `=`, which may fail where this is false. A
    /// hash-consed store answers it with [`Store::same`]
    fn identical<'s>(&'s self, a: Self::Ref<'s>, b: Self::Ref<'s>) -> bool {
        self.same(a, b) || order::identical_nodes(self, self.node(a), self.node(b))
    }

    /// The text of a string
    fn str_text<'s>(&'s self, s: &'s Self::Str) -> &'s str;

    /// The name of a model value
    fn model_name<'s>(&'s self, m: &'s Self::Model) -> &'s str;

    /// TLC's order on two strings: by when TLC first interned each (`UniqueString`)
    fn str_cmp(&self, a: &Self::Str, b: &Self::Str) -> Ordering;

    /// TLC's order on two model values, by their names as [`Store::str_cmp`] orders strings
    fn model_cmp(&self, a: &Self::Model, b: &Self::Model) -> Ordering;

    /// The type of a model value ([`model_type`])
    fn model_type(&self, m: &Self::Model) -> Option<char> {
        model_type(self.model_name(m))
    }
}

/// A [`Store`] that can hold new values, which TLC's operators build
pub trait Build: Store {
    /// The part that names `v`, to hold in a value being built or return from an operator
    fn own<'s>(&'s self, v: Self::Ref<'s>) -> Self::Child;

    /// `TRUE` or `FALSE`
    fn make_bool(&self, b: bool) -> Result<Self::Child, ResourceStop>;

    /// An integer
    fn make_int(&self, i: i32) -> Result<Self::Child, ResourceStop>;

    /// A string with this text
    fn make_str(&self, text: &str) -> Result<Self::Child, ResourceStop>;

    /// The string a record field is named by
    fn make_field(&self, s: &Self::Str) -> Result<Self::Child, ResourceStop>;

    /// The set of `xs`, which are sorted in TLC's order without duplicates
    fn make_set(&self, xs: &[Self::Child]) -> Result<Self::Child, ResourceStop>;

    /// The sequence of `xs`, which is also the function on `1..n`
    fn make_seq(&self, xs: &[Self::Child]) -> Result<Self::Child, ResourceStop>;

    /// The record of these fields, which are nonempty and sorted by name in TLC's order
    fn make_rec(&self, fs: &[(Self::Str, Self::Child)]) -> Result<Self::Child, ResourceStop>;

    /// The function of this graph, sorted by key in TLC's order, whose domain is neither
    /// `1..n` nor a nonempty set of strings
    fn make_fun(&self, kv: &[(Self::Child, Self::Child)]) -> Result<Self::Child, ResourceStop>;
}

/// One canonical value of store `S`, with its parts as the store holds them
pub enum Node<'s, S: Store + ?Sized + 's> {
    Bool(bool),
    Int(i32),
    Str(&'s S::Str),
    Model(&'s S::Model),
    /// Members sorted in TLC's order, without duplicates
    Set(&'s [S::Child]),
    /// A sequence or tuple: the function on `1..n`, the empty one included
    Seq(&'s [S::Child]),
    /// A function on a nonempty set of strings, sorted by field name in TLC's order
    Rec(&'s [(S::Str, S::Child)]),
    /// Any other function, sorted by key in TLC's order
    Fun(&'s [(S::Child, S::Child)]),
}

impl<'s, S: Store + ?Sized> Clone for Node<'s, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'s, S: Store + ?Sized> Copy for Node<'s, S> {}

impl<S: Store + ?Sized> Node<'_, S> {
    /// What TLC calls a value of this kind in an error
    pub fn kind_name(&self) -> &'static str {
        match self {
            Node::Bool(_) => "a Boolean",
            Node::Int(_) => "an integer",
            Node::Str(_) => "a string",
            Node::Model(_) => "a model value",
            Node::Set(_) => "a set",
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
