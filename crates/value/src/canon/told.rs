//! A store beside what is known of the operands of one operation

use super::{Build, Held, Node, Read, ResourceStop, Sealed, SortId, Sorts, Store};

/// A store for operations whose operands hold functions only in the classes `held` admits
#[derive(Debug)]
pub struct Told<'a, S: ?Sized> {
    store: &'a S,
    held: Held,
}

impl<'a, S: ?Sized> Told<'a, S> {
    /// `store`, for operands `held` is true of
    pub fn new(store: &'a S, held: Held) -> Self {
        Told { store, held }
    }
}

impl<S: Read + ?Sized> Read for Told<'_, S> {
    type Ref<'s>
        = S::Ref<'s>
    where
        Self: 's;
    type Child = S::Child;
    type Str = S::Str;
    type Model = S::Model;

    fn node<'s>(&'s self, v: Self::Ref<'s>) -> Node<'s, Self> {
        match self.store.node(v) {
            Node::Bool(b) => Node::Bool(b),
            Node::Int(i) => Node::Int(i),
            Node::Str(s) => Node::Str(s),
            Node::Model(m) => Node::Model(m),
            Node::Set(xs) => Node::Set(xs),
            Node::Unsorted(xs) => Node::Unsorted(xs),
            Node::Unlisted(part) => Node::Unlisted(part),
            Node::Seq(xs) => Node::Seq(xs),
            Node::Rec(fs) => Node::Rec(fs),
            Node::Fun(kv) => Node::Fun(kv),
        }
    }

    fn child<'s>(&'s self, c: &'s Self::Child) -> Self::Ref<'s> {
        self.store.child(c)
    }

    fn shorten<'a: 'b, 'b>(v: Self::Ref<'a>) -> Self::Ref<'b>
    where
        Self: 'a,
    {
        S::shorten(v)
    }

    fn same<'s>(&'s self, a: Self::Ref<'s>, b: Self::Ref<'s>) -> bool {
        self.store.same(a, b)
    }

    fn identical<'s>(&'s self, a: Self::Ref<'s>, b: Self::Ref<'s>) -> bool {
        self.store.identical(a, b)
    }

    fn str_text<'s>(&'s self, s: &'s Self::Str) -> &'s str {
        self.store.str_text(s)
    }

    fn model_name<'s>(&'s self, m: &'s Self::Model) -> &'s str {
        self.store.model_name(m)
    }

    fn str_rank(&self, s: &Self::Str) -> u32 {
        self.store.str_rank(s)
    }

    fn model_rank(&self, m: &Self::Model) -> u32 {
        self.store.model_rank(m)
    }

    fn model_type(&self, m: &Self::Model) -> Option<char> {
        self.store.model_type(m)
    }

    fn made_string(&self, s: &Self::Str) -> bool {
        self.store.made_string(s)
    }

    fn note_name_order(&self, s: &Self::Str) {
        self.store.note_name_order(s);
    }
}

impl<S: Store + ?Sized> Store for Told<'_, S> {
    fn sorts(&self) -> &Sorts {
        self.store.sorts()
    }

    fn sort<'s>(&'s self, v: Self::Ref<'s>) -> SortId {
        self.store.sort(v)
    }

    fn owns<'s>(&'s self, v: Self::Ref<'s>) -> bool {
        self.store.owns(v)
    }

    fn owns_str(&self, s: &Self::Str) -> bool {
        self.store.owns_str(s)
    }

    fn held(&self) -> Held {
        self.held
    }
}

impl<S: Build + ?Sized> Build for Told<'_, S> {
    fn own<'s>(&'s self, v: Self::Ref<'s>) -> Self::Child {
        self.store.own(v)
    }

    fn make_bool(&self, b: bool) -> Result<Self::Child, ResourceStop> {
        self.store.make_bool(b)
    }

    fn make_int(&self, i: i32) -> Result<Self::Child, ResourceStop> {
        self.store.make_int(i)
    }

    fn make_str(&self, text: &str) -> Result<Self::Child, ResourceStop> {
        self.store.make_str(text)
    }

    fn make_field(&self, s: &Self::Str) -> Result<Self::Child, ResourceStop> {
        self.store.make_field(s)
    }

    fn store_set(
        &self,
        members: &[Self::Child],
        sort: SortId,
        sealed: Sealed,
    ) -> Result<Self::Child, ResourceStop> {
        self.store.store_set(members, sort, sealed)
    }

    fn store_unsorted(
        &self,
        members: &[Self::Child],
        sealed: Sealed,
    ) -> Result<Self::Child, ResourceStop> {
        self.store.store_unsorted(members, sealed)
    }

    fn store_seq(
        &self,
        elems: &[Self::Child],
        sort: SortId,
        sealed: Sealed,
    ) -> Result<Self::Child, ResourceStop> {
        self.store.store_seq(elems, sort, sealed)
    }

    fn store_rec(
        &self,
        fields: &[(Self::Str, Self::Child)],
        sort: SortId,
        sealed: Sealed,
    ) -> Result<Self::Child, ResourceStop> {
        self.store.store_rec(fields, sort, sealed)
    }

    fn store_fun(
        &self,
        graph: &[(Self::Child, Self::Child)],
        sort: SortId,
        sealed: Sealed,
    ) -> Result<Self::Child, ResourceStop> {
        self.store.store_fun(graph, sort, sealed)
    }
}
