//! TLC's order and equality on canonical values proven comparable
//!
//! As TLC's `compareTo`: Booleans FALSE before TRUE, integers by value, strings and model
//! values by when TLC first interned their names, an untyped model value before every value
//! but another model value, sets by size then member by member, and functions by domain size,
//! then the domains key by key, then the values. That order is defined here only on a
//! [`ComparablePair`], whose sorts join ([`super::sort`]): there it is total, cannot fail,
//! and is TLC's whichever operand is the receiver. Equality there is identity of the
//! canonical forms. A pair whose sorts do not join is TLC's error when their kinds clash
//! ([`super::Sorts::clash`]), and declined ([`Decline`]) otherwise, never answered with a
//! guess

use std::cmp::Ordering;

use super::fmt::node_string;
use super::{CheckError, Decline, Node, OpFault, Read, SortId, Store};

/// A function's graph viewed without building it: a sequence keys `1..n`, a record its field
/// names
pub enum Fcn<'s, S: Read + ?Sized + 's> {
    Seq(&'s [S::Child]),
    Rec(&'s [(S::Str, S::Child)]),
    Fun(&'s [(S::Child, S::Child)]),
}

impl<S: Read + ?Sized> Clone for Fcn<'_, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S: Read + ?Sized> Copy for Fcn<'_, S> {}

/// A key of a function's graph
pub enum Key<'s, S: Read + ?Sized + 's> {
    /// A sequence's index
    Int(i32),
    /// A record's field name
    Str(&'s S::Str),
    /// Any other function's key
    Val(S::Ref<'s>),
}

impl<S: Read + ?Sized> Clone for Key<'_, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S: Read + ?Sized> Copy for Key<'_, S> {}

impl<'s, S: Read + ?Sized> Fcn<'s, S> {
    /// The graph of `v`, or `None` when it is no function
    pub fn of(v: Node<'s, S>) -> Option<Self> {
        match v {
            Node::Seq(xs) => Some(Fcn::Seq(xs)),
            Node::Rec(fs) => Some(Fcn::Rec(fs)),
            Node::Fun(kv) => Some(Fcn::Fun(kv)),
            _ => None,
        }
    }

    /// The size of the domain
    pub fn len(self) -> usize {
        match self {
            Fcn::Seq(xs) => xs.len(),
            Fcn::Rec(fs) => fs.len(),
            Fcn::Fun(kv) => kv.len(),
        }
    }

    /// Whether the domain is empty
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// The `i`th key in TLC's order
    pub fn key(self, s: &'s S, i: usize) -> Key<'s, S> {
        match self {
            Fcn::Seq(_) => Key::Int(i as i32 + 1),
            Fcn::Rec(fs) => Key::Str(&fs[i].0),
            Fcn::Fun(kv) => Key::Val(s.child(&kv[i].0)),
        }
    }

    /// The value at the `i`th key
    pub fn val(self, s: &'s S, i: usize) -> S::Ref<'s> {
        s.child(self.val_child(i))
    }

    /// The part holding the value at the `i`th key
    pub fn val_child(self, i: usize) -> &'s S::Child {
        match self {
            Fcn::Seq(xs) => &xs[i],
            Fcn::Rec(fs) => &fs[i].1,
            Fcn::Fun(kv) => &kv[i].1,
        }
    }
}

impl<'s, S: Read + ?Sized> Key<'s, S> {
    /// The key as a value
    pub fn node(self, s: &'s S) -> Node<'s, S> {
        match self {
            Key::Int(i) => Node::Int(i),
            Key::Str(x) => Node::Str(x),
            Key::Val(v) => s.node(v),
        }
    }
}

/// Two values of one store whose sorts join: TLC compares them without error, and with one
/// answer whichever is the receiver. The proof is the joined sort, which only [`Self::new`]
/// computes
pub struct ComparablePair<'s, S: Store + ?Sized> {
    store: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
    joined: SortId,
}

impl<'s, S: Store + ?Sized> ComparablePair<'s, S> {
    /// The pair `a`, `b`; when their sorts do not join, TLC's error naming `op` if their
    /// kinds clash, and a decline otherwise
    pub fn new(
        store: &'s S,
        op: &'static str,
        a: S::Ref<'s>,
        b: S::Ref<'s>,
    ) -> Result<Self, CheckError> {
        if !store.owns(a) || !store.owns(b) {
            return Err(Decline::Layout("a part of another store".into()).into());
        }
        let (sa, sb) = (store.sort(a), store.sort(b));
        match store.sorts().join(sa, sb) {
            Some(joined) => Ok(ComparablePair {
                store,
                a,
                b,
                joined,
            }),
            None => Err(unjoined(store, op, a, b)),
        }
    }

    /// TLC's order on the pair (`compareTo`)
    pub fn cmp(&self) -> Ordering {
        cmp_proven(self.store, self.a, self.b)
    }

    /// TLC's equality on the pair (`equals`): canonical forms are unique, so equal values are
    /// one value
    pub fn eq(&self) -> bool {
        self.store.identical(self.a, self.b)
    }

    /// The sort both operands have
    pub fn sort(&self) -> SortId {
        self.joined
    }
}

/// Why two values whose sorts do not join have no comparison: TLC's error when their kinds
/// clash (at top level or at the first differing position of two same-class collections of
/// equal size), so TLC fails whichever is the receiver, and a decline otherwise
fn unjoined<'s, S: Store + ?Sized>(
    store: &'s S,
    op: &'static str,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> CheckError {
    let clashes = structural_clash(store, a, b);
    let (a, b) = (
        node_string(store, store.node(a)),
        node_string(store, store.node(b)),
    );
    if clashes {
        CheckError::Tlc(OpFault::KindClash { op, a, b })
    } else {
        CheckError::Decline(Decline::Incomparable { op, a, b })
    }
}

/// What TLC's `compareTo` does on two values, whichever is the receiver
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Relation {
    Ordered(Ordering),
    Fails(Clash),
    /// The pair tells nothing of TLC's answer, which its classes may decide
    Unknown,
}

/// Why no receiver compares a pair
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Clash {
    Kinds,
    /// One is a typed model value and the other is not of its type
    ModelType,
}

/// Whether both TLC's `compareTo` and `equals` fail on `(a, b)` in either receiver order
fn structural_clash<'s, S: Store + ?Sized>(store: &'s S, a: S::Ref<'s>, b: S::Ref<'s>) -> bool {
    relation(store, a, b) == Relation::Fails(Clash::Kinds)
}

/// The relation of `a` and `b`: their kinds' at top level via [`super::Sorts::clash`], their
/// order where their sorts join, or else that of the first non-identical element, key, or
/// value of two same-class collections of equal length (matching `SetEnumValue`, `TupleValue`,
/// `RecordValue`, and listed `FcnRcdValue` walk order)
fn relation<'s, S: Store + ?Sized>(store: &'s S, a: S::Ref<'s>, b: S::Ref<'s>) -> Relation {
    let sorts = store.sorts();
    let (sa, sb) = (store.sort(a), store.sort(b));
    if sorts.clash(sa, sb) {
        return Relation::Fails(Clash::Kinds);
    }
    if let (Some(x), Some(y)) = (sorts.kind(sa), sorts.kind(sb))
        && x.never_ordered(y)
    {
        return Relation::Fails(Clash::ModelType);
    }
    if sorts.join(sa, sb).is_some() {
        return Relation::Ordered(cmp_proven(store, a, b));
    }
    let first = |pairs: &mut dyn Iterator<Item = (&'s S::Child, &'s S::Child)>| {
        pairs
            .map(|(x, y)| (store.child(x), store.child(y)))
            .find(|&(x, y)| !store.identical(x, y))
            .map_or(Relation::Unknown, |(x, y)| relation(store, x, y))
    };
    match (store.node(a), store.node(b)) {
        (Node::Set(xs), Node::Set(ys)) | (Node::Seq(xs), Node::Seq(ys)) if xs.len() == ys.len() => {
            first(&mut xs.iter().zip(ys))
        }
        (Node::Rec(xs), Node::Rec(ys))
            if xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|((kx, _), (ky, _))| store.str_cmp(kx, ky).is_eq()) =>
        {
            first(&mut xs.iter().zip(ys).map(|((_, x), (_, y))| (x, y)))
        }
        (Node::Fun(xs), Node::Fun(ys)) if xs.len() == ys.len() => {
            let keys = xs.iter().zip(ys).map(|((x, _), (y, _))| (x, y));
            let values = xs.iter().zip(ys).map(|((_, x), (_, y))| (x, y));
            first(&mut keys.chain(values))
        }
        _ => Relation::Unknown,
    }
}

/// Whether TLC fails to sort `members` in every order they may be listed: a sort that ends
/// has compared each value with its neighbors, so a pair that never compares needs others
/// that order it
pub fn never_sorts<'s, S: Store + ?Sized>(store: &'s S, members: &[S::Ref<'s>]) -> bool {
    let n = members.len();
    let mut below = vec![vec![false; n]; n];
    let mut clashes = Vec::new();
    for j in 1..n {
        for i in 0..j {
            let (up, down) = match relation(store, members[i], members[j]) {
                Relation::Ordered(Ordering::Less) => (true, false),
                Relation::Ordered(Ordering::Greater) => (false, true),
                Relation::Ordered(Ordering::Equal) | Relation::Unknown => (true, true),
                Relation::Fails(Clash::Kinds | Clash::ModelType) => {
                    clashes.push((i, j));
                    (false, false)
                }
            };
            below[i][j] = up;
            below[j][i] = down;
        }
    }
    if clashes.is_empty() {
        return false;
    }
    for k in 0..n {
        let through = below[k].clone();
        for row in &mut below {
            if row[k] {
                for (to, &reached) in row.iter_mut().zip(&through) {
                    *to |= reached;
                }
            }
        }
    }
    clashes
        .into_iter()
        .any(|(i, j)| !below[i][j] && !below[j][i])
}

/// TLC's order on `a` and `b` (`compareTo`), which sorts sets and decides `CHOOSE`; TLC's
/// error where their kinds clash and declined where the pair is otherwise not proven
/// comparable
pub fn cmp<'s, S: Store + ?Sized>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<Ordering, CheckError> {
    Ok(ComparablePair::new(s, "compare", a, b)?.cmp())
}

/// TLC's equality (`=`) on `a` and `b`: TLC's error where their kinds clash, such as
/// `1 = "a"`, and declined where the pair is otherwise not proven comparable, such as a record
/// and a tuple, which TLC fails on only as the record's comparison
pub fn eq<'s, S: Store + ?Sized>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<bool, CheckError> {
    if s.same(a, b) && s.owns(a) {
        return Ok(true);
    }
    Ok(ComparablePair::new(s, "check equality of", a, b)?.eq())
}

/// The order of kinds this module falls back to on a pair no proof reaches, so the order stays
/// total; a proven pair never compares two kinds other than a model value and another value,
/// or functions of two classes of different sizes
fn kind_rank<S: Read + ?Sized>(v: &Node<'_, S>) -> u8 {
    match v {
        Node::Model(_) => 0,
        Node::Bool(_) => 1,
        Node::Int(_) => 2,
        Node::Str(_) => 3,
        Node::Set(_) => 4,
        Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => 5,
    }
}

/// TLC's order on two values of a proven pair, or on parts of one checked collection
pub(crate) fn cmp_proven<'s, S: Read + ?Sized>(s: &'s S, a: S::Ref<'s>, b: S::Ref<'s>) -> Ordering {
    if s.same(a, b) {
        return Ordering::Equal;
    }
    cmp_nodes(s, s.node(a), s.node(b))
}

fn cmp_nodes<'s, S: Read + ?Sized>(s: &'s S, a: Node<'s, S>, b: Node<'s, S>) -> Ordering {
    use Node as N;
    match (a, b) {
        (N::Model(x), N::Model(y)) => s.model_cmp(x, y),
        (N::Bool(x), N::Bool(y)) => x.cmp(&y),
        (N::Int(x), N::Int(y)) => x.cmp(&y),
        (N::Str(x), N::Str(y)) => s.str_cmp(x, y),
        (N::Set(xs), N::Set(ys)) => xs.len().cmp(&ys.len()).then_with(|| {
            xs.iter()
                .zip(ys)
                .map(|(x, y)| cmp_proven(s, s.child(x), s.child(y)))
                .find(|o| o.is_ne())
                .unwrap_or(Ordering::Equal)
        }),
        _ => match (Fcn::of(a), Fcn::of(b)) {
            (Some(f), Some(g)) => cmp_fcn(s, f, g),
            _ => kind_rank(&a).cmp(&kind_rank(&b)),
        },
    }
}

/// Two functions in TLC's order: domain size, then the domains key by key, then the values
fn cmp_fcn<'s, S: Read + ?Sized>(s: &'s S, f: Fcn<'s, S>, g: Fcn<'s, S>) -> Ordering {
    let o = f.len().cmp(&g.len());
    if o.is_ne() {
        return o;
    }
    for i in 0..f.len() {
        let o = cmp_key(s, f.key(s, i), g.key(s, i));
        if o.is_ne() {
            return o;
        }
    }
    for i in 0..f.len() {
        let o = cmp_proven(s, f.val(s, i), g.val(s, i));
        if o.is_ne() {
            return o;
        }
    }
    Ordering::Equal
}

/// TLC's order on two keys of functions' graphs whose key sorts join
pub(crate) fn cmp_key<'s, S: Read + ?Sized>(s: &'s S, a: Key<'s, S>, b: Key<'s, S>) -> Ordering {
    match (a, b) {
        (Key::Val(x), Key::Val(y)) => cmp_proven(s, x, y),
        (Key::Int(x), Key::Int(y)) => x.cmp(&y),
        (Key::Str(x), Key::Str(y)) => s.str_cmp(x, y),
        _ => cmp_nodes(s, a.node(s), b.node(s)),
    }
}

/// Whether two nodes are one canonical value, part by part
pub(crate) fn identical_nodes<'s, S: Read + ?Sized>(
    s: &'s S,
    a: Node<'s, S>,
    b: Node<'s, S>,
) -> bool {
    let all = |xs: &'s [S::Child], ys: &'s [S::Child]| {
        xs.len() == ys.len()
            && xs
                .iter()
                .zip(ys)
                .all(|(x, y)| s.identical(s.child(x), s.child(y)))
    };
    match (a, b) {
        (Node::Bool(x), Node::Bool(y)) => x == y,
        (Node::Int(x), Node::Int(y)) => x == y,
        (Node::Str(x), Node::Str(y)) => x == y,
        (Node::Model(x), Node::Model(y)) => x == y,
        (Node::Set(xs), Node::Set(ys)) | (Node::Seq(xs), Node::Seq(ys)) => all(xs, ys),
        (Node::Rec(xs), Node::Rec(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(x, y)| x.0 == y.0 && s.identical(s.child(&x.1), s.child(&y.1)))
        }
        (Node::Fun(xs), Node::Fun(ys)) => {
            xs.len() == ys.len()
                && xs.iter().zip(ys).all(|(x, y)| {
                    s.identical(s.child(&x.0), s.child(&y.0))
                        && s.identical(s.child(&x.1), s.child(&y.1))
                })
        }
        _ => false,
    }
}

pub(crate) enum Collection<T> {
    Set(T),
    Graph(T),
}

/// A value proven comparable with every member of a checked collection, whose members join
/// to the collection's sort: the probe of a membership test or a function lookup
pub(crate) struct Probe<'s, S: Store + ?Sized> {
    store: &'s S,
    x: S::Ref<'s>,
}

impl<'s, S: Store + ?Sized> Probe<'s, S> {
    /// `x` as a probe of a collection `of` whose members or keys join to `members`; when `x`
    /// is not comparable with them, TLC's error naming `op` and `of` only if their top-level
    /// kinds clash (`Sorts::clash`), since TLC compares `x` with a member whatever form it
    /// holds `of` in, and a decline otherwise
    pub(crate) fn check(
        store: &'s S,
        op: &'static str,
        x: S::Ref<'s>,
        collection: Collection<S::Ref<'s>>,
    ) -> Result<Self, CheckError> {
        let of = match collection {
            Collection::Set(v) | Collection::Graph(v) => v,
        };
        if !store.owns(x) || !store.owns(of) {
            return Err(Decline::Layout("a part of another store".into()).into());
        }
        let sort = store.sort(of);
        let members = match collection {
            Collection::Set(_) => store
                .sorts()
                .elem(sort)
                .expect("a set's sort is a set sort"),
            Collection::Graph(_) => store
                .sorts()
                .fun_key(sort)
                .expect("a graph's sort is a function sort"),
        };
        let sx = store.sort(x);
        if store.sorts().join(sx, members).is_some() {
            return Ok(Probe { store, x });
        }
        let clashes = store.sorts().clash(sx, members);
        let (a, b) = (
            node_string(store, store.node(x)),
            node_string(store, store.node(of)),
        );
        if clashes {
            Err(CheckError::Tlc(OpFault::KindClash { op, a, b }))
        } else {
            Err(CheckError::Decline(Decline::Incomparable { op, a, b }))
        }
    }

    /// Where the probe is, `Ok`, or would go, `Err`, among `n` members strictly in TLC's
    /// order. Every comparison is proven, so the search meets no pair TLC fails on
    pub(crate) fn search(
        &self,
        n: usize,
        key: impl Fn(usize) -> S::Ref<'s>,
    ) -> Result<usize, usize> {
        let (mut lo, mut hi) = (0, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match cmp_proven(self.store, key(mid), self.x) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Ok(mid),
            }
        }
        Err(lo)
    }
}
