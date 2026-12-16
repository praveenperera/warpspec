//! TLC's equality and total order on canonical values
//!
//! As TLC's `compareTo`: Booleans FALSE before TRUE, integers by value, strings and model
//! values by when TLC first interned their names, sets by size then member by member, and
//! sequences, records and functions against one another as functions, by domain size, then
//! the domains key by key, then the values. An untyped model value comes before any other
//! value; a typed one (a name like `a_1`, typed by its first letter) compares only with model
//! values of its type or untyped ones. Any other pair of kinds, such as an integer and a
//! string, is an error, as in TLC. Equality follows TLC's `equals`: values of one kind are
//! compared part by part, so `{1} = {"a"}` is an error while `{1} = {"a", "b"}` is FALSE by
//! size

use std::cmp::Ordering;
use std::collections::HashSet;
use std::hash::Hash;

use super::fmt::node_string;
use super::{Node, OpFault, Store};

/// A function's graph viewed without building it: a sequence keys `1..n`, a record its field
/// names
pub enum Fcn<'s, S: Store + ?Sized + 's> {
    Seq(&'s [S::Child]),
    Rec(&'s [(S::Str, S::Child)]),
    Fun(&'s [(S::Child, S::Child)]),
}

impl<S: Store + ?Sized> Clone for Fcn<'_, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S: Store + ?Sized> Copy for Fcn<'_, S> {}

/// A key of a function's graph
pub enum Key<'s, S: Store + ?Sized + 's> {
    /// A sequence's index
    Int(i32),
    /// A record's field name
    Str(&'s S::Str),
    /// Any other function's key
    Val(S::Ref<'s>),
}

impl<S: Store + ?Sized> Clone for Key<'_, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S: Store + ?Sized> Copy for Key<'_, S> {}

impl<'s, S: Store + ?Sized> Fcn<'s, S> {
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
        match self {
            Fcn::Seq(xs) => s.child(&xs[i]),
            Fcn::Rec(fs) => s.child(&fs[i].1),
            Fcn::Fun(kv) => s.child(&kv[i].1),
        }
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

impl<'s, S: Store + ?Sized> Key<'s, S> {
    /// The key as a value
    pub fn node(self, s: &'s S) -> Node<'s, S> {
        match self {
            Key::Int(i) => Node::Int(i),
            Key::Str(x) => Node::Str(x),
            Key::Val(v) => s.node(v),
        }
    }
}

fn incomparable<'s, S: Store + ?Sized>(
    s: &'s S,
    op: &'static str,
    a: Node<'s, S>,
    b: Node<'s, S>,
) -> OpFault {
    OpFault::Incomparable {
        op,
        a: node_string(s, a),
        b: node_string(s, b),
    }
}

/// TLC's order on two values (`compareTo`), which sorts sets and decides `CHOOSE`
pub fn cmp<'s, S: Store + ?Sized>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<Ordering, OpFault> {
    if s.same(a, b) {
        return Ok(Ordering::Equal);
    }
    cmp_node(s, s.node(a), s.node(b))
}

/// [`cmp`] on two values given as nodes
pub fn cmp_node<'s, S: Store + ?Sized>(
    s: &'s S,
    a: Node<'s, S>,
    b: Node<'s, S>,
) -> Result<Ordering, OpFault> {
    use Node as N;
    match (a, b) {
        (N::Model(x), N::Model(y)) => match (s.model_type(x), s.model_type(y)) {
            (Some(p), Some(q)) if p != q => Err(incomparable(s, "compare", a, b)),
            _ => Ok(s.model_cmp(x, y)),
        },
        (N::Model(x), _) => match s.model_type(x) {
            Some(_) => Err(incomparable(s, "compare", a, b)),
            None => Ok(Ordering::Less),
        },
        (_, N::Model(y)) => match s.model_type(y) {
            Some(_) => Err(incomparable(s, "compare", a, b)),
            None => Ok(Ordering::Greater),
        },
        (N::Bool(x), N::Bool(y)) => Ok(x.cmp(&y)),
        (N::Int(x), N::Int(y)) => Ok(x.cmp(&y)),
        (N::Str(x), N::Str(y)) => Ok(s.str_cmp(x, y)),
        (N::Set(xs), N::Set(ys)) | (N::Seq(xs), N::Seq(ys)) => {
            let o = xs.len().cmp(&ys.len());
            if o.is_ne() {
                return Ok(o);
            }
            for (x, y) in xs.iter().zip(ys) {
                let o = cmp(s, s.child(x), s.child(y))?;
                if o.is_ne() {
                    return Ok(o);
                }
            }
            Ok(Ordering::Equal)
        }
        _ => match (Fcn::of(a), Fcn::of(b)) {
            (Some(f), Some(g)) => cmp_fcn(s, f, g),
            _ => Err(incomparable(s, "compare", a, b)),
        },
    }
}

/// Two functions in TLC's order: domain size, then the domains key by key, then the values
fn cmp_fcn<'s, S: Store + ?Sized>(
    s: &'s S,
    f: Fcn<'s, S>,
    g: Fcn<'s, S>,
) -> Result<Ordering, OpFault> {
    let o = f.len().cmp(&g.len());
    if o.is_ne() {
        return Ok(o);
    }
    for i in 0..f.len() {
        let o = cmp_key(s, f.key(s, i), g.key(s, i))?;
        if o.is_ne() {
            return Ok(o);
        }
    }
    for i in 0..f.len() {
        let o = cmp(s, f.val(s, i), g.val(s, i))?;
        if o.is_ne() {
            return Ok(o);
        }
    }
    Ok(Ordering::Equal)
}

/// TLC's order on two keys of functions' graphs
pub fn cmp_key<'s, S: Store + ?Sized>(
    s: &'s S,
    a: Key<'s, S>,
    b: Key<'s, S>,
) -> Result<Ordering, OpFault> {
    match (a, b) {
        (Key::Val(x), Key::Val(y)) => cmp(s, x, y),
        (Key::Int(x), Key::Int(y)) => Ok(x.cmp(&y)),
        (Key::Str(x), Key::Str(y)) => Ok(s.str_cmp(x, y)),
        _ => cmp_node(s, a.node(s), b.node(s)),
    }
}

fn eq_key<'s, S: Store + ?Sized>(s: &'s S, a: Key<'s, S>, b: Key<'s, S>) -> Result<bool, OpFault> {
    match (a, b) {
        (Key::Val(x), Key::Val(y)) => eq(s, x, y),
        (Key::Int(x), Key::Int(y)) => Ok(x == y),
        (Key::Str(x), Key::Str(y)) => Ok(x == y),
        _ => eq_node(s, a.node(s), b.node(s)),
    }
}

/// TLC's equality (`=`): TRUE or FALSE for comparable values, an error for values TLC cannot
/// compare, such as `1 = "a"`
pub fn eq<'s, S: Store + ?Sized>(s: &'s S, a: S::Ref<'s>, b: S::Ref<'s>) -> Result<bool, OpFault> {
    if s.same(a, b) {
        return Ok(true);
    }
    eq_node(s, s.node(a), s.node(b))
}

/// [`eq`] on two values given as nodes
pub fn eq_node<'s, S: Store + ?Sized>(
    s: &'s S,
    a: Node<'s, S>,
    b: Node<'s, S>,
) -> Result<bool, OpFault> {
    use Node as N;
    const OP: &str = "check equality of";
    match (a, b) {
        (N::Model(x), N::Model(y)) => match (s.model_type(x), s.model_type(y)) {
            (Some(p), Some(q)) if p != q => Err(incomparable(s, OP, a, b)),
            _ => Ok(x == y),
        },
        (N::Model(m), _) | (_, N::Model(m)) => match s.model_type(m) {
            Some(_) => Err(incomparable(s, OP, a, b)),
            None => Ok(false),
        },
        (N::Bool(x), N::Bool(y)) => Ok(x == y),
        (N::Int(x), N::Int(y)) => Ok(x == y),
        (N::Str(x), N::Str(y)) => Ok(x == y),
        (N::Set(xs), N::Set(ys)) | (N::Seq(xs), N::Seq(ys)) => {
            if xs.len() != ys.len() {
                return Ok(false);
            }
            for (x, y) in xs.iter().zip(ys) {
                if !eq(s, s.child(x), s.child(y))? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => match (Fcn::of(a), Fcn::of(b)) {
            // the domains before any value, as TLC compares two functions, so functions on
            // different domains are unequal whatever their values
            (Some(f), Some(g)) => {
                if f.len() != g.len() {
                    return Ok(false);
                }
                for i in 0..f.len() {
                    if !eq_key(s, f.key(s, i), g.key(s, i))? {
                        return Ok(false);
                    }
                }
                for i in 0..f.len() {
                    if !eq(s, f.val(s, i), g.val(s, i))? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Err(incomparable(s, OP, a, b)),
        },
    }
}

/// Whether two nodes are one canonical value, part by part
pub(super) fn identical_nodes<'s, S: Store + ?Sized>(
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

/// Runs a fallible comparison sort: stable, and stopping at the first comparison that fails.
/// A run already in order costs one comparison per neighbour pair
pub fn try_sort<T: Clone, E>(
    v: &mut [T],
    cmp: &mut impl FnMut(&T, &T) -> Result<Ordering, E>,
) -> Result<(), E> {
    let mut sorted = true;
    for w in v.windows(2) {
        if cmp(&w[0], &w[1])? == Ordering::Greater {
            sorted = false;
            break;
        }
    }
    if sorted {
        return Ok(());
    }
    let mut buf = v.to_vec();
    merge_sort(v, &mut buf, cmp)
}

fn merge_sort<T: Clone, E>(
    v: &mut [T],
    buf: &mut [T],
    cmp: &mut impl FnMut(&T, &T) -> Result<Ordering, E>,
) -> Result<(), E> {
    let n = v.len();
    if n <= 12 {
        for i in 1..n {
            let mut j = i;
            while j > 0 && cmp(&v[j - 1], &v[j])? == Ordering::Greater {
                v.swap(j - 1, j);
                j -= 1;
            }
        }
        return Ok(());
    }
    let mid = n / 2;
    merge_sort(&mut v[..mid], &mut buf[..mid], cmp)?;
    merge_sort(&mut v[mid..], &mut buf[mid..], cmp)?;
    if cmp(&v[mid - 1], &v[mid])? != Ordering::Greater {
        return Ok(());
    }
    buf[..n].clone_from_slice(v);
    let (mut i, mut j) = (0, mid);
    for slot in v.iter_mut() {
        let take_left = j == n || (i < mid && cmp(&buf[i], &buf[j])? != Ordering::Greater);
        if take_left {
            *slot = buf[i].clone();
            i += 1;
        } else {
            *slot = buf[j].clone();
            j += 1;
        }
    }
    Ok(())
}

/// Sorts a set's members in TLC's order and drops duplicates; fails as TLC does where two
/// members do not compare
pub fn sort_set<S: Store + ?Sized>(s: &S, xs: &mut Vec<S::Child>) -> Result<(), OpFault> {
    try_sort(xs, &mut |a, b| cmp(s, s.child(a), s.child(b)))?;
    // equal in TLC's order means one canonical value
    xs.dedup_by(|a, b| s.identical(s.child(a), s.child(b)));
    Ok(())
}

/// Sorts a graph by key in TLC's order, keeping pairs with one key in input order
pub fn sort_graph<S: Store + ?Sized>(
    s: &S,
    kv: &mut [(S::Child, S::Child)],
) -> Result<(), OpFault> {
    try_sort(kv, &mut |a, b| cmp(s, s.child(&a.0), s.child(&b.0)))
}

/// Where `x` is, or would go, among `n` keys sorted in TLC's order. TLC's order is not
/// transitive across kinds: an untyped model value sorts before every value and by name among
/// model values, so `{a_1, z, 1}` is sorted though `a_1` and `1` do not compare. When the
/// search meets such a pair, a key equal to `x` is still found, and only a missing one is an
/// error. TLC's result there depends on which members its binary search happens to compare:
/// `a_1 \in {a_1, a_2, z, 1, 2, 3}` is TRUE in TLC, but `1 \in {a_1, a_2, a_3, a_4, z, 1}` is an
/// error. This search does not follow that luck: both are TRUE
pub fn search<'s, S: Store + ?Sized>(
    s: &'s S,
    n: usize,
    key: impl Fn(usize) -> S::Ref<'s>,
    x: S::Ref<'s>,
) -> Result<Result<usize, usize>, OpFault> {
    let (mut lo, mut hi) = (0, n);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match cmp(s, key(mid), x) {
            Ok(Ordering::Less) => lo = mid + 1,
            Ok(Ordering::Greater) => hi = mid,
            Ok(Ordering::Equal) => return Ok(Ok(mid)),
            Err(e) => {
                return (0..n).find(|&i| s.identical(key(i), x)).map(Ok).ok_or(e);
            }
        }
    }
    Ok(Err(lo))
}

/// Whether `keys` are in the order a store keeps a set's members or a function's keys: no two
/// equal and none after a later one it compares with. Neighbours may not compare at all, as
/// `a_1` and `1` in `{a_1, z, 1} \ {z}`, so the check cannot ask that each be less than the
/// next; the order holds anyway, since where TLC's order is defined it agrees with one total
/// order, model values before all other values
pub fn in_stored_order<'s, S: Store + ?Sized>(
    s: &'s S,
    keys: impl Iterator<Item = S::Ref<'s>> + Clone,
) -> bool
where
    S::Ref<'s>: Hash + Eq,
{
    let mut seen = HashSet::new();
    let distinct = keys.clone().all(|k| seen.insert(k));
    let mut next = keys.clone();
    next.next();
    distinct
        && keys
            .zip(next)
            .all(|(x, y)| !matches!(cmp(s, x, y), Ok(Ordering::Equal | Ordering::Greater)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn try_sort_sorts_stably_and_stops_on_error() {
        let mut v: Vec<(u32, u32)> = (0..200u32).map(|i| ((i * 37) % 50, i)).collect();
        try_sort::<_, ()>(&mut v, &mut |a, b| Ok(a.0.cmp(&b.0))).unwrap();
        assert!(
            v.windows(2)
                .all(|w| w[0].0 < w[1].0 || (w[0].0 == w[1].0 && w[0].1 < w[1].1))
        );
        let mut w = vec![3, 1, 2];
        let err = try_sort(&mut w, &mut |a: &i32, b: &i32| {
            if *a == 2 || *b == 2 {
                Err(OpFault::ChooseEmpty)
            } else {
                Ok(a.cmp(b))
            }
        });
        assert_eq!(err, Err(OpFault::ChooseEmpty));
    }
}
