//! What TLC makes of comparing two canonical values, and of sorting a set of them
//!
//! As TLC's `compareTo`: Booleans FALSE before TRUE, integers by value, strings and model
//! values by when TLC first interned their names, an untyped model value before every value
//! but another model value, sets by size then member by member, and functions by domain size,
//! then the domains key by key, then the values. [`compare`] is that walk, and every
//! comparison in the compiler and the arena goes through it. Where the sorts of the two values
//! join ([`super::sort`]) the order is total, cannot fail and is the same whichever is the
//! receiver, and equality is identity of the canonical forms. Elsewhere the walk stops at the
//! first part that differs, or at TLC's error, over every pair of classes TLC may hold the two
//! in ([`Held`]). Where those disagree the answer is [`Compared::Unfixed`]

use std::cmp::Ordering;

use super::ops::held_members;
use super::{CheckError, Decline, Held, Node, OpFault, Read, Store, Told, to_tlc_string};
use crate::kind::{Clash, Top, clash};
use crate::operation::{DomainOrder, FcnKind, GraphDomain, Keys, LookupStrategy};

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

    /// The domain, as far as it tells which of TLC's classes may hold the function
    pub fn domain(self, s: &'s S) -> GraphDomain {
        let int = |i: usize| match self.key(s, i).node(s) {
            Node::Int(k) => Some(i64::from(k)),
            _ => None,
        };
        match self {
            _ if self.is_empty() => GraphDomain::Empty,
            Fcn::Seq(_) => GraphDomain::Sequence,
            Fcn::Rec(_) => GraphDomain::Fields,
            // the keys are in order, so integers fill the domain when both ends are ones
            Fcn::Fun(kv) => match (int(0), int(kv.len() - 1)) {
                (Some(lo), Some(hi)) if hi - lo == kv.len() as i64 - 1 => GraphDomain::Integers,
                _ => GraphDomain::Listed,
            },
        }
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

/// What TLC makes of comparing two values, the first the receiver
///
/// Only [`Compared::Unfixed`] gives a caller leave to refuse. The others are TLC's answer
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[must_use]
pub enum Compared {
    /// The values differ, and the first is before the second
    Less,
    /// The values are equal
    Equal,
    /// The values differ, and the first is after the second
    Greater,
    /// TLC raises an error
    Fails,
    /// TLC's answer depends on which of its classes holds a value, which a canonical value
    /// does not tell
    Unfixed,
}

impl From<Ordering> for Compared {
    fn from(o: Ordering) -> Self {
        match o {
            Ordering::Less => Compared::Less,
            Ordering::Equal => Compared::Equal,
            Ordering::Greater => Compared::Greater,
        }
    }
}

impl Compared {
    /// The answer of two walks of which TLC makes one
    fn also(self, other: Compared) -> Compared {
        let differs = |c| matches!(c, Compared::Less | Compared::Greater);
        match self == other || (differs(self) && differs(other)) {
            true => self,
            false => Compared::Unfixed,
        }
    }

    /// TLC's answer, or the error or refusal of `op` on the values the closures name
    fn answer<'s, S: Store + ?Sized>(
        self,
        s: &'s S,
        op: &'static str,
        a: S::Ref<'s>,
        b: S::Ref<'s>,
    ) -> Result<Ordering, CheckError> {
        let named = || (to_tlc_string(s, a), to_tlc_string(s, b));
        match self {
            Compared::Less => Ok(Ordering::Less),
            Compared::Equal => Ok(Ordering::Equal),
            Compared::Greater => Ok(Ordering::Greater),
            Compared::Fails => {
                let (a, b) = named();
                Err(CheckError::Tlc(OpFault::KindClash { op, a, b }))
            }
            Compared::Unfixed => {
                let (a, b) = named();
                Err(CheckError::Decline(Decline::Incomparable { op, a, b }))
            }
        }
    }
}

/// TLC's comparison of `a`, the receiver, with `b`: its `compareTo` and its `equals`, which
/// visit the same parts in the same order and fail on the same pairs. Both sort the two sets
/// they compare before anything else, so a set that has no order fails
///
/// The one owner of the rule. Values whose sorts join ([`super::sort`]) compare without an
/// error, and equality is identity of their canonical forms. Any other pair is walked as TLC
/// walks it: kinds first, then sizes, then part by part to the first that differs
pub fn compare<'s, S: Store + ?Sized>(s: &'s S, a: S::Ref<'s>, b: S::Ref<'s>) -> Compared {
    if s.same(a, b) && !s.sort(a).holds_unsorted() {
        return Compared::Equal;
    }
    if s.sorts().compatible(s.sort(a), s.sort(b)) {
        return cmp_proven(s, a, b).into();
    }
    compare_nodes(s, s.node(a), s.node(b))
}

/// The kind of a value, as TLC tells kinds apart
pub(crate) fn top<'s, S: Read + ?Sized>(s: &'s S, v: Node<'s, S>) -> Top {
    match v {
        Node::Bool(_) => Top::Bool,
        Node::Int(_) => Top::Int,
        Node::Str(_) => Top::Str,
        Node::Model(m) => Top::Model(s.model_type(m)),
        Node::Set(_) | Node::Unsorted(_) | Node::Unlisted(_) => Top::Set,
        Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => Top::Fcn,
    }
}

fn compare_nodes<'s, S: Store + ?Sized>(s: &'s S, a: Node<'s, S>, b: Node<'s, S>) -> Compared {
    match clash(top(s, a), top(s, b)) {
        Some(Clash::Error) => return Compared::Fails,
        // an untyped model value is before every value of another kind
        Some(Clash::Unequal) => return cmp_nodes(s, a, b).into(),
        None => {}
    }
    if matches!(a, Node::Unsorted(_)) || matches!(b, Node::Unsorted(_)) {
        return Compared::Fails;
    }
    if matches!(a, Node::Unlisted(_)) || matches!(b, Node::Unlisted(_)) {
        // TLC may compare the sets two of them are made of, and lists one to compare it with a
        // set of any other form
        return match s.held().unlisted {
            true => Compared::Unfixed,
            false => Compared::Fails,
        };
    }
    if let (Node::Set(xs), Node::Set(ys)) = (a, b) {
        return compare_sets(s, xs, ys);
    }
    match (Fcn::of(a), Fcn::of(b)) {
        (Some(f), Some(g)) => compare_fcns(s, f, g),
        _ => cmp_nodes(s, a, b).into(),
    }
}

/// Two sets by size, then member by member, which for two that TLC has not listed must also be
/// what comparing the sets they are made of gives
fn compare_sets<S: Store + ?Sized>(s: &S, xs: &[S::Child], ys: &[S::Child]) -> Compared {
    let listed = parts(xs.len(), ys.len(), |i| {
        compare(s, s.child(&xs[i]), s.child(&ys[i]))
    });
    if !s.held().unlisted || xs.is_empty() || ys.is_empty() {
        return listed;
    }
    let (Some(x), Some(y)) = (Made::of(s, xs), Made::of(s, ys)) else {
        return listed;
    };
    x.against(s, &y).into_iter().fold(listed, Compared::also)
}

/// The sets TLC may hold in place of the members of one it has not listed
enum Made<'s, S: Store + ?Sized> {
    /// The set of every subset of these values
    Power(Vec<S::Child>),
    /// Every function with the keys of this one and, at each, a value of its set
    Product(Fcn<'s, S>, Vec<Vec<S::Child>>),
}

impl<'s, S: Store + ?Sized> Made<'s, S> {
    /// What `xs` are all of, if anything
    fn of(s: &'s S, xs: &'s [S::Child]) -> Option<Self> {
        let first = s.node(s.child(xs.first()?));
        let Some(f) = Fcn::of(first) else {
            let mut all = Vec::new();
            for x in xs {
                let Node::Set(part) = s.node(s.child(x)) else {
                    return None;
                };
                all.extend_from_slice(part);
            }
            let base = listed(s, &all);
            let subsets = 1usize.checked_shl(u32::try_from(base.len()).ok()?)?;
            return (subsets == xs.len()).then_some(Made::Power(base));
        };
        let graphs = xs
            .iter()
            .map(|x| Fcn::of(s.node(s.child(x))).filter(|g| same_keys(s, f, *g)))
            .collect::<Option<Vec<_>>>()?;
        let at = |i| {
            listed(
                s,
                &graphs
                    .iter()
                    .map(|g| g.val_child(i).clone())
                    .collect::<Vec<_>>(),
            )
        };
        let sets: Vec<_> = (0..f.len()).map(at).collect();
        let size = sets
            .iter()
            .try_fold(1usize, |n, set| n.checked_mul(set.len()))?;
        (size == xs.len()).then_some(Made::Product(f, sets))
    }

    /// Whether this may be `[D -> R]`, which has the one set `R` at every key
    fn has_one_range(&self, s: &'s S) -> bool {
        match self {
            Made::Power(_) => false,
            Made::Product(_, sets) => sets.windows(2).all(|two| {
                let (a, b) = (&two[0], &two[1]);
                a.len() == b.len()
                    && a.iter()
                        .zip(b)
                        .all(|(x, y)| s.identical(s.child(x), s.child(y)))
            }),
        }
    }

    /// What TLC makes of the two in each pair of its classes that may hold them
    fn against(&self, s: &'s S, other: &Self) -> Vec<Compared> {
        match (self, other) {
            (Made::Power(xs), Made::Power(ys)) => vec![compare_sets(s, xs, ys)],
            (Made::Product(f, xs), Made::Product(g, ys)) => {
                let sets = |i: usize| compare_sets(s, &xs[i], &ys[i]);
                let mut all = Vec::new();
                match (*f, *g) {
                    (Fcn::Seq(_), Fcn::Seq(_)) => all.push(parts(xs.len(), ys.len(), sets)),
                    // `SetOfRcdsValue` takes each name with its set
                    (Fcn::Rec(fs), Fcn::Rec(gs)) => {
                        all.push(parts(fs.len(), gs.len(), |i| {
                            match s.str_cmp(&fs[i].0, &gs[i].0) {
                                Ordering::Equal => sets(i),
                                other => other.into(),
                            }
                        }))
                    }
                    _ => {}
                }
                if self.has_one_range(s) && other.has_one_range(s) {
                    all.push(match (compare_domains(s, *f, *g), f.is_empty()) {
                        (Compared::Equal, false) => sets(0),
                        (domains, _) => domains,
                    });
                }
                all
            }
            (Made::Power(_), Made::Product(..)) | (Made::Product(..), Made::Power(_)) => Vec::new(),
        }
    }
}

/// Whether two functions have the same keys
fn same_keys<'s, S: Store + ?Sized>(s: &'s S, f: Fcn<'s, S>, g: Fcn<'s, S>) -> bool {
    f.len() == g.len()
        && (0..f.len())
            .all(|i| cmp_nodes(s, f.key(s, i).node(s), g.key(s, i).node(s)) == Ordering::Equal)
}

/// The domains of two functions as the sets they are
fn compare_domains<'s, S: Store + ?Sized>(s: &'s S, f: Fcn<'s, S>, g: Fcn<'s, S>) -> Compared {
    if let (Fcn::Fun(f), Fcn::Fun(g)) = (f, g) {
        let keys = |kv: &[(S::Child, S::Child)]| kv.iter().map(|(k, _)| k.clone()).collect();
        let (f, g): (Vec<_>, Vec<_>) = (keys(f), keys(g));
        return compare_sets(s, &f, &g);
    }
    parts(f.len(), g.len(), |i| {
        compare_nodes(s, f.key(s, i).node(s), g.key(s, i).node(s))
    })
}

/// Two collections by size, then part by part to the first two that are not equal
fn parts(n: usize, m: usize, part: impl Fn(usize) -> Compared) -> Compared {
    match n.cmp(&m) {
        Ordering::Equal => (0..n)
            .map(part)
            .find(|c| *c != Compared::Equal)
            .unwrap_or(Compared::Equal),
        other => other.into(),
    }
}

/// Two functions, over every pair of classes TLC may hold them in
fn compare_fcns<'s, S: Store + ?Sized>(s: &'s S, f: Fcn<'s, S>, g: Fcn<'s, S>) -> Compared {
    let (fd, gd) = (f.domain(s), g.domain(s));
    let graphs = compare_graphs(s, (f, fd), (g, gd));
    let mut refused = kinds(s, fd)
        .flat_map(|receiver| kinds(s, gd).map(move |arg| receiver.refuses_function(arg, gd)));
    let any = refused.clone().any(|r| r);
    match () {
        _ if refused.all(|r| r) => Compared::Fails,
        // one class of the receiver fails, which is TLC's answer only where the others do too
        _ if any && graphs != Compared::Fails => Compared::Unfixed,
        _ => graphs,
    }
}

/// The classes TLC may hold a function with this domain in, by what the store knows
fn kinds<S: Store + ?Sized>(s: &S, domain: GraphDomain) -> impl Iterator<Item = FcnKind> + Clone {
    let held = s.held();
    domain
        .kinds()
        .iter()
        .copied()
        .filter(move |kind| held.admits(*kind, domain))
}

/// Two functions by size, then key by key, then value by value
fn compare_graphs<'s, S: Store + ?Sized>(
    s: &'s S,
    (f, fd): (Fcn<'s, S>, GraphDomain),
    (g, gd): (Fcn<'s, S>, GraphDomain),
) -> Compared {
    let keys = parts(f.len(), g.len(), |i| {
        match (f.key(s, i), g.key(s, i)) {
            (Key::Val(x), Key::Val(y)) if s.same(x, y) => Compared::Equal,
            (x, y) => {
                let (x, y) = (x.node(s), y.node(s));
                match compare_nodes(s, x, y) {
                    // TLC takes only an integer against a function on an interval, so even an
                    // untyped model value fails there
                    differs @ (Compared::Less | Compared::Greater) => {
                        let on = match (top(s, x), top(s, y)) {
                            (Top::Int, Top::Int) => return differs,
                            (Top::Int, _) => fd,
                            (_, Top::Int) => gd,
                            _ => return differs,
                        };
                        let (mut interval, mut listed) = (false, false);
                        for kind in kinds(s, on) {
                            match kind.on_interval() {
                                true => interval = true,
                                false => listed = true,
                            }
                        }
                        match (interval, listed) {
                            (false, _) => differs,
                            (true, false) => Compared::Fails,
                            (true, true) => Compared::Unfixed,
                        }
                    }
                    other => other,
                }
            }
        }
    });
    match keys {
        Compared::Equal => parts(f.len(), g.len(), |i| compare(s, f.val(s, i), g.val(s, i))),
        other => other,
    }
}

fn owned<'s, S: Store + ?Sized>(s: &'s S, xs: &[S::Ref<'s>]) -> Result<(), Decline> {
    match xs.iter().all(|x| s.owns(*x)) {
        true => Ok(()),
        false => Err(Decline::Layout("a part of another store".into())),
    }
}

/// TLC's order on `a` and `b` (`compareTo`), which sorts sets and decides `CHOOSE`, or the
/// error TLC raises. Declined only where the answer depends on how TLC holds a value
pub fn cmp<'s, S: Store + ?Sized>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<Ordering, CheckError> {
    owned(s, &[a, b])?;
    compare(s, a, b).answer(s, "compare", a, b)
}

/// TLC's equality (`=`) on `a` and `b`, or the error TLC raises, such as for `1 = "a"`.
/// Declined only where the answer depends on how TLC holds a value
pub fn eq<'s, S: Store + ?Sized>(
    s: &'s S,
    a: S::Ref<'s>,
    b: S::Ref<'s>,
) -> Result<bool, CheckError> {
    owned(s, &[a, b])?;
    Ok(compare(s, a, b)
        .answer(s, "check equality of", a, b)?
        .is_eq())
}

/// What TLC makes of putting values into a set
#[derive(Clone, Debug, PartialEq, Eq)]
#[must_use]
pub(crate) enum Sorting<T> {
    /// The values once each, in TLC's order
    Sorted(Vec<T>),
    /// TLC raises an error
    Fails,
    /// The values do not tell
    Unfixed,
}

/// `ValueVec.sort` on values in the order TLC holds them: a binary insertion sort in which
/// the value inserted is the receiver, and one equal to a value already there is dropped. TLC
/// orders a set by its members, listing first one it has not listed
pub(crate) fn sort<S: Store + ?Sized>(s: &S, held: &[S::Child]) -> Sorting<S::Child> {
    let listing = Held {
        unlisted: false,
        ..s.held()
    };
    let s = &Told::new(s, listing);
    let mut out: Vec<S::Child> = Vec::with_capacity(held.len());
    for x in held {
        let place = in_halves(out.len(), |i| compare(s, s.child(x), s.child(&out[i])));
        match place {
            Ok(Place::Equal(_)) => {}
            Ok(Place::Before(i)) => out.insert(i, x.clone()),
            Err(Stuck::Fails) => return Sorting::Fails,
            Err(Stuck::Unfixed) if never_sorts(s, held) => return Sorting::Fails,
            Err(Stuck::Unfixed) => return Sorting::Unfixed,
        }
    }
    Sorting::Sorted(out)
}

/// Whether TLC fails to sort `xs` whatever order it holds them in
///
/// The order here agrees with every comparison TLC answers, so a sort that finishes leaves the
/// values in it. `ValueVec.sort` inserts each value between two it compared it with, so every
/// two neighbours of a finished sort were compared with each other. A pair of neighbours that
/// fails whichever is the receiver therefore fails every sort
fn never_sorts<S: Store + ?Sized>(s: &S, xs: &[S::Child]) -> bool {
    let xs = listed(s, xs);
    xs.iter().zip(xs.iter().skip(1)).any(|(x, y)| {
        let (x, y) = (s.child(x), s.child(y));
        compare(s, x, y) == Compared::Fails && compare(s, y, x) == Compared::Fails
    })
}

/// The values of `xs` once each, in this module's order
pub(crate) fn listed<S: Store + ?Sized>(s: &S, xs: &[S::Child]) -> Vec<S::Child> {
    let mut xs = xs.to_vec();
    xs.sort_by(|a, b| cmp_proven(s, s.child(a), s.child(b)));
    xs.dedup_by(|a, b| s.identical(s.child(a), s.child(b)));
    xs
}

/// What TLC makes of comparing each of `xs` with every one before it, in an order that is not
/// known. An error that either receiver of a pair meets is met in every order
pub(crate) fn every_two<S: Store + ?Sized>(s: &S, xs: &[S::Child]) -> Sorting<S::Child> {
    let xs = listed(s, xs);
    let mut unfixed = false;
    for (i, x) in xs.iter().enumerate() {
        for y in &xs[..i] {
            let (x, y) = (s.child(x), s.child(y));
            if s.sorts().compatible(s.sort(x), s.sort(y)) {
                continue;
            }
            match (compare(s, x, y), compare(s, y, x)) {
                (Compared::Fails, Compared::Fails) => return Sorting::Fails,
                (Compared::Fails | Compared::Unfixed, _)
                | (_, Compared::Fails | Compared::Unfixed) => unfixed = true,
                _ => {}
            }
        }
    }
    match unfixed {
        true => Sorting::Unfixed,
        false => Sorting::Sorted(xs),
    }
}

/// Whether no two values of `f` are equal, as `Functions!IsInjective` finds out
///
/// It compares each value of a tuple or a function on an interval with those after it, in the
/// order of the keys, up to the first two that are equal. So it does the values of a record or a
/// listed function, whose keys TLC may hold out of order, except that it first sorts those of a
/// listed function on `1..n`
pub(crate) fn injective<'s, S: Store + ?Sized>(s: &'s S, f: Fcn<'s, S>) -> Result<bool, Stuck> {
    let domain = f.domain(s);
    let mut answers = kinds(s, domain).map(|kind| match kind.on_interval() {
        true => differ_in_key_order(s, f),
        false if domain == GraphDomain::Sequence => differ_sorted(s, f),
        false if s.held().disordered => differ_in_any_order(s, f),
        false => differ_in_key_order(s, f),
    });
    let first = answers.next().unwrap_or(Ok(true));
    match answers.all(|other| other == first) {
        true => first,
        false => Err(Stuck::Unfixed),
    }
}

fn differ_in_key_order<'s, S: Store + ?Sized>(s: &'s S, f: Fcn<'s, S>) -> Result<bool, Stuck> {
    for i in 0..f.len() {
        for j in i + 1..f.len() {
            match compare(s, f.val(s, i), f.val(s, j)) {
                Compared::Less | Compared::Greater => {}
                Compared::Equal => return Ok(false),
                Compared::Fails => return Err(Stuck::Fails),
                Compared::Unfixed => return Err(Stuck::Unfixed),
            }
        }
    }
    Ok(true)
}

/// [`injective`] where the order of the values is not known
fn differ_in_any_order<'s, S: Store + ?Sized>(s: &'s S, f: Fcn<'s, S>) -> Result<bool, Stuck> {
    let values = values_of(f);
    let differ = listed(s, &values).len() == values.len();
    match every_two(s, &values) {
        Sorting::Sorted(_) => Ok(differ),
        Sorting::Fails if differ => Err(Stuck::Fails),
        Sorting::Fails | Sorting::Unfixed => Err(Stuck::Unfixed),
    }
}

/// [`injective`] where TLC sorts the values first. Java's sort, like `ValueVec.sort`, compares
/// every two that end up as neighbours
fn differ_sorted<'s, S: Store + ?Sized>(s: &'s S, f: Fcn<'s, S>) -> Result<bool, Stuck> {
    let values = values_of(f);
    match every_two(s, &values) {
        Sorting::Sorted(once) => Ok(once.len() == values.len()),
        Sorting::Fails | Sorting::Unfixed if never_sorts(s, &values) => Err(Stuck::Fails),
        Sorting::Fails | Sorting::Unfixed => Err(Stuck::Unfixed),
    }
}

fn values_of<S: Read + ?Sized>(f: Fcn<'_, S>) -> Vec<S::Child> {
    (0..f.len()).map(|i| f.val_child(i).clone()).collect()
}

/// Why a search ends without an answer
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stuck {
    /// TLC raises an error
    Fails,
    /// The values do not tell
    Unfixed,
}

/// Where a value is among sorted ones, or would be
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    Equal(usize),
    Before(usize),
}

/// A search in halves, `low` and `high` as `ValueVec` keeps them
fn in_halves(n: usize, part: impl Fn(usize) -> Compared) -> Result<Place, Stuck> {
    let (mut lo, mut hi) = (0, n);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match part(mid) {
            Compared::Less => hi = mid,
            Compared::Greater => lo = mid + 1,
            Compared::Equal => return Ok(Place::Equal(mid)),
            Compared::Fails => return Err(Stuck::Fails),
            Compared::Unfixed => return Err(Stuck::Unfixed),
        }
    }
    Ok(Place::Before(lo))
}

/// What TLC's search for a value finds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub(crate) enum Found {
    At(usize),
    Absent,
    Fails,
    Unfixed,
}

impl Found {
    /// The answer of two searches of which TLC makes one
    fn either(self, other: Found) -> Found {
        if self == other { self } else { Found::Unfixed }
    }

    /// The position found, or the error or refusal of `op` on the probe and its collection
    fn answer<'s, S: Store + ?Sized>(
        self,
        s: &'s S,
        op: &'static str,
        x: S::Ref<'s>,
        of: S::Ref<'s>,
    ) -> Result<Option<usize>, CheckError> {
        let compared = match self {
            Found::At(i) => return Ok(Some(i)),
            Found::Absent => return Ok(None),
            Found::Fails => Compared::Fails,
            Found::Unfixed => Compared::Unfixed,
        };
        compared.answer(s, op, x, of).map(|_| None)
    }
}

/// Which keys of `g` the function `f` lacks, each of them in turn asked about the keys of `f`
pub(crate) fn lacked<'s, S: Store + ?Sized>(
    s: &'s S,
    f: &'s [S::Child],
    g: &'s [S::Child],
) -> Result<Vec<usize>, CheckError> {
    let op = "check equality of";
    let found = |k: S::Ref<'s>| in_some_order(f.len(), |i| compare(s, k, s.child(&f[i])));
    let (mut lacked, mut unfixed) = (Vec::new(), None);
    for (i, k) in g.iter().map(|k| s.child(k)).enumerate() {
        match found(k) {
            Found::At(_) => {}
            Found::Absent => lacked.push(i),
            // TLC reaches this key whatever it makes of the others
            Found::Fails => {
                let clash = |x: &&'s S::Child| compare(s, k, s.child(x)) == Compared::Fails;
                let with = f.iter().find(clash).map_or(k, |x| s.child(x));
                return Err(Compared::Fails
                    .answer(s, op, k, with)
                    .expect_err("a failure"));
            }
            Found::Unfixed => unfixed = Some(k),
        }
    }
    match (unfixed, f.first()) {
        (Some(k), Some(x)) => Err(Compared::Unfixed
            .answer(s, op, k, s.child(x))
            .expect_err("a refusal")),
        (None, _) | (_, None) => Ok(lacked),
    }
}

/// A search from the first of `n` values, in an order that is not known
fn in_some_order(n: usize, part: impl Fn(usize) -> Compared) -> Found {
    let (mut at, mut failed, mut unfixed) = (None, false, false);
    for i in 0..n {
        match part(i) {
            Compared::Equal => at = Some(i),
            Compared::Less | Compared::Greater => {}
            Compared::Fails => failed = true,
            Compared::Unfixed => unfixed = true,
        }
    }
    match at {
        // the search ends at the value it finds, which a failing one may come before
        Some(i) if !failed && !unfixed => Found::At(i),
        None if failed => Found::Fails,
        None if !unfixed => Found::Absent,
        Some(_) | None => Found::Unfixed,
    }
}

impl From<Result<Place, Stuck>> for Found {
    fn from(place: Result<Place, Stuck>) -> Self {
        match place {
            Ok(Place::Equal(i)) => Found::At(i),
            Ok(Place::Before(_)) => Found::Absent,
            Err(Stuck::Fails) => Found::Fails,
            Err(Stuck::Unfixed) => Found::Unfixed,
        }
    }
}

/// A search from the first of `n` values to the one found
fn from_the_start(n: usize, part: impl Fn(usize) -> Compared) -> Found {
    for i in 0..n {
        match part(i) {
            Compared::Equal => return Found::At(i),
            Compared::Less | Compared::Greater => {}
            Compared::Fails => return Found::Fails,
            Compared::Unfixed => return Found::Unfixed,
        }
    }
    Found::Absent
}

/// Whether `x` is a member of the set enumeration `set`
///
/// TLC searches a sorted one in halves with `x` as the receiver, and one still as written from
/// its start with each member as the receiver. Which of the two it holds for a set it can sort
/// is the set's history, so they have to agree
pub(crate) fn member<'s, S: Store + ?Sized>(
    s: &'s S,
    x: S::Ref<'s>,
    set: S::Ref<'s>,
) -> Result<bool, CheckError> {
    owned(s, &[x, set])?;
    let xs = held_members(s, set, "\\in")?;
    let at = |i: usize| s.child(&xs[i]);
    let elem = s
        .sorts()
        .elem(s.sort(set))
        .expect("a set's sort is a set sort");
    let found = if s.sorts().compatible(s.sort(x), elem) {
        in_halves(xs.len(), |i| cmp_proven(s, x, at(i)).into()).into()
    } else if let Node::Unsorted(_) = s.node(set) {
        from_the_start(xs.len(), |i| compare(s, at(i), x))
    } else {
        Found::from(in_halves(xs.len(), |i| compare(s, x, at(i))))
            .either(in_some_order(xs.len(), |i| compare(s, at(i), x)))
    };
    let found = found.answer(s, "test membership of", x, set)?;
    Ok(found.is_some())
}

/// The position of `x` among the keys of `f`, a function that is neither a sequence nor a
/// record and has the graph `kv`. TLC makes each key the receiver, and searches a long sorted
/// domain in halves
pub(crate) fn key_of<'s, S: Store + ?Sized>(
    s: &'s S,
    op: &'static str,
    x: S::Ref<'s>,
    f: S::Ref<'s>,
    kv: &'s [(S::Child, S::Child)],
) -> Result<Option<usize>, CheckError> {
    owned(s, &[x, f])?;
    let at = |i: usize| s.child(&kv[i].0);
    let keys = s
        .sorts()
        .fun_key(s.sort(f))
        .expect("a graph's sort is a function sort");
    let found = if s.sorts().compatible(s.sort(x), keys) {
        in_halves(kv.len(), |i| cmp_proven(s, x, at(i)).into()).into()
    } else {
        let linear = in_some_order(kv.len(), |i| compare(s, at(i), x));
        match LookupStrategy::of(kv.len(), DomainOrder::Normalized) {
            LookupStrategy::Linear => linear,
            LookupStrategy::Binary => {
                linear.either(keys_in_halves(kv.len(), |i| compare(s, at(i), x)))
            }
        }
    };
    found.answer(s, op, x, f)
}

/// `Arrays.binarySearch` over sorted keys, each the receiver
fn keys_in_halves(n: usize, part: impl Fn(usize) -> Compared) -> Found {
    struct Receivers<F>(F);
    impl<F: Fn(usize) -> Compared> Keys for Receivers<F> {
        type Error = Found;

        fn visit(&mut self) -> Result<(), Found> {
            Ok(())
        }

        fn equals(&mut self, i: usize) -> Result<bool, Found> {
            self.compare(i).map(Ordering::is_eq)
        }

        fn compare(&mut self, i: usize) -> Result<Ordering, Found> {
            match (self.0)(i) {
                Compared::Less => Ok(Ordering::Less),
                Compared::Equal => Ok(Ordering::Equal),
                Compared::Greater => Ok(Ordering::Greater),
                Compared::Fails => Err(Found::Fails),
                Compared::Unfixed => Err(Found::Unfixed),
            }
        }
    }
    match LookupStrategy::Binary.find(n, &mut Receivers(part)) {
        Ok(Some(i)) => Found::At(i),
        Ok(None) => Found::Absent,
        Err(found) => found,
    }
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
        Node::Set(_) | Node::Unsorted(_) | Node::Unlisted(_) => 4,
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
        (N::Set(xs) | N::Unsorted(xs), N::Set(ys) | N::Unsorted(ys)) => {
            xs.len().cmp(&ys.len()).then_with(|| {
                xs.iter()
                    .zip(ys)
                    .map(|(x, y)| cmp_proven(s, s.child(x), s.child(y)))
                    .find(|o| o.is_ne())
                    .unwrap_or(Ordering::Equal)
            })
        }
        (N::Unlisted(x), N::Unlisted(y)) => cmp_proven(s, s.child(x), s.child(y)),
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
        (Node::Set(xs), Node::Set(ys))
        | (Node::Unsorted(xs), Node::Unsorted(ys))
        | (Node::Seq(xs), Node::Seq(ys)) => all(xs, ys),
        (Node::Unlisted(x), Node::Unlisted(y)) => s.identical(s.child(x), s.child(y)),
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
