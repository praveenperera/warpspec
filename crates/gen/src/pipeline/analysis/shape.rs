//! What the values of an expression may look like, as [`Shape`]s over canonical values
//!
//! Shapes live in one arena ([`Shapes`]) that interns them, so two equal shapes have one
//! [`ShapeId`] and code compares and hashes ids, never trees. Every operator here
//! over-approximates: where its operands' shapes hold the operands, the shape it gives holds
//! the result. What that says of a run depends on where the first shapes came from, so an
//! arena and its ids carry a [`Claim`] and an id of one claim is no operand of the other:
//!
//! - [`Guessed`] shapes start from an abstract run whose growing ranges may be cut short
//!   ([`Shapes::cover`]). They choose the state layout and nothing else. A wrong one makes a
//!   store stop the run, or wastes bits
//! - [`Proven`] shapes start from the layout, which every store checks its value against, so
//!   they hold of every run. Only they may fold a test, size a register or prove an operation
//!   total
//!
//! A shape is a set of canonical values and says nothing of the form TLC holds one in, such as
//! whether a function's domain is listed or an interval

mod ops;
mod orbit;

use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;
use std::hash::Hash;
use std::marker::PhantomData;
use std::rc::Rc;

use warpspec_value::canon::{CanonValue, CheckedSet, Node, OpError, Tree, ops as canon};

use crate::pipeline::specialize::sorts;
use crate::pipeline::types::{Bounds, Sort};

/// Most members a universe a layout lists may have
pub(crate) const MAX_SET_BITS: usize = 4096;

/// The largest size a growing set or sequence is moved out to: a larger integer the model names
/// is more likely a value than a size, and room for that many members makes a state too wide
const STEP_SIZE: u32 = 256;

/// Most keys a map's register tells the presence of
const MAX_MAP_KEYS: usize = 64;

/// Most bits of one packed leaf
const LEAF_BITS: usize = 64;

/// Most record rows a shape keeps apart
const MAX_ROWS: usize = 64;

/// How a layout holds functions on several domains
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Maps {
    /// As the keys present and a value slot for each key any of them has
    Stored,
    /// As values of no common form. A set's members are held so, since the registers keep them
    /// in TLC's order and two such functions have none there, and so is any value under a
    /// SYMMETRY, whose permutations rename keys, or on a GPU
    Interned,
}

/// Whether joining integer spans drops a finite side when the other side is open
#[derive(Clone, Copy, PartialEq, Eq)]
enum JoinMode {
    Standard,
    KeepFinite,
}

/// What the shapes of an arena may be relied on for
pub(crate) trait Claim: Copy + Ord + Hash + fmt::Debug {
    /// The integers a TLC register is taken to hold, none where it may hold any value
    const REGISTER: Option<Span>;
}

/// Shapes a run may leave, fit only to choose a layout
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Guessed {}

/// Shapes every value of every run belongs to
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Proven {}

impl Claim for Guessed {
    const REGISTER: Option<Span> = Some(Span::OPEN);
}

impl Claim for Proven {
    const REGISTER: Option<Span> = None;
}

/// The place of a shape in its arena, whose claim it carries
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct ShapeId<C = Guessed>(u32, PhantomData<C>);

/// A shape a layout may be chosen from
pub(crate) type GuessedShape = ShapeId<Guessed>;

/// A shape that holds every value its expression takes in any run
pub(crate) type ProvenShape = ShapeId<Proven>;

/// The arena of the shapes that hold of every run
pub(crate) type ProvenShapes<'t> = Shapes<'t, Proven>;

/// An integer range, each side none where nothing bounds it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Span {
    pub lo: Option<i64>,
    pub hi: Option<i64>,
}

impl Span {
    pub const OPEN: Span = Span { lo: None, hi: None };

    pub fn new(lo: i64, hi: i64) -> Self {
        Span {
            lo: Some(lo),
            hi: Some(hi),
        }
    }

    /// This range within the values TLC's integers have, a side past them left open
    fn admitted(self) -> Self {
        let kept = |x: Option<i64>| x.filter(|&x| i32::try_from(x).is_ok());
        Span {
            lo: kept(self.lo),
            hi: kept(self.hi),
        }
    }

    fn join(self, o: Span) -> Span {
        Span {
            lo: self.lo.zip(o.lo).map(|(a, b)| a.min(b)),
            hi: self.hi.zip(o.hi).map(|(a, b)| a.max(b)),
        }
    }

    /// Joins both spans while preserving finite endpoints when one side is open, so pre-widen
    /// observed bounds are not erased by an open round
    fn cover(self, o: Span) -> Span {
        Span {
            lo: match (self.lo, o.lo) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
            hi: match (self.hi, o.hi) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (a, b) => a.or(b),
            },
        }
    }

    pub fn meet(self, o: Span) -> Option<Span> {
        let lo = match (self.lo, o.lo) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        };
        let hi = match (self.hi, o.hi) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        match (lo, hi) {
            (Some(l), Some(h)) if l > h => None,
            _ => Some(Span { lo, hi }),
        }
    }
}

/// The fields of one form of record, in lexical name order
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Row<C = Guessed>(pub Rc<[(Rc<str>, ShapeId<C>)]>);

impl<C: Claim> Row<C> {
    pub fn field(&self, name: &str) -> Option<ShapeId<C>> {
        self.0.iter().find(|(n, _)| &**n == name).map(|(_, s)| *s)
    }

    fn same_names(&self, o: &Row<C>) -> bool {
        self.0.len() == o.0.len() && self.0.iter().zip(o.0.iter()).all(|((a, _), (b, _))| a == b)
    }
}

/// What the values of one expression may look like
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Shape<C = Guessed> {
    /// No value
    Bottom,
    /// This value
    Value(CanonValue),
    /// A finite list, including mixtures of model values and other values
    Atoms(Rc<[CanonValue]>),
    Int(Span),
    /// Sets of members of `elem`, at most `card` where that is known
    Set {
        elem: ShapeId<C>,
        card: Option<u32>,
    },
    /// Sequences of several lengths
    Seq {
        elem: ShapeId<C>,
        len: Option<u32>,
    },
    /// Sequences of one length
    Tuple(Rc<[ShapeId<C>]>),
    /// Records of any of these forms
    Records(Rc<[Row<C>]>),
    /// Functions on exactly these keys, in TLC's order
    Fun {
        keys: Rc<[CanonValue]>,
        range: ShapeId<C>,
    },
    /// Functions, sequences and records on any of these keys
    Map {
        keys: Rc<[CanonValue]>,
        range: ShapeId<C>,
    },
    /// Values with no common form
    Dynamic,
}

/// Values read as functions
pub(crate) struct Graph<C = Guessed> {
    pub keys: Vec<CanonValue>,
    pub range: ShapeId<C>,
    /// Whether every one has all of the keys
    pub exact: bool,
}

/// `keys` with those of `more` it lacks
pub(crate) fn joined(mut keys: Vec<CanonValue>, more: &[CanonValue]) -> Vec<CanonValue> {
    let held: HashSet<CanonValue> = keys.iter().cloned().collect();
    keys.extend(more.iter().filter(|k| !held.contains(k)).cloned());
    keys
}

/// Every shape one inference made
pub(crate) struct Shapes<'t, C = Guessed> {
    pub(super) symbols: bool,
    pub tree: &'t Tree,
    all: Vec<Shape<C>>,
    ids: HashMap<Shape<C>, ShapeId<C>>,
    opened: HashMap<ShapeId<C>, ShapeId<C>>,
    joined: HashMap<(ShapeId<C>, ShapeId<C>), ShapeId<C>>,
}

impl<'t, C: Claim> Shapes<'t, C> {
    /// The same shapes over an equal `tree` borrowed for longer
    pub fn over(self, tree: &Tree) -> Shapes<'_, C> {
        Shapes {
            tree,
            symbols: self.symbols,
            all: self.all,
            ids: self.ids,
            opened: self.opened,
            joined: self.joined,
        }
    }

    pub const BOTTOM: ShapeId<C> = ShapeId(0, PhantomData);
    pub const DYNAMIC: ShapeId<C> = ShapeId(1, PhantomData);

    pub fn new(tree: &'t Tree) -> Self {
        let mut s = Shapes {
            tree,
            symbols: false,
            all: Vec::new(),
            ids: HashMap::new(),
            opened: HashMap::new(),
            joined: HashMap::new(),
        };
        s.add(Shape::Bottom);
        s.add(Shape::Dynamic);
        s
    }

    pub fn add(&mut self, shape: Shape<C>) -> ShapeId<C> {
        if let Some(id) = self.ids.get(&shape) {
            return *id;
        }
        // an arena past `u32` ids would hold more shapes than a compilation has memory for
        let id = ShapeId(
            u32::try_from(self.all.len()).unwrap_or(Self::DYNAMIC.0),
            PhantomData,
        );
        self.all.push(shape.clone());
        self.ids.insert(shape, id);
        id
    }

    pub fn get(&self, id: ShapeId<C>) -> &Shape<C> {
        &self.all[id.0 as usize]
    }

    pub fn value(&mut self, v: CanonValue) -> ShapeId<C> {
        self.add(Shape::Value(v))
    }

    pub fn bool(&mut self, b: bool) -> ShapeId<C> {
        let v = self.tree.bool(b);
        self.value(v)
    }

    pub fn booleans(&mut self) -> ShapeId<C> {
        let both = [self.tree.bool(false), self.tree.bool(true)];
        self.add(Shape::Atoms(both.into()))
    }

    pub fn int(&mut self, span: Span) -> ShapeId<C> {
        let span = span.admitted();
        match (span.lo, span.hi) {
            (Some(l), Some(h)) if l > h => Self::BOTTOM,
            (Some(l), Some(h)) if l == h => match i32::try_from(l) {
                Ok(i) => {
                    let v = self.tree.int(i);
                    self.value(v)
                }
                Err(_) => self.add(Shape::Int(Span::OPEN)),
            },
            _ => self.add(Shape::Int(span)),
        }
    }

    pub fn set(&mut self, elem: ShapeId<C>, card: Option<u32>) -> ShapeId<C> {
        self.add(Shape::Set { elem, card })
    }

    pub fn known(&self, id: ShapeId<C>) -> Option<&CanonValue> {
        match self.get(id) {
            Shape::Value(v) => Some(v),
            _ => None,
        }
    }

    /// The most members a set of shape `id` has, where its shape bounds them
    pub fn most(&mut self, id: ShapeId<C>) -> Option<u32> {
        let id = self.open(id);
        match *self.get(id) {
            Shape::Set { elem, card } => {
                let listed = self.count(elem).and_then(|n| u32::try_from(n).ok());
                match (card, listed) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                }
            }
            Shape::Bottom => Some(0),
            _ => None,
        }
    }

    /// The Boolean every value of `id` is, if one
    pub fn truth(&self, id: ShapeId<C>) -> Option<bool> {
        match self.known(id)?.node() {
            Node::Bool(b) => Some(b),
            _ => None,
        }
    }

    /// Whether `id` may take a Boolean value
    pub fn may_be_bool(&self, id: ShapeId<C>) -> bool {
        match self.get(id) {
            Shape::Dynamic => true,
            Shape::Value(v) => matches!(v.node(), Node::Bool(_)),
            Shape::Atoms(vs) => vs.iter().any(|v| matches!(v.node(), Node::Bool(_))),
            _ => false,
        }
    }

    pub fn every_row_has(&self, id: ShapeId<C>, name: &CanonValue) -> bool {
        let (Shape::Records(rows), Node::Str(name)) = (self.get(id), name.node()) else {
            return false;
        };
        rows.iter().all(|r| r.field(name.as_str()).is_some())
    }

    pub fn span(&self, id: ShapeId<C>) -> Option<Span> {
        match self.get(id) {
            Shape::Int(s) => Some(*s),
            Shape::Value(v) => match v.node() {
                Node::Int(i) => Some(Span::new(i.into(), i.into())),
                _ => None,
            },
            _ => None,
        }
    }

    /// `id` as a structure, a known value no longer one
    pub fn open(&mut self, id: ShapeId<C>) -> ShapeId<C> {
        let Shape::Value(v) = self.get(id) else {
            return id;
        };
        if let Some(o) = self.opened.get(&id) {
            return *o;
        }
        let v = v.clone();
        let shape = match v.node() {
            Node::Bool(_) | Node::Str(_) | Node::Model(_) => Shape::Atoms([v.clone()].into()),
            Node::Int(i) => Shape::Int(Span::new(i.into(), i.into())),
            Node::Set(xs) => {
                let elem = self.join_values(xs);
                Shape::Set {
                    elem,
                    card: u32::try_from(xs.len()).ok(),
                }
            }
            Node::Seq([]) => Shape::Seq {
                elem: Self::BOTTOM,
                len: Some(0),
            },
            Node::Seq(xs) => Shape::Tuple(xs.iter().map(|x| self.value(x.clone())).collect()),
            Node::Rec(fs) => {
                let mut row: Vec<(Rc<str>, ShapeId<C>)> = fs
                    .iter()
                    .map(|(n, x)| (Rc::from(n.as_str()), self.value(x.clone())))
                    .collect();
                row.sort_by(|a, b| a.0.cmp(&b.0));
                Shape::Records([Row(row.into())].into())
            }
            Node::Fun(kv) => {
                let vals: Vec<CanonValue> = kv.iter().map(|(_, x)| x.clone()).collect();
                Shape::Fun {
                    keys: kv.iter().map(|(k, _)| k.clone()).collect(),
                    range: self.join_values(&vals),
                }
            }
        };
        let out = self.add(shape);
        self.opened.insert(id, out);
        out
    }

    fn join_values(&mut self, xs: &[CanonValue]) -> ShapeId<C> {
        let ids: Vec<ShapeId<C>> = xs.iter().map(|x| self.value(x.clone())).collect();
        self.join_all(ids)
    }

    pub fn join_all(&mut self, ids: impl IntoIterator<Item = ShapeId<C>>) -> ShapeId<C> {
        ids.into_iter()
            .fold(Self::BOTTOM, |acc, id| self.join(acc, id))
    }

    /// The least shape known here that holds every value of `a` and `b`; `a` itself where it
    /// already does
    pub fn join(&mut self, a: ShapeId<C>, b: ShapeId<C>) -> ShapeId<C> {
        self.join_with(a, b, JoinMode::Standard)
    }

    fn join_with(&mut self, a: ShapeId<C>, b: ShapeId<C>, mode: JoinMode) -> ShapeId<C> {
        if a == b || b == Self::BOTTOM {
            return a;
        }
        if a == Self::BOTTOM {
            return b;
        }
        if a == Self::DYNAMIC || b == Self::DYNAMIC {
            return Self::DYNAMIC;
        }
        let (a, b) = if a <= b { (a, b) } else { (b, a) };
        if mode == JoinMode::Standard
            && let Some(j) = self.joined.get(&(a, b))
        {
            return *j;
        }
        let (x, y) = (self.open(a), self.open(b));
        let out = self.join_open(x, y, mode);
        if mode == JoinMode::Standard {
            self.joined.insert((a, b), out);
        }
        out
    }

    fn join_open(&mut self, a: ShapeId<C>, b: ShapeId<C>, mode: JoinMode) -> ShapeId<C> {
        if a == b {
            return a;
        }
        let shape = match (self.get(a).clone(), self.get(b).clone()) {
            (Shape::Atoms(x), Shape::Atoms(y)) => {
                let all = merge_canonical_values(&x, &y);
                if all.len() <= MAX_SET_BITS {
                    Shape::Atoms(all.into())
                } else if let (Some(xs), Some(ys)) = (self.uniform_tuple(a), self.uniform_tuple(b))
                    && xs.len() == ys.len()
                {
                    Shape::Tuple(
                        (xs.iter().zip(ys.iter()))
                            .map(|(x, y)| self.join_with(*x, *y, mode))
                            .collect(),
                    )
                } else if self.is_seq_like(a) && self.is_seq_like(b) {
                    let ((x, n), (y, m)) = (self.run(a), self.run(b));
                    Shape::Seq {
                        elem: self.join_with(x, y, mode),
                        len: n.zip(m).map(|(n, m)| n.max(m)),
                    }
                } else {
                    Shape::Dynamic
                }
            }
            (Shape::Int(x), Shape::Int(y)) => Shape::Int(match mode {
                JoinMode::Standard => x.join(y),
                JoinMode::KeepFinite => x.cover(y),
            }),
            (Shape::Set { elem: x, card: n }, Shape::Set { elem: y, card: m }) => Shape::Set {
                elem: self.join_with(x, y, mode),
                card: n.zip(m).map(|(n, m)| n.max(m)),
            },
            (Shape::Tuple(xs), Shape::Tuple(ys)) if xs.len() == ys.len() => {
                let cols: Rc<[ShapeId<C>]> = (xs.iter().zip(ys.iter()))
                    .map(|(x, y)| self.join_with(*x, *y, mode))
                    .collect();
                let col_gap = xs
                    .iter()
                    .zip(ys.iter())
                    .zip(cols.iter())
                    .any(|((x, y), c)| {
                        match (self.count(*c), self.count(*x).zip(self.count(*y))) {
                            (Some(n), Some((l, r))) => n > l.saturating_add(r),
                            (None, Some(_)) => true,
                            _ => false,
                        }
                    });
                if col_gap && let Some(vs) = self.mixed_lists(a, b) {
                    Shape::Atoms(vs.into())
                } else {
                    Shape::Tuple(cols)
                }
            }
            (
                Shape::Tuple(_) | Shape::Seq { .. } | Shape::Atoms(_),
                Shape::Tuple(_) | Shape::Seq { .. } | Shape::Atoms(_),
            ) if let Some(vs) = self.mixed_lists(a, b) => Shape::Atoms(vs.into()),
            _ if let (Some(xs), Some(ys)) = (self.uniform_tuple(a), self.uniform_tuple(b))
                && xs.len() == ys.len() =>
            {
                Shape::Tuple(
                    (xs.iter().zip(ys.iter()))
                        .map(|(x, y)| self.join_with(*x, *y, mode))
                        .collect(),
                )
            }
            _ if self.is_seq_like(a) && self.is_seq_like(b) => {
                let ((x, n), (y, m)) = (self.run(a), self.run(b));
                Shape::Seq {
                    elem: self.join_with(x, y, mode),
                    len: n.zip(m).map(|(n, m)| n.max(m)),
                }
            }
            (Shape::Records(xs), Shape::Records(ys)) => {
                let mut rows = xs.to_vec();
                for row in ys.iter() {
                    self.join_row(&mut rows, row, mode);
                }
                self.canonicalize_rows(&mut rows, mode);
                Shape::Records(rows.into())
            }
            (Shape::Fun { keys, range: x }, Shape::Fun { keys: k, range: y }) if keys == k => {
                Shape::Fun {
                    keys,
                    range: self.join_with(x, y, mode),
                }
            }
            _ => match (self.graph(a), self.graph(b)) {
                (Some(f), Some(g)) => {
                    let range = self.join_with(f.range, g.range, mode);
                    return self.map(joined(f.keys, &g.keys), range);
                }
                _ => match (self.list(a, 64), self.list(b, 64)) {
                    (Some(mut xs), Some(ys)) => {
                        xs.extend(ys);
                        let xs = canonical_values(xs);
                        if xs.len() <= 64 {
                            Shape::Atoms(xs.into())
                        } else {
                            Shape::Dynamic
                        }
                    }
                    _ => Shape::Dynamic,
                },
            },
        };
        self.add(shape)
    }

    /// Whether every value of `id` is a sequence
    pub(super) fn is_seq_like(&self, id: ShapeId<C>) -> bool {
        match self.get(id) {
            Shape::Tuple(_) | Shape::Seq { .. } => true,
            Shape::Atoms(vs) => {
                !vs.is_empty() && vs.iter().all(|v| matches!(v.node(), Node::Seq(_)))
            }
            _ => false,
        }
    }

    /// Column shapes when every value of `id` is a non-empty sequence of the same length
    fn uniform_tuple(&mut self, id: ShapeId<C>) -> Option<Rc<[ShapeId<C>]>> {
        match self.get(id).clone() {
            Shape::Tuple(xs) if !xs.is_empty() => Some(xs),
            Shape::Atoms(vs) if !vs.is_empty() => {
                let len = match vs[0].node() {
                    Node::Seq(xs) if !xs.is_empty() => xs.len(),
                    _ => return None,
                };
                if !vs
                    .iter()
                    .all(|v| matches!(v.node(), Node::Seq(xs) if xs.len() == len))
                {
                    return None;
                }
                let mut cols: Vec<Vec<CanonValue>> = vec![Vec::with_capacity(vs.len()); len];
                for v in vs.iter() {
                    if let Node::Seq(xs) = v.node() {
                        for (col, x) in cols.iter_mut().zip(xs.iter()) {
                            col.push(x.clone());
                        }
                    }
                }
                Some(cols.iter().map(|c| self.join_values(c)).collect())
            }
            _ => None,
        }
    }

    /// The listed values of `a` and `b` in canonical order, when at least one is a sequence and
    /// few enough to keep enumerated as packed codes
    fn mixed_lists(&self, a: ShapeId<C>, b: ShapeId<C>) -> Option<Vec<CanonValue>> {
        let (mut xs, ys) = (self.list(a, 64)?, self.list(b, 64)?);
        let seq = |v: &CanonValue| matches!(v.node(), Node::Seq(_));
        if !xs.iter().chain(&ys).any(seq) {
            return None;
        }
        xs.extend(ys);
        let xs = canonical_values(xs);
        (xs.len() <= 64).then_some(xs)
    }

    /// The functions on some of `keys` with their values in `range`
    pub fn map(&mut self, keys: Vec<CanonValue>, range: ShapeId<C>) -> ShapeId<C> {
        let keys = canonical_values(keys);
        match keys.len() {
            0 => self.empty_seq(),
            n if n > MAX_SET_BITS => Self::DYNAMIC,
            _ => self.add(Shape::Map {
                keys: keys.into(),
                range,
            }),
        }
    }

    /// The values of `id` as functions, where the shape names every key they may have
    pub fn graph(&mut self, id: ShapeId<C>) -> Option<Graph<C>> {
        let id = self.open(id);
        let positions = |n: usize| {
            let keys = (1i32..).take(n).map(|i| self.tree.int(i));
            (n <= MAX_SET_BITS).then(|| keys.collect::<Vec<_>>())
        };
        let (keys, exact) = match self.get(id) {
            Shape::Fun { keys, .. } => (keys.to_vec(), true),
            Shape::Map { keys, .. } => (keys.to_vec(), false),
            Shape::Tuple(xs) => (positions(xs.len())?, true),
            Shape::Seq { len, .. } => (positions((*len)? as usize)?, *len == Some(0)),
            Shape::Records(rows) => {
                let mut keys = Vec::new();
                for (n, _) in rows.iter().flat_map(|r| r.0.iter()) {
                    let key = self.tree.str(self.tree.names().get(n)?).ok()?;
                    if !keys.contains(&key) {
                        keys.push(key);
                    }
                }
                (keys, rows.iter().all(|r| r.same_names(&rows[0])))
            }
            Shape::Atoms(vs) if !vs.is_empty() => {
                let mut keys = Vec::new();
                let mut seen: HashSet<CanonValue> = HashSet::new();
                let mut vals = Vec::new();
                let mut sizes = Vec::with_capacity(vs.len());
                for v in vs.iter() {
                    match v.node() {
                        Node::Seq(xs) => {
                            sizes.push(xs.len());
                            for (i, x) in xs.iter().enumerate() {
                                let k = self.tree.int(i32::try_from(i + 1).ok()?);
                                if seen.insert(k.clone()) {
                                    keys.push(k);
                                    if keys.len() > MAX_SET_BITS {
                                        return None;
                                    }
                                }
                                vals.push(x.clone());
                            }
                        }
                        Node::Rec(fs) => {
                            sizes.push(fs.len());
                            for (n, x) in fs {
                                let k = self.tree.str(self.tree.names().get(n.as_str())?).ok()?;
                                if seen.insert(k.clone()) {
                                    keys.push(k);
                                    if keys.len() > MAX_SET_BITS {
                                        return None;
                                    }
                                }
                                vals.push(x.clone());
                            }
                        }
                        Node::Fun(kv) => {
                            sizes.push(kv.len());
                            for (k, x) in kv {
                                if seen.insert(k.clone()) {
                                    keys.push(k.clone());
                                    if keys.len() > MAX_SET_BITS {
                                        return None;
                                    }
                                }
                                vals.push(x.clone());
                            }
                        }
                        _ => return None,
                    }
                }
                let exact = sizes.iter().all(|&n| n == keys.len());
                let range = self.join_values(&vals);
                return Some(Graph {
                    keys: canonical_values(keys),
                    range,
                    exact,
                });
            }
            Shape::Bottom
            | Shape::Value(_)
            | Shape::Atoms(_)
            | Shape::Int(_)
            | Shape::Set { .. }
            | Shape::Dynamic => return None,
        };
        let range = match self.get(id).clone() {
            Shape::Fun { range, .. } | Shape::Map { range, .. } => range,
            Shape::Records(rows) => {
                let fields = rows.iter().flat_map(|r| r.0.iter());
                self.join_all(fields.map(|(_, x)| *x))
            }
            _ => self.run(id).0,
        };
        Some(Graph { keys, range, exact })
    }

    /// Adds `row` to `rows`, joined with the row of its names no string field tells it from
    fn join_row(&mut self, rows: &mut Vec<Row<C>>, row: &Row<C>, mode: JoinMode) {
        let tagged = rows.len() < MAX_ROWS;
        let at = (0..rows.len())
            .find(|&i| rows[i].same_names(row) && !(tagged && self.told_apart(&rows[i], row)));
        match at {
            None => rows.push(row.clone()),
            Some(i) => {
                let old = rows[i].clone();
                rows[i] = Row((old.0.iter().zip(row.0.iter()))
                    .map(|((n, x), (_, y))| (n.clone(), self.join_with(*x, *y, mode)))
                    .collect());
            }
        }
    }

    fn told_apart(&self, a: &Row<C>, b: &Row<C>) -> bool {
        let text = |id| match self.known(id).map(CanonValue::node) {
            Some(Node::Str(n)) => Some(n.rank()),
            _ => None,
        };
        (a.0.iter().zip(b.0.iter())).any(|((_, x), (_, y))| match (text(*x), text(*y)) {
            (Some(x), Some(y)) => x != y,
            _ => false,
        })
    }

    /// Collapses rows that no longer stay distinct and sorts them canonically so record joins
    /// do not depend on traversal order
    fn canonicalize_rows(&mut self, rows: &mut Vec<Row<C>>, mode: JoinMode) {
        let mut changed = true;
        while changed {
            changed = false;
            let tagged = rows.len() <= MAX_ROWS;
            'merge: for i in 0..rows.len() {
                for j in (i + 1)..rows.len() {
                    if rows[i].same_names(&rows[j])
                        && !(tagged && self.told_apart(&rows[i], &rows[j]))
                    {
                        let other = rows.remove(j);
                        let old = rows[i].clone();
                        rows[i] = Row((old.0.iter().zip(other.0.iter()))
                            .map(|((n, x), (_, y))| (n.clone(), self.join_with(*x, *y, mode)))
                            .collect());
                        changed = true;
                        break 'merge;
                    }
                }
            }
        }
        rows.sort_by(|a, b| self.cmp_row(a, b));
        rows.dedup();
    }

    fn cmp_row(&self, a: &Row<C>, b: &Row<C>) -> Ordering {
        let names =
            a.0.iter()
                .map(|(n, _)| n.as_ref())
                .cmp(b.0.iter().map(|(n, _)| n.as_ref()));
        if names != Ordering::Equal {
            return names;
        }
        for ((_, sa), (_, sb)) in a.0.iter().zip(b.0.iter()) {
            let ord = match (self.known(*sa), self.known(*sb)) {
                (Some(va), Some(vb)) => cmp_canon(va, vb),
                (Some(_), None) => Ordering::Less,
                (None, Some(_)) => Ordering::Greater,
                (None, None) => Ordering::Equal,
            };
            if ord != Ordering::Equal {
                return ord;
            }
        }
        a.0.iter().map(|(_, s)| *s).cmp(b.0.iter().map(|(_, s)| *s))
    }

    /// The values of `a` that `b` may hold too, as far as shapes tell: none where they share
    /// nothing
    pub fn meet(&mut self, a: ShapeId<C>, b: ShapeId<C>) -> ShapeId<C> {
        if a == b || b == Self::DYNAMIC || a == Self::BOTTOM {
            return a;
        }
        if b == Self::BOTTOM {
            return b;
        }
        if a == Self::DYNAMIC {
            return b;
        }
        match (self.get(a).clone(), self.get(b).clone()) {
            (Shape::Value(x), Shape::Value(y)) => match x == y {
                true => a,
                false => Self::BOTTOM,
            },
            (Shape::Atoms(xs), Shape::Atoms(ys)) => {
                let kept: Vec<_> = xs.iter().filter(|x| ys.contains(x)).cloned().collect();
                self.atoms(kept)
            }
            (Shape::Atoms(xs), Shape::Value(v)) | (Shape::Value(v), Shape::Atoms(xs)) => {
                match xs.contains(&v) {
                    true => self.value(v),
                    false => Self::BOTTOM,
                }
            }
            (Shape::Int(_), _) | (_, Shape::Int(_)) => {
                match (self.span(a), self.span(b)) {
                    (Some(x), Some(y)) => match x.meet(y) {
                        Some(s) => self.int(s),
                        None => Self::BOTTOM,
                    },
                    // values of two kinds, which no comparison of shapes settles
                    _ => a,
                }
            }
            (_, Shape::Value(_)) => {
                let open_b = self.open(b);
                if self.meet(a, open_b) == Self::BOTTOM {
                    Self::BOTTOM
                } else {
                    b
                }
            }
            (Shape::Value(_), _) => {
                let open_a = self.open(a);
                if self.meet(open_a, b) == Self::BOTTOM {
                    Self::BOTTOM
                } else {
                    a
                }
            }
            (
                Shape::Fun {
                    keys: ka,
                    range: ra,
                },
                Shape::Fun {
                    keys: kb,
                    range: rb,
                },
            ) => {
                if ka != kb && (ka.len() != kb.len() || !ka.iter().all(|k| kb.contains(k))) {
                    return Self::BOTTOM;
                }
                let range = self.meet(ra, rb);
                if range == Self::BOTTOM && !ka.is_empty() {
                    return Self::BOTTOM;
                }
                self.add(Shape::Fun { keys: ka, range })
            }
            (
                Shape::Map {
                    keys: ka,
                    range: ra,
                },
                Shape::Map {
                    keys: kb,
                    range: rb,
                },
            ) => {
                let keys: Vec<_> = ka.iter().filter(|k| kb.contains(k)).cloned().collect();
                let range = self.meet(ra, rb);
                if range == Self::BOTTOM || keys.is_empty() {
                    self.empty_seq()
                } else {
                    self.map(keys, range)
                }
            }
            (
                Shape::Fun {
                    keys: ka,
                    range: ra,
                },
                Shape::Map {
                    keys: kb,
                    range: rb,
                },
            )
            | (
                Shape::Map {
                    keys: kb,
                    range: rb,
                },
                Shape::Fun {
                    keys: ka,
                    range: ra,
                },
            ) => {
                if !ka.iter().all(|k| kb.contains(k)) {
                    return Self::BOTTOM;
                }
                let range = self.meet(ra, rb);
                if range == Self::BOTTOM && !ka.is_empty() {
                    return Self::BOTTOM;
                }
                self.add(Shape::Fun { keys: ka, range })
            }
            (Shape::Seq { elem: ea, len: la }, Shape::Seq { elem: eb, len: lb }) => {
                let elem = self.meet(ea, eb);
                let len = match (la, lb) {
                    (Some(x), Some(y)) => Some(x.min(y)),
                    (x, y) => x.or(y),
                };
                let len = if elem == Self::BOTTOM { Some(0) } else { len };
                self.add(Shape::Seq { elem, len })
            }
            (Shape::Tuple(xs), Shape::Tuple(ys)) => {
                if xs.len() != ys.len() {
                    return Self::BOTTOM;
                }
                let mut met = Vec::with_capacity(xs.len());
                for (x, y) in xs.iter().zip(ys.iter()) {
                    let m = self.meet(*x, *y);
                    if m == Self::BOTTOM {
                        return Self::BOTTOM;
                    }
                    met.push(m);
                }
                self.add(Shape::Tuple(met.into()))
            }
            (Shape::Tuple(xs), Shape::Seq { elem, len })
            | (Shape::Seq { elem, len }, Shape::Tuple(xs)) => {
                if len.is_some_and(|n| xs.len() > n as usize) {
                    return Self::BOTTOM;
                }
                let mut met = Vec::with_capacity(xs.len());
                for x in xs.iter() {
                    let m = self.meet(*x, elem);
                    if m == Self::BOTTOM {
                        return Self::BOTTOM;
                    }
                    met.push(m);
                }
                self.add(Shape::Tuple(met.into()))
            }
            (Shape::Set { elem: ea, card: ca }, Shape::Set { elem: eb, card: cb }) => {
                let elem = self.meet(ea, eb);
                let card = match (ca, cb) {
                    (Some(x), Some(y)) => Some(x.min(y)),
                    (x, y) => x.or(y),
                };
                let card = if elem == Self::BOTTOM { Some(0) } else { card };
                self.add(Shape::Set { elem, card })
            }
            (Shape::Records(ra), Shape::Records(rb)) => {
                let mut kept = Vec::new();
                for x in ra.iter() {
                    for y in rb.iter() {
                        if !x.same_names(y) {
                            continue;
                        }
                        let mut fields = Vec::with_capacity(x.0.len());
                        let mut ok = true;
                        for ((n, sx), (_, sy)) in x.0.iter().zip(y.0.iter()) {
                            let m = self.meet(*sx, *sy);
                            if m == Self::BOTTOM {
                                ok = false;
                                break;
                            }
                            fields.push((n.clone(), m));
                        }
                        if ok {
                            self.join_row(&mut kept, &Row(fields.into()), JoinMode::Standard);
                        }
                    }
                }
                if kept.is_empty() {
                    Self::BOTTOM
                } else {
                    self.canonicalize_rows(&mut kept, JoinMode::Standard);
                    self.add(Shape::Records(kept.into()))
                }
            }
            _ => a,
        }
    }

    pub fn atoms(&mut self, vs: Vec<CanonValue>) -> ShapeId<C> {
        let mut vs = canonical_values(vs);
        match vs.len() {
            0 => Self::BOTTOM,
            1 => {
                let v = vs.remove(0);
                self.value(v)
            }
            _ => self.add(Shape::Atoms(vs.into())),
        }
    }

    /// `old` grown to hold `new`, each integer side and size that grew moved out to the next of
    /// `steps` so that a count that goes up one at a time settles
    pub fn widen(&mut self, old: ShapeId<C>, new: ShapeId<C>, steps: &[i64]) -> ShapeId<C> {
        let new = self.join(old, new);
        if old == new || old == Self::BOTTOM {
            return new;
        }
        let (o, n) = (self.open(old), self.open(new));
        let grown = |was: Option<u32>, is: Option<u32>| match is {
            Some(n) if was.is_none_or(|w| n > w) => steps
                .iter()
                .find(|&&s| s >= i64::from(n))
                .and_then(|&s| u32::try_from(s).ok())
                .filter(|&s| s <= STEP_SIZE),
            size => size,
        };
        let shape = match (self.get(o).clone(), self.get(n).clone()) {
            (Shape::Int(a), Shape::Int(b)) => {
                let lo = match b.lo {
                    Some(l) if a.lo.is_none_or(|w| l < w) => {
                        steps.iter().rev().find(|&&s| s <= l).copied()
                    }
                    lo => lo,
                };
                let hi = match b.hi {
                    Some(h) if a.hi.is_none_or(|w| h > w) => {
                        steps.iter().find(|&&s| s >= h).copied()
                    }
                    hi => hi,
                };
                Shape::Int(Span { lo, hi })
            }
            (Shape::Set { elem: x, card: c }, Shape::Set { elem: y, card: d }) => Shape::Set {
                elem: self.widen(x, y, steps),
                card: grown(c, d),
            },
            (_, Shape::Seq { elem: y, len: d }) if self.is_seq_like(o) => {
                let (x, c) = self.run(o);
                Shape::Seq {
                    elem: self.widen(x, y, steps),
                    len: grown(c, d),
                }
            }
            _ if let (Some(xs), Some(ys)) = (self.uniform_tuple(o), self.uniform_tuple(n))
                && xs.len() == ys.len() =>
            {
                Shape::Tuple(
                    (xs.iter().zip(ys.iter()))
                        .map(|(x, y)| self.widen(*x, *y, steps))
                        .collect(),
                )
            }
            (Shape::Records(xs), Shape::Records(ys)) => {
                let mut rows: Vec<Row<C>> = ys
                    .iter()
                    .map(|y| {
                        let matching: Vec<&Row<C>> = xs
                            .iter()
                            .filter(|x| x.same_names(y) && !self.told_apart(x, y))
                            .collect();
                        match matching.as_slice() {
                            [] => y.clone(),
                            [x] => Row((x.0.iter().zip(y.0.iter()))
                                .map(|((n, a), (_, b))| (n.clone(), self.widen(*a, *b, steps)))
                                .collect()),
                            many => Row((y.0.iter().enumerate())
                                .map(|(i, (n, b))| {
                                    let acc = self.join_all(many.iter().map(|x| x.0[i].1));
                                    (n.clone(), self.widen(acc, *b, steps))
                                })
                                .collect()),
                        }
                    })
                    .collect();
                self.canonicalize_rows(&mut rows, JoinMode::Standard);
                Shape::Records(rows.into())
            }
            (Shape::Fun { range: x, .. }, Shape::Fun { keys, range: y }) => Shape::Fun {
                keys,
                range: self.widen(x, y, steps),
            },
            (
                Shape::Fun { range: x, .. } | Shape::Map { range: x, .. },
                Shape::Map { keys, range: y },
            ) => Shape::Map {
                keys,
                range: self.widen(x, y, steps),
            },
            (_, Shape::Atoms(vs))
                if steps.is_empty()
                    && !vs.iter().all(|v| {
                        matches!(v.node(), Node::Bool(_) | Node::Str(_) | Node::Model(_))
                    }) =>
            {
                if self.is_seq_like(o) && self.is_seq_like(n) {
                    let ((x, c), (y, d)) = (self.run(o), self.run(n));
                    Shape::Seq {
                        elem: self.widen(x, y, steps),
                        len: grown(c, d),
                    }
                } else {
                    Shape::Dynamic
                }
            }
            (_, shape) => shape,
        };
        self.add(shape)
    }

    /// The members of the sets `id` holds
    pub fn elem(&mut self, id: ShapeId<C>) -> ShapeId<C> {
        let id = self.open(id);
        match self.get(id) {
            Shape::Set { elem, .. } => *elem,
            Shape::Bottom => Self::BOTTOM,
            _ => Self::DYNAMIC,
        }
    }

    /// The values of the functions of `f` at `key`
    pub fn apply(&mut self, f: ShapeId<C>, key: ShapeId<C>) -> ShapeId<C> {
        if let (Some(g), Some(k)) = (self.known(f), self.known(key)) {
            let at = canon::apply::<_, OpError>(self.tree, g, k);
            return match at {
                Ok(v) => self.value(v),
                Err(_) => Self::BOTTOM,
            };
        }
        let f = self.open(f);
        match self.get(f).clone() {
            Shape::Bottom => Self::BOTTOM,
            Shape::Fun { range, .. } | Shape::Map { range, .. } => range,
            Shape::Seq { elem, .. } => elem,
            Shape::Tuple(xs) => {
                let span = self.span(key).unwrap_or(Span::OPEN);
                let within =
                    |i: i64| span.lo.is_none_or(|l| i >= l) && span.hi.is_none_or(|h| i <= h);
                self.join_all(
                    (1i64..)
                        .zip(xs.iter())
                        .filter(|(i, _)| within(*i))
                        .map(|(_, x)| *x),
                )
            }
            Shape::Records(rows) => {
                let names: Option<Vec<String>> = match self.get(key) {
                    Shape::Value(v) => text(v).map(|t| vec![t]),
                    Shape::Atoms(vs) => vs.iter().map(text).collect(),
                    _ => None,
                };
                let fields = rows.iter().flat_map(|r| r.0.iter());
                self.join_all(
                    fields
                        .filter(|(n, _)| {
                            names
                                .as_ref()
                                .is_none_or(|ns| ns.iter().any(|m| **m == **n))
                        })
                        .map(|(_, s)| *s),
                )
            }
            Shape::Atoms(vs) => {
                let keys = self
                    .list(key, 64)
                    .filter(|ks| vs.len().saturating_mul(ks.len()) <= 256);
                let span = self.span(key);
                let mut out = Vec::new();
                for v in vs.iter() {
                    match (v.node(), &keys) {
                        (Node::Seq(_) | Node::Rec(_) | Node::Fun(_), Some(ks)) => {
                            for k in ks {
                                if let Ok(x) = canon::apply::<_, OpError>(self.tree, v, k) {
                                    out.push(x);
                                }
                            }
                        }
                        (Node::Seq(xs), None) => {
                            let within = |i: i64| {
                                span.is_none_or(|s| {
                                    s.lo.is_none_or(|l| i >= l) && s.hi.is_none_or(|h| i <= h)
                                })
                            };
                            out.extend(
                                (1i64..)
                                    .zip(xs.iter())
                                    .filter(|(i, _)| within(*i))
                                    .map(|(_, x)| x.clone()),
                            );
                        }
                        (Node::Rec(fs), None) => out.extend(fs.iter().map(|(_, x)| x.clone())),
                        (Node::Fun(kv), None) => out.extend(kv.iter().map(|(_, x)| x.clone())),
                        _ => {}
                    }
                }
                self.join_values(&out)
            }
            _ => Self::DYNAMIC,
        }
    }

    /// The functions whose value at each of `keys` is the shape beside it, in the form TLC
    /// gives their domain
    pub fn function(&mut self, keys: Vec<CanonValue>, vals: Vec<ShapeId<C>>) -> ShapeId<C> {
        if keys.is_empty() {
            return self.empty_seq();
        }
        if let Some(known) = vals
            .iter()
            .map(|v| self.known(*v).cloned())
            .collect::<Option<Vec<_>>>()
        {
            let graph = keys.into_iter().zip(known).collect();
            return match self.tree.function(graph) {
                Ok(f) => self.value(f),
                Err(_) => Self::DYNAMIC,
            };
        }
        let positions = (1i32..)
            .zip(&keys)
            .all(|(i, k)| matches!(k.node(), Node::Int(n) if n == i));
        if positions {
            return self.add(Shape::Tuple(vals.into()));
        }
        if let Some(names) = keys.iter().map(text).collect::<Option<Vec<_>>>() {
            let row = names.into_iter().map(|n| Rc::from(n.as_str())).zip(vals);
            return self.record(row.collect());
        }
        let range = self.join_all(vals);
        self.add(Shape::Fun {
            keys: keys.into(),
            range,
        })
    }

    pub fn empty_seq(&mut self) -> ShapeId<C> {
        match self.tree.seq(Vec::new()) {
            Ok(v) => self.value(v),
            Err(_) => Self::DYNAMIC,
        }
    }

    pub fn record(&mut self, mut fields: Vec<(Rc<str>, ShapeId<C>)>) -> ShapeId<C> {
        if fields.iter().any(|(_, s)| *s == Self::BOTTOM) {
            return Self::BOTTOM;
        }
        fields.sort_by(|a, b| a.0.cmp(&b.0));
        self.add(Shape::Records([Row(fields.into())].into()))
    }

    /// How many values `id` holds, none past what a `u64` counts or where nothing bounds them
    pub fn count(&self, id: ShapeId<C>) -> Option<u64> {
        match self.get(id) {
            Shape::Bottom => Some(0),
            Shape::Value(_) => Some(1),
            Shape::Atoms(vs) => u64::try_from(vs.len()).ok(),
            Shape::Int(s) => {
                let (lo, hi) = s.lo.zip(s.hi)?;
                u64::try_from(hi.checked_sub(lo)?.checked_add(1)?).ok()
            }
            Shape::Set { elem, .. } => {
                let n = u32::try_from(self.count(*elem)?).ok()?;
                1u64.checked_shl(n).filter(|_| n < 63)
            }
            Shape::Tuple(xs) => self.product(xs.iter().copied()),
            Shape::Records(rows) => rows.iter().try_fold(0u64, |n, r| {
                n.checked_add(self.product(r.0.iter().map(|(_, s)| *s))?)
            }),
            Shape::Fun { keys, range } => self
                .count(*range)?
                .checked_pow(u32::try_from(keys.len()).ok()?),
            Shape::Map { keys, range } => self
                .count(*range)?
                .checked_add(1)?
                .checked_pow(u32::try_from(keys.len()).ok()?),
            Shape::Seq { elem, len } if *len == Some(0) || *elem == Self::BOTTOM => Some(1),
            Shape::Seq { .. } | Shape::Dynamic => None,
        }
    }

    fn product(&self, parts: impl Iterator<Item = ShapeId<C>>) -> Option<u64> {
        parts
            .into_iter()
            .try_fold(1u64, |n, p| n.checked_mul(self.count(p)?))
    }

    /// Every value of `id`, none past `limit` of them
    pub fn list(&self, id: ShapeId<C>, limit: usize) -> Option<Vec<CanonValue>> {
        if self.count(id)? > limit as u64 {
            return None;
        }
        let rows = |parts: &[ShapeId<C>]| -> Option<Vec<Vec<CanonValue>>> {
            let mut rows: Vec<Vec<CanonValue>> = vec![Vec::new()];
            for p in parts {
                let vs = self.list(*p, limit)?;
                rows = rows
                    .iter()
                    .flat_map(|row| {
                        vs.iter().map(move |v| {
                            let mut row = row.clone();
                            row.push(v.clone());
                            row
                        })
                    })
                    .collect();
            }
            Some(rows)
        };
        match self.get(id) {
            Shape::Bottom => Some(Vec::new()),
            Shape::Value(v) => Some(vec![v.clone()]),
            Shape::Atoms(vs) => Some(vs.to_vec()),
            Shape::Int(s) => {
                let (lo, hi) = s.lo.zip(s.hi)?;
                (lo..=hi)
                    .map(|i| i32::try_from(i).ok().map(|i| self.tree.int(i)))
                    .collect()
            }
            Shape::Set { elem, .. } => {
                let all = self.tree.set(self.list(*elem, limit)?).ok()?;
                let sets = canon::subset::<_, OpError>(self.tree, &all).ok()?;
                match sets.node() {
                    Node::Set(xs) => Some(xs.to_vec()),
                    _ => None,
                }
            }
            Shape::Tuple(xs) => rows(xs)?
                .into_iter()
                .map(|row| self.tree.seq(row).ok())
                .collect(),
            Shape::Records(forms) => {
                let mut out = Vec::new();
                for form in forms.iter() {
                    let parts: Vec<ShapeId<C>> = form.0.iter().map(|(_, s)| *s).collect();
                    let keys = form
                        .0
                        .iter()
                        .map(|(n, _)| self.tree.str(self.tree.names().get(n)?).ok())
                        .collect::<Option<Vec<_>>>()?;
                    for row in rows(&parts)? {
                        out.push(
                            self.tree
                                .function(keys.iter().cloned().zip(row).collect())
                                .ok()?,
                        );
                    }
                }
                Some(out)
            }
            Shape::Fun { keys, range } => rows(&vec![*range; keys.len()])?
                .into_iter()
                .map(|row| {
                    self.tree
                        .function(keys.iter().cloned().zip(row).collect())
                        .ok()
                })
                .collect(),
            Shape::Map { keys, range } => {
                let vals = self.list(*range, limit)?;
                let mut graphs: Vec<Vec<(CanonValue, CanonValue)>> = vec![Vec::new()];
                for k in keys.iter() {
                    let with = graphs.iter().flat_map(|g| {
                        vals.iter().map(|v| {
                            let mut g = g.clone();
                            g.push((k.clone(), v.clone()));
                            g
                        })
                    });
                    let with: Vec<_> = with.collect();
                    graphs.extend(with);
                }
                (graphs.into_iter())
                    .map(|g| self.tree.function(g).ok())
                    .collect()
            }
            Shape::Seq { elem, len } if *len == Some(0) || *elem == Self::BOTTOM => {
                self.tree.seq(Vec::new()).ok().map(|v| vec![v])
            }
            Shape::Seq { .. } | Shape::Dynamic => None,
        }
    }

    /// The members of `vs` once each in TLC's order, none where it orders no two of them
    pub fn sorted(&self, vs: Vec<CanonValue>) -> Option<Vec<CanonValue>> {
        CheckedSet::new(self.tree, vs)
            .ok()
            .map(|s| s.members().to_vec())
    }
}

/// What only choosing a layout may do: give up values a run may take, for a narrower store
impl Shapes<'_, Guessed> {
    /// Like [`Self::join`], but preserves finite integer endpoints when the other side is open
    pub fn cover(&mut self, a: ShapeId, b: ShapeId) -> ShapeId {
        self.join_with(a, b, JoinMode::KeepFinite)
    }

    /// The sort and bounds a layout stores the values of `id` by, functions on several domains
    /// as `maps` says, preserving pre-widen integer bounds from `exact` when a side is left open
    pub fn project_with(
        &mut self,
        id: ShapeId,
        exact: Option<ShapeId>,
        maps: Maps,
    ) -> (Sort, Bounds) {
        let dynamic = (Sort::Dynamic, Bounds::Dynamic);
        let nothing = (Sort::Bottom, Bounds::None);
        let id = self.open(id);
        let exact = exact.map(|e| self.open(e));
        match self.get(id).clone() {
            Shape::Bottom => nothing,
            Shape::Value(_) | Shape::Dynamic => dynamic,
            Shape::Atoms(vs) => {
                if let Some(cols) = self.uniform_tuple(id) {
                    let tuple_shape = self.add(Shape::Tuple(cols));
                    return self.project_with(tuple_shape, exact, maps);
                }
                let sort = sorts::listed(&vs, self.symbols);
                match self.sorted(vs.to_vec()) {
                    Some(vs)
                        if matches!(
                            sort,
                            Sort::Bool | Sort::Str | Sort::Symbol | Sort::Model | Sort::Variants(_)
                        ) =>
                    {
                        (sort, Bounds::FiniteDomain(vs))
                    }
                    Some(vs) if sort == Sort::Int => {
                        let (mut min, mut max) = (i64::MAX, i64::MIN);
                        for v in &vs {
                            if let Node::Int(i) = v.node() {
                                let i = i64::from(i);
                                min = min.min(i);
                                max = max.max(i);
                            }
                        }
                        if min <= max {
                            (
                                Sort::Int,
                                Bounds::IntRange {
                                    min,
                                    max,
                                    open_low: false,
                                    open_high: false,
                                },
                            )
                        } else {
                            nothing
                        }
                    }
                    Some(vs)
                        if !sorts::has_dynamic(&sort)
                            && vs.iter().all(|v| matches!(v.node(), Node::Seq(_))) =>
                    {
                        let (elem, len) = self.run(id);
                        let exact_elem = exact.and_then(|e| match self.get(e).clone() {
                            Shape::Seq { elem, .. } => Some(elem),
                            Shape::Tuple(xs) if !xs.is_empty() => {
                                Some(self.join_all(xs.iter().copied()))
                            }
                            Shape::Atoms(_) if self.is_seq_like(e) => Some(self.run(e).0),
                            _ => None,
                        });
                        let (elem_sort, elem_bounds) = self.project_with(elem, exact_elem, maps);
                        let max_len = match elem_sort {
                            Sort::Bottom => 0,
                            _ => len.unwrap_or(u32::MAX),
                        };
                        (
                            Sort::Seq(Box::new(elem_sort)),
                            Bounds::SeqLen {
                                max_len,
                                elem: Box::new(elem_bounds),
                            },
                        )
                    }
                    // a model value can stand for an empty cell beside an integer, record or
                    // small sequence, and mixed-length small tuples can be enumerated directly.
                    // keep the checked list even when operations need the arena
                    Some(vs)
                        if sort == Sort::Dynamic
                            && vs.len() <= 64
                            && vs
                                .iter()
                                .any(|v| matches!(v.node(), Node::Model(_) | Node::Seq(_)))
                            && vs.iter().all(|v| match v.node() {
                                Node::Model(m) => m.model_type().is_none(),
                                Node::Int(_) => true,
                                Node::Seq(xs) => xs.iter().all(|x| {
                                    matches!(
                                        x.node(),
                                        Node::Int(_)
                                            | Node::Model(_)
                                            | Node::Str(_)
                                            | Node::Bool(_)
                                    )
                                }),
                                Node::Rec(fs) => fs.iter().all(|(_, x)| {
                                    matches!(
                                        x.node(),
                                        Node::Int(_)
                                            | Node::Model(_)
                                            | Node::Str(_)
                                            | Node::Bool(_)
                                    )
                                }),
                                _ => false,
                            }) =>
                    {
                        (sort, Bounds::FiniteDomain(vs))
                    }
                    _ => dynamic,
                }
            }
            Shape::Int(s) => {
                let seen = exact.and_then(|e| self.span(e));
                let mut min =
                    s.lo.or_else(|| seen.and_then(|x| x.lo))
                        .or(s.hi.map(|h| h.min(0)))
                        .unwrap_or(0);
                let mut max =
                    s.hi.or_else(|| seen.and_then(|x| x.hi))
                        .or(s.lo.map(|l| l.max(0)))
                        .unwrap_or(0);
                if min > max {
                    if s.lo.is_some() {
                        max = min;
                    } else {
                        min = max;
                    }
                }
                (
                    Sort::Int,
                    Bounds::IntRange {
                        min,
                        max,
                        open_low: s.lo.is_none(),
                        open_high: s.hi.is_none(),
                    },
                )
            }
            Shape::Set { elem, card } => {
                let exact_elem = exact.and_then(|e| match self.get(e) {
                    Shape::Set { elem, .. } => Some(*elem),
                    _ => None,
                });
                let list_elem = match self.uniform_tuple(elem) {
                    Some(cols) => self.add(Shape::Tuple(cols)),
                    None => elem,
                };
                let listed = self
                    .list(list_elem, MAX_SET_BITS)
                    .and_then(|vs| self.sorted(vs))
                    .filter(|vs| !vs.is_empty());
                let universe = listed.as_ref().and_then(|vs| u32::try_from(vs.len()).ok());
                let max_len = match (card, universe) {
                    (Some(n), Some(u)) => n.min(u),
                    (n, u) => n.or(u.filter(|&u| u <= STEP_SIZE)).unwrap_or(u32::MAX),
                };
                let (sort, bounds) =
                    match (self.project_with(elem, exact_elem, Maps::Interned), listed) {
                        // the ints of a set keep their range, which orders them as their universe
                        (shape @ (Sort::Int | Sort::Bottom, _), _) | (shape, None) => shape,
                        // mixed-length sequences keep their `SeqLen` form so lowering can still
                        // coerce fixed-length tuple sets into them without a mask universe mismatch
                        (shape @ (Sort::Seq(_), Bounds::SeqLen { .. }), Some(vs))
                            if has_mixed_seq_lens(&vs) =>
                        {
                            shape
                        }
                        (_, Some(vs)) => {
                            let sort = sorts::listed(&vs, self.symbols);
                            match sorts::has_dynamic(&sort) {
                                true => return dynamic,
                                false => (sort, Bounds::FiniteDomain(vs)),
                            }
                        }
                    };
                if sorts::has_dynamic(&sort) {
                    return dynamic;
                }
                // with no value to hold, only the empty set is left
                let max_len = if sort == Sort::Bottom { 0 } else { max_len };
                (
                    Sort::Set(Box::new(sort)),
                    Bounds::SetCap {
                        max_len,
                        elem: Box::new(bounds),
                    },
                )
            }
            Shape::Seq { elem, len } => {
                let exact_elem = exact.and_then(|e| match self.get(e).clone() {
                    Shape::Seq { elem, .. } => Some(elem),
                    Shape::Tuple(xs) if !xs.is_empty() => Some(self.join_all(xs.iter().copied())),
                    _ => None,
                });
                let (sort, bounds) = self.project_with(elem, exact_elem, maps);
                let max_len = match sort {
                    Sort::Bottom => 0,
                    _ => len.unwrap_or(u32::MAX),
                };
                (
                    Sort::Seq(Box::new(sort)),
                    Bounds::SeqLen {
                        max_len,
                        elem: Box::new(bounds),
                    },
                )
            }
            Shape::Tuple(xs) => {
                let exact_parts: Option<Vec<ShapeId>> = exact.and_then(|e| {
                    let ys = self.uniform_tuple(e)?;
                    (ys.len() == xs.len()).then(|| ys.to_vec())
                });
                let parts: Vec<(Sort, Bounds)> = xs
                    .iter()
                    .enumerate()
                    .map(|(i, x)| self.project_with(*x, exact_parts.as_ref().map(|ys| ys[i]), maps))
                    .collect();
                if parts.iter().any(|(sort, _)| *sort == Sort::Bottom) {
                    return nothing;
                }
                if parts.windows(2).any(|w| w[0].0 != w[1].0) {
                    let (sorts, bounds) = parts.into_iter().unzip();
                    return (Sort::Tuple(sorts), Bounds::Tuple(bounds));
                }
                let elem = self.join_all(xs.iter().copied());
                let exact_elem = exact_parts.map(|ys| self.join_all(ys));
                let (sort, bounds) = self.project_with(elem, exact_elem, maps);
                (
                    Sort::Seq(Box::new(sort)),
                    Bounds::SeqLen {
                        max_len: u32::try_from(xs.len()).unwrap_or(u32::MAX),
                        elem: Box::new(bounds),
                    },
                )
            }
            Shape::Records(rows) => {
                if !rows.iter().all(|row| row.same_names(&rows[0])) {
                    return match self.list(id, MAX_SET_BITS).and_then(|vs| self.sorted(vs)) {
                        Some(vs) => match sorts::listed(&vs, self.symbols) {
                            sort if sorts::plain_rows(&sort) => (sort, Bounds::FiniteDomain(vs)),
                            _ => dynamic,
                        },
                        None => dynamic,
                    };
                }
                let mut fields: BTreeMap<String, ShapeId> = BTreeMap::new();
                for row in rows.iter() {
                    for (n, s) in row.0.iter() {
                        let old = fields.get(&**n).copied().unwrap_or(Self::BOTTOM);
                        let joined = self.join(old, *s);
                        fields.insert(n.to_string(), joined);
                    }
                }
                let exact_fields: BTreeMap<String, ShapeId> = exact
                    .and_then(|e| match self.get(e).clone() {
                        Shape::Records(erows) => {
                            let mut map = BTreeMap::new();
                            for row in erows.iter() {
                                for (n, s) in row.0.iter() {
                                    let old = map.get(&**n).copied().unwrap_or(Self::BOTTOM);
                                    let joined = self.join(old, *s);
                                    map.insert(n.to_string(), joined);
                                }
                            }
                            Some(map)
                        }
                        _ => None,
                    })
                    .unwrap_or_default();
                let (mut sorts, mut bounds) = (BTreeMap::new(), BTreeMap::new());
                for (n, s) in fields {
                    let exact_s = exact_fields.get(&n).copied();
                    let (sort, bound) = self.project_with(s, exact_s, maps);
                    if sort == Sort::Bottom {
                        return nothing;
                    }
                    sorts.insert(n.clone(), sort);
                    bounds.insert(n, bound);
                }
                (Sort::Record(sorts), Bounds::Record(bounds))
            }
            Shape::Fun { keys, range } => {
                let exact_range = exact.and_then(|e| match self.get(e) {
                    Shape::Fun { range, .. } | Shape::Map { range, .. } => Some(*range),
                    _ => None,
                });
                let dom = sorts::listed(&keys, self.symbols);
                let (range, bounds) = self.project_with(range, exact_range, maps);
                if range == Sort::Bottom {
                    return nothing;
                }
                match self.sorted(keys.to_vec()) {
                    Some(keys) if !sorts::has_dynamic(&dom) => (
                        Sort::Function {
                            dom: Box::new(dom),
                            range: Box::new(range),
                        },
                        Bounds::Tuple(vec![Bounds::FiniteDomain(keys), bounds]),
                    ),
                    _ => dynamic,
                }
            }
            Shape::Map { keys, range } => {
                let exact_range = exact.and_then(|e| match self.get(e) {
                    Shape::Fun { range, .. } | Shape::Map { range, .. } => Some(*range),
                    _ => None,
                });
                let dom = sorts::listed(&keys, self.symbols);
                let (range, bounds) = self.project_with(range, exact_range, Maps::Interned);
                match self.sorted(keys.to_vec()) {
                    Some(universe)
                        if maps == Maps::Stored
                            && universe.len() <= MAX_MAP_KEYS
                            && !sorts::has_dynamic(&dom)
                            && one_leaf(&range, &bounds, self.symbols) =>
                    {
                        (
                            Sort::Function {
                                dom: Box::new(dom),
                                range: Box::new(range),
                            },
                            Bounds::Map {
                                universe,
                                range: Box::new(bounds),
                            },
                        )
                    }
                    _ => dynamic,
                }
            }
        }
    }
}

/// Whether a value of `sort` within `bounds` is stored in one packed leaf, which is what the
/// state decoder reads at each key of a map
fn one_leaf(sort: &Sort, bounds: &Bounds, symbols: bool) -> bool {
    match (sort, bounds) {
        (Sort::Bool | Sort::Int, _) => true,
        (Sort::Str | Sort::Symbol | Sort::Model | Sort::Variants(_), Bounds::FiniteDomain(_)) => {
            true
        }
        (Sort::Dynamic, Bounds::FiniteDomain(_)) => symbols,
        (Sort::Set(_), Bounds::SetCap { elem, .. }) => match &**elem {
            Bounds::FiniteDomain(vs) => vs.len() <= LEAF_BITS,
            Bounds::IntRange {
                min,
                max,
                open_low: false,
                open_high: false,
            } => i128::from(*max) - i128::from(*min) < LEAF_BITS as i128,
            _ => false,
        },
        _ => false,
    }
}

/// The text of a string value
pub(crate) fn text(v: &CanonValue) -> Option<String> {
    match v.node() {
        Node::Str(n) => Some(n.as_str().to_owned()),
        _ => None,
    }
}

/// Deduplicates and sorts canonical values in a total deterministic order
fn canonical_values(mut vs: Vec<CanonValue>) -> Vec<CanonValue> {
    vs.sort_by(cmp_canon);
    vs.dedup();
    vs
}

/// Merges two already-canonical value slices in linear time
fn merge_canonical_values(xs: &[CanonValue], ys: &[CanonValue]) -> Vec<CanonValue> {
    let mut out = Vec::with_capacity(xs.len() + ys.len());
    let (mut i, mut j) = (0, 0);
    while i < xs.len() && j < ys.len() {
        match cmp_canon(&xs[i], &ys[j]) {
            Ordering::Less => {
                out.push(xs[i].clone());
                i += 1;
            }
            Ordering::Greater => {
                out.push(ys[j].clone());
                j += 1;
            }
            Ordering::Equal => {
                out.push(xs[i].clone());
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&xs[i..]);
    out.extend_from_slice(&ys[j..]);
    out
}

/// Total deterministic order over canonical values, independent of TLC comparability
fn cmp_canon(a: &CanonValue, b: &CanonValue) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let tag = |v: &CanonValue| -> u8 {
        match v.node() {
            Node::Bool(_) => 0,
            Node::Int(_) => 1,
            Node::Str(_) => 2,
            Node::Model(_) => 3,
            Node::Set(_) => 4,
            Node::Seq(_) => 5,
            Node::Rec(_) => 6,
            Node::Fun(_) => 7,
        }
    };
    let cmp_slice = |xs: &[CanonValue], ys: &[CanonValue]| -> Ordering {
        for (x, y) in xs.iter().zip(ys.iter()) {
            let ord = cmp_canon(x, y);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        xs.len().cmp(&ys.len())
    };
    match (a.node(), b.node()) {
        (Node::Bool(x), Node::Bool(y)) => x.cmp(&y),
        (Node::Int(x), Node::Int(y)) => x.cmp(&y),
        (Node::Str(x), Node::Str(y)) | (Node::Model(x), Node::Model(y)) => {
            x.as_str().cmp(y.as_str())
        }
        (Node::Set(x), Node::Set(y)) | (Node::Seq(x), Node::Seq(y)) => cmp_slice(x, y),
        (Node::Rec(x), Node::Rec(y)) => {
            for ((nx, vx), (ny, vy)) in x.iter().zip(y.iter()) {
                let ord = nx.as_str().cmp(ny.as_str()).then_with(|| cmp_canon(vx, vy));
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            x.len().cmp(&y.len())
        }
        (Node::Fun(x), Node::Fun(y)) => {
            for ((kx, vx), (ky, vy)) in x.iter().zip(y.iter()) {
                let ord = cmp_canon(kx, ky).then_with(|| cmp_canon(vx, vy));
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            x.len().cmp(&y.len())
        }
        _ => tag(a).cmp(&tag(b)),
    }
}

/// Whether `vs` contains sequences of at least two different lengths
fn has_mixed_seq_lens(vs: &[CanonValue]) -> bool {
    let mut first: Option<usize> = None;
    for v in vs {
        if let Node::Seq(xs) = v.node() {
            match first {
                None => first = Some(xs.len()),
                Some(len) if len != xs.len() => return true,
                Some(_) => {}
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_sema::hir::BuiltinId;
    use warpspec_value::canon::NameTable;

    fn test_tree() -> Tree {
        Tree::new(NameTable::new([
            "NIL", "NoVal", "k1", "k2", "a1", "a2", "v1", "op", "adr", "val", "Rd", "Wr",
        ]))
    }

    fn model(tree: &Tree, name: &str) -> CanonValue {
        let id = tree.names().get(name).expect("interned name");
        tree.model(id).expect("model value")
    }

    fn text(tree: &Tree, name: &str) -> CanonValue {
        let id = tree.names().get(name).expect("interned name");
        tree.str(id).expect("string value")
    }

    fn rec(tree: &Tree, fields: &[(&str, CanonValue)]) -> CanonValue {
        let pairs: Vec<_> = fields
            .iter()
            .map(|(k, v)| (tree.names().get(k).expect("field"), v.clone()))
            .collect();
        tree.record(pairs).expect("record value")
    }

    #[test]
    fn join_is_commutative_across_tuples_sequences_records_maps_and_atoms() {
        let tree = test_tree();
        let mut s: Shapes<'_> = Shapes::new(&tree);

        let nil = model(&tree, "NIL");
        let k1 = model(&tree, "k1");
        let k2 = model(&tree, "k2");
        let a1 = model(&tree, "a1");
        let a2 = model(&tree, "a2");
        let v1 = model(&tree, "v1");
        let rd = text(&tree, "Rd");
        let wr = text(&tree, "Wr");

        let empty_seq = tree.seq(vec![]).unwrap();
        let seq1 = tree.seq(vec![k1.clone()]).unwrap();
        let seq2 = tree.seq(vec![k1.clone(), tree.int(1)]).unwrap();
        let rec_rd = rec(&tree, &[("op", rd), ("adr", a1.clone())]);
        let rec_wr = rec(&tree, &[("op", wr), ("adr", a2.clone()), ("val", v1)]);

        let k_atoms = s.atoms(vec![k1.clone(), k2.clone()]);
        let i_small = s.int(Span::new(1, 2));
        let i_wide = s.int(Span::new(1, 9));

        let tup1 = s.add(Shape::Tuple(Rc::from([k_atoms])));
        let tup2 = s.add(Shape::Tuple(Rc::from([k_atoms, i_small])));
        let tup_big = s.add(Shape::Tuple(Rc::from([i_wide, i_wide])));
        let seq_empty = s.add(Shape::Seq {
            elem: Shapes::BOTTOM,
            len: Some(0),
        });
        let seq_int = s.add(Shape::Seq {
            elem: i_small,
            len: Some(2),
        });
        let atoms_mixed = s.atoms(vec![nil.clone(), seq1.clone()]);
        let atoms_seqs = s.atoms(vec![seq1.clone(), seq2.clone()]);
        let atoms_recs = s.atoms(vec![nil.clone(), rec_rd.clone(), rec_wr.clone()]);
        let rec_a = s.value(rec_rd);
        let rec_b = s.value(rec_wr);
        let records_ab = s.join(rec_a, rec_b);
        let map_s = s.map(vec![a1.clone(), a2.clone()], i_small);
        let fun_s = s.add(Shape::Fun {
            keys: Rc::from([a1, a2]),
            range: i_small,
        });

        let shapes = [
            Shapes::BOTTOM,
            Shapes::DYNAMIC,
            s.value(nil),
            s.value(empty_seq),
            s.value(seq1),
            s.value(seq2),
            s.value(tree.int(0)),
            tup1,
            tup2,
            tup_big,
            seq_empty,
            seq_int,
            atoms_mixed,
            atoms_seqs,
            atoms_recs,
            rec_a,
            rec_b,
            records_ab,
            map_s,
            fun_s,
        ];

        for &a in &shapes {
            for &b in &shapes {
                assert_eq!(
                    s.join(a, b),
                    s.join(b, a),
                    "join({:?}, {:?}) was not commutative",
                    s.get(a),
                    s.get(b)
                );
                assert_eq!(
                    s.join_with(a, b, JoinMode::KeepFinite),
                    s.join_with(b, a, JoinMode::KeepFinite),
                    "join_with(KeepFinite, {:?}, {:?}) was not commutative",
                    s.get(a),
                    s.get(b)
                );
            }
        }

        // overflowing past 64 tuples degrades to Seq in either order, never Dynamic
        let over_ab = s.join(tup_big, tup1);
        let over_ba = s.join(tup1, tup_big);
        assert_eq!(over_ab, over_ba);
        assert!(
            matches!(s.get(over_ab), Shape::Seq { len: Some(2), .. }),
            "expected Seq when mixed tuples exceed 64 values, got {:?}",
            s.get(over_ab)
        );
    }

    #[test]
    fn mixed_length_tuples_join_identically_in_every_permutation() {
        let tree = test_tree();
        let mut s: Shapes<'_> = Shapes::new(&tree);

        let nil = model(&tree, "NIL");
        let k1 = model(&tree, "k1");
        let k2 = model(&tree, "k2");
        let k_atoms = s.atoms(vec![k1, k2]);
        let i_small = s.int(Span::new(1, 3));

        // btree-style args: NIL, <<key>>, <<key, val>> (1 + 2 + 6 = 9 values)
        let a = s.value(nil);
        let b = s.add(Shape::Tuple(Rc::from([k_atoms])));
        let c = s.add(Shape::Tuple(Rc::from([k_atoms, i_small])));
        let perms = [
            [a, b, c],
            [a, c, b],
            [b, a, c],
            [b, c, a],
            [c, a, b],
            [c, b, a],
        ];
        let first_ab = s.join(perms[0][0], perms[0][1]);
        let first = s.join(first_ab, perms[0][2]);
        for [x, y, z] in perms {
            let xy = s.join(x, y);
            let left = s.join(xy, z);
            let yz = s.join(y, z);
            let right = s.join(x, yz);
            assert_eq!(left, first);
            assert_eq!(right, first);
        }
        assert!(matches!(s.get(first), Shape::Atoms(vs) if vs.len() == 9));
        let (sort, bounds) = s.project_with(first, None, Maps::Stored);
        assert_eq!(sort, Sort::Dynamic);
        assert!(matches!(bounds, Bounds::FiniteDomain(vs) if vs.len() == 9));

        // homogeneous mixed-length sequences: <<>>, <<1>>, <<1, 2>>
        let h0 = s.value(tree.seq(vec![]).unwrap());
        let i12 = s.int(Span::new(1, 2));
        let v2 = s.value(tree.int(2));
        let h1 = s.add(Shape::Tuple(Rc::from([i12])));
        let h2 = s.add(Shape::Tuple(Rc::from([i12, v2])));
        let h01 = s.join(h0, h1);
        let h_first = s.join(h01, h2);
        for [x, y, z] in [
            [h0, h1, h2],
            [h0, h2, h1],
            [h1, h0, h2],
            [h1, h2, h0],
            [h2, h0, h1],
            [h2, h1, h0],
        ] {
            let xy = s.join(x, y);
            let yz = s.join(y, z);
            assert_eq!(s.join(xy, z), h_first);
            assert_eq!(s.join(x, yz), h_first);
        }
        let (h_sort, h_bounds) = s.project_with(h_first, None, Maps::Stored);
        assert_eq!(h_sort, Sort::Seq(Box::new(Sort::Int)));
        assert!(matches!(
            h_bounds,
            Bounds::SeqLen {
                max_len: 2,
                elem,
            } if matches!(*elem, Bounds::IntRange { min: 1, max: 2, open_low: false, open_high: false })
        ));
    }

    #[test]
    fn atoms_apply_update_and_builtins_preserve_compact_shapes() {
        let tree = test_tree();
        let mut s: Shapes<'_> = Shapes::new(&tree);

        let nil = model(&tree, "NIL");
        let k1 = model(&tree, "k1");
        let k2 = model(&tree, "k2");
        let a1 = model(&tree, "a1");
        let a2 = model(&tree, "a2");
        let v1 = model(&tree, "v1");

        let seq1 = tree.seq(vec![k1.clone()]).unwrap();
        let seq2 = tree.seq(vec![k2.clone(), tree.int(1)]).unwrap();
        let seq3 = tree.seq(vec![k2.clone(), tree.int(2)]).unwrap();
        let args = s.atoms(vec![nil.clone(), seq1, seq2, seq3]);

        // known index application extracts precise element shapes instead of Dynamic
        let idx1 = s.value(tree.int(1));
        let idx2 = s.value(tree.int(2));
        let got1 = s.apply(args, idx1);
        let got2 = s.apply(args, idx2);
        assert_eq!(got1, s.atoms(vec![k1.clone(), k2.clone()]));
        assert_eq!(got2, s.int(Span::new(1, 2)));

        // unknown integer index joins all elements across the sequences
        let idx_any = s.int(Span::new(1, 2));
        let got_any = s.apply(args, idx_any);
        assert_ne!(got_any, Shapes::DYNAMIC);

        // record field application on mixed Atoms of records + model value
        let rec_rd = rec(&tree, &[("op", text(&tree, "Rd")), ("adr", a1.clone())]);
        let rec_wr = rec(
            &tree,
            &[("op", text(&tree, "Wr")), ("adr", a2.clone()), ("val", v1)],
        );
        let buf = s.atoms(vec![nil, rec_rd, rec_wr]);
        let adr_key = s.value(text(&tree, "adr"));
        assert_eq!(s.apply(buf, adr_key), s.atoms(vec![a1, a2]));

        // EXCEPT on small Atoms of sequences stays compact
        let k1_val = s.value(k1);
        let updated = s.updated(args, idx1, k1_val);
        assert_ne!(updated, Shapes::DYNAMIC);
        assert!(matches!(s.get(updated), Shape::Atoms(_)));

        // Len keeps lo = 0 and bounded hi; Domain returns Shape::Set (never Shape::Value)
        let len_shape = s.builtin(BuiltinId::Len, &[args]);
        assert_eq!(len_shape, s.int(Span::new(0, 2)));
        let dom_shape = s.builtin(BuiltinId::Domain, &[args]);
        assert!(matches!(s.get(dom_shape), Shape::Set { .. }));
    }

    #[test]
    fn same_length_wide_tuples_and_short_tuple_join_order_independently() {
        let tree = test_tree();
        let mut s: Shapes<'_> = Shapes::new(&tree);

        let nil = model(&tree, "NIL");
        let k1 = model(&tree, "k1");
        let v_nil = s.value(nil);
        let v_short = s.value(tree.seq(vec![k1.clone()]).unwrap());
        let v_lo = s.value(tree.seq(vec![k1.clone(), tree.int(1)]).unwrap());
        let v_hi = s.value(tree.seq(vec![k1.clone(), tree.int(100)]).unwrap());

        let items = [v_nil, v_short, v_lo, v_hi];
        let mut expected = None;
        for i0 in 0..4 {
            for i1 in 0..4 {
                if i1 == i0 {
                    continue;
                }
                for i2 in 0..4 {
                    if i2 == i0 || i2 == i1 {
                        continue;
                    }
                    let i3 = 6 - i0 - i1 - i2;
                    let a = items[i0];
                    let b = items[i1];
                    let c = items[i2];
                    let d = items[i3];
                    let ab = s.join(a, b);
                    let abc = s.join(ab, c);
                    let left = s.join(abc, d);
                    let cd = s.join(c, d);
                    let balanced = s.join(ab, cd);
                    assert_eq!(left, balanced);
                    if let Some(prev) = expected {
                        assert_eq!(left, prev);
                    } else {
                        expected = Some(left);
                    }
                }
            }
        }
        let joined = expected.expect("24 permutations");
        assert!(
            matches!(s.get(joined), Shape::Atoms(vs) if vs.len() == 4),
            "expected 4-element Atoms regardless of join order, got {:?}",
            s.get(joined)
        );
        let (sort, bounds) = s.project_with(joined, None, Maps::Stored);
        assert_eq!(sort, Sort::Dynamic);
        assert!(matches!(bounds, Bounds::FiniteDomain(vs) if vs.len() == 4));

        // overflowing uniform-length tuples degrade to Tuple rather than Seq(Dynamic)
        let wide_int = s.int(Span::new(1, 100));
        let k_val = s.value(k1);
        let wide_tuple = s.add(Shape::Tuple(Rc::from([k_val, wide_int])));
        let small_pair = s.join(v_lo, v_hi);
        let overflow = s.join(small_pair, wide_tuple);
        assert_eq!(overflow, s.join(wide_tuple, small_pair));
        assert!(
            matches!(s.get(overflow), Shape::Tuple(cols) if cols.len() == 2),
            "expected Tuple on >64 uniform-length tuple join, got {:?}",
            s.get(overflow)
        );
    }

    #[test]
    fn updated_on_atoms_preserves_absent_key_receivers() {
        let tree = test_tree();
        let mut s: Shapes<'_> = Shapes::new(&tree);

        let t1 = tree.seq(vec![tree.int(1)]).unwrap();
        let t2 = tree.seq(vec![tree.int(1), tree.int(2)]).unwrap();
        let t2_updated = tree.seq(vec![tree.int(1), tree.int(3)]).unwrap();
        let x = s.atoms(vec![t1.clone(), t2.clone()]);

        // every receiver lacks key 3 so `@` is BOTTOM; both receivers survive unchanged
        let k3 = s.value(tree.int(3));
        assert_eq!(s.apply(x, k3), Shapes::BOTTOM);
        let skipped = s.updated(x, k3, Shapes::BOTTOM);
        assert_eq!(skipped, x);

        // mixed present/absent at key 2: <<1>> stays <<1>>, <<1, 2>> updates to <<1, 3>>
        let k2 = s.value(tree.int(2));
        let v3 = s.value(tree.int(3));
        let mixed = s.updated(x, k2, v3);
        assert_eq!(mixed, s.atoms(vec![t1.clone(), t2_updated]));

        // mixed present/absent with BOTTOM replacement keeps only the absent receiver
        let partial_bottom = s.updated(x, k2, Shapes::BOTTOM);
        assert_eq!(partial_bottom, s.value(t1));
    }

    #[test]
    fn domain_of_large_tuple_atoms_uses_interval_without_quadratic_scan() {
        let tree = test_tree();
        let mut s: Shapes<'_> = Shapes::new(&tree);

        let empty = tree.seq(vec![]).unwrap();
        let big = tree.seq(vec![tree.int(0); 16_000]).unwrap();
        let pair = s.atoms(vec![empty, big]);

        let start = std::time::Instant::now();
        let dom = s.builtin(BuiltinId::Domain, &[pair]);
        let elapsed = start.elapsed();

        let expected_elem = s.int(Span::new(1, 16_000));
        assert_eq!(
            s.get(dom),
            &Shape::Set {
                elem: expected_elem,
                card: Some(16_000),
            }
        );
        assert!(
            elapsed < std::time::Duration::from_secs(1),
            "DOMAIN on 16,000-element tuple atoms should be O(1), took {elapsed:?}"
        );

        // small uniform-length tuple atoms keep exact constant domain {1, 2} like Shape::Tuple
        let u1 = tree.seq(vec![tree.int(1), tree.int(1)]).unwrap();
        let u2 = tree.seq(vec![tree.int(1), tree.int(2)]).unwrap();
        let uniform = s.atoms(vec![u1, u2]);
        let udom = s.builtin(BuiltinId::Domain, &[uniform]);
        assert_eq!(
            s.known(udom).cloned(),
            Some(tree.set(vec![tree.int(1), tree.int(2)]).unwrap())
        );
    }

    #[test]
    fn run_and_seq_ops_on_mixed_str_seq_atoms_stay_dynamic() {
        let tree = Tree::new(NameTable::new(["abc", "de", "NIL"]));
        let mut s: Shapes<'_> = Shapes::new(&tree);

        let str_abc = text(&tree, "abc");
        let str_de = text(&tree, "de");
        let seq1 = tree.seq(vec![tree.int(1)]).unwrap();
        let seq2 = tree.seq(vec![tree.int(2)]).unwrap();

        let x = s.atoms(vec![str_abc.clone(), seq1.clone()]);
        let y = s.atoms(vec![str_de, seq2]);

        assert_eq!(s.run(x), (Shapes::DYNAMIC, None));
        assert_eq!(s.builtin(BuiltinId::Tail, &[x]), Shapes::DYNAMIC);
        let one = s.value(tree.int(1));
        let three = s.value(tree.int(3));
        let len_x = s.builtin(BuiltinId::Len, &[x]);
        assert_eq!(
            s.builtin(BuiltinId::SubSeq, &[x, one, len_x]),
            Shapes::DYNAMIC
        );
        assert_eq!(
            s.builtin(BuiltinId::SubSeq, &[x, one, three]),
            Shapes::DYNAMIC
        );
        assert_eq!(s.builtin(BuiltinId::Concat, &[x, y]), Shapes::DYNAMIC);
        assert_eq!(len_x, s.int(Span::new(0, 3)));

        // non-Seq atom (Model) alongside Seq also yields (DYNAMIC, None) from run
        let with_nil = s.atoms(vec![model(&tree, "NIL"), seq1]);
        assert_eq!(s.run(with_nil), (Shapes::DYNAMIC, None));
    }

    #[test]
    fn widen_records_matches_by_tag_not_position() {
        let tree = Tree::new(NameTable::new(["type", "v", "z", "y", "m", "a"]));
        let mut s: Shapes<'_> = Shapes::new(&tree);

        let row = |s: &mut Shapes<'_>, tag: &str, lo: i64, hi: i64| {
            let t = s.value(text(&tree, tag));
            let v = s.int(Span::new(lo, hi));
            s.add(Shape::Records(Rc::from([Row(Rc::from([
                (Rc::from("type"), t),
                (Rc::from("v"), v),
            ]))])))
        };

        let rz = row(&mut s, "z", 1, 3);
        let ry = row(&mut s, "y", 11, 13);
        let rm = row(&mut s, "m", 21, 23);
        let ra = row(&mut s, "a", 31, 33);

        let old = s.join(rz, ry);
        let with_m = s.widen(old, rm, &[4, 8, 16, 32]);
        let with_a = s.widen(with_m, ra, &[4, 8, 16, 32]);

        let listed = s.list(with_a, 64).expect("exact 12 records");
        assert_eq!(
            listed.len(),
            12,
            "widening late tags must not merge unrelated record rows, got {}",
            listed.len()
        );
    }

    #[test]
    fn widen_atoms_promotes_growing_lists_once_steps_are_exhausted() {
        let tree = Tree::new(NameTable::new(["NIL", "ts", "a", "b", "c", "p1"]));
        let mut s: Shapes<'_> = Shapes::new(&tree);

        let nil = model(&tree, "NIL");
        let p1 = model(&tree, "p1");
        let a = text(&tree, "a");
        let b = text(&tree, "b");
        let c = text(&tree, "c");

        // finite non-arithmetic scalar atoms (Bool, Str, Model) stay enumerated even with &[]
        let old_bool = s.value(tree.bool(false));
        let val_true = s.value(tree.bool(true));
        let widened_bool = s.widen(old_bool, val_true, &[]);
        assert!(matches!(s.get(widened_bool), Shape::Atoms(vs) if vs.len() == 2));

        let old_str = s.atoms(vec![a.clone(), b.clone()]);
        let val_c = s.value(c);
        let widened_str = s.widen(old_str, val_c, &[]);
        assert!(matches!(s.get(widened_str), Shape::Atoms(vs) if vs.len() == 3));

        let old_model = s.value(nil.clone());
        let val_p1 = s.value(p1.clone());
        let widened_model = s.widen(old_model, val_p1, &[]);
        assert!(matches!(s.get(widened_model), Shape::Atoms(vs) if vs.len() == 2));

        let old_mixed_scalar = s.atoms(vec![nil.clone(), tree.bool(false), a.clone()]);
        let val_b = s.value(b);
        let widened_mixed_scalar = s.widen(old_mixed_scalar, val_b, &[]);
        assert!(matches!(s.get(widened_mixed_scalar), Shape::Atoms(vs) if vs.len() == 4));

        let rec0 = rec(&tree, &[("ts", tree.int(0))]);
        let rec1 = rec(&tree, &[("ts", tree.int(1))]);
        let old_rec = s.atoms(vec![nil.clone(), rec0]);
        let new_rec = s.value(rec1);
        // while steps are available, exact atoms remain enumerated
        let stepped = s.widen(old_rec, new_rec, &[16, 32]);
        assert!(matches!(s.get(stepped), Shape::Atoms(vs) if vs.len() == 3));
        // once steps are exhausted, heterogeneous growing atoms widen to Dynamic
        assert_eq!(s.widen(old_rec, new_rec, &[]), Shapes::DYNAMIC);

        // sequence-only growing atoms widen to Shape::Seq with widened elem and length
        let empty = tree.seq(vec![]).unwrap();
        let seq0 = tree.seq(vec![tree.int(0)]).unwrap();
        let seq1 = tree.seq(vec![tree.int(1)]).unwrap();
        let seq2 = tree.seq(vec![tree.int(1), tree.int(2)]).unwrap();
        let old_seq = s.atoms(vec![empty.clone(), seq0]);
        let new_seq = s.value(seq1);
        let widened_seq = s.widen(old_seq, new_seq, &[]);
        let open_nat = s.int(Span {
            lo: Some(0),
            hi: None,
        });
        assert_eq!(
            s.get(widened_seq),
            &Shape::Seq {
                elem: open_nat,
                len: Some(1),
            }
        );

        let new_seq2 = s.value(seq2);
        let widened_len = s.widen(old_seq, new_seq2, &[]);
        assert_eq!(
            s.get(widened_len),
            &Shape::Seq {
                elem: open_nat,
                len: None,
            }
        );

        // heterogeneous-element sequence atoms recursively widen their element to Dynamic
        let t0 = tree.seq(vec![a.clone(), tree.int(0)]).unwrap();
        let t1 = tree.seq(vec![a, tree.int(1)]).unwrap();
        let old_hetero_seq = s.atoms(vec![empty, t0]);
        let new_t1 = s.value(t1);
        let widened_hetero_seq = s.widen(old_hetero_seq, new_t1, &[]);
        assert_eq!(
            s.get(widened_hetero_seq),
            &Shape::Seq {
                elem: Shapes::DYNAMIC,
                len: Some(2),
            }
        );

        // nested inside Shape::Fun, growing Atoms range widens cleanly
        let old_fun = s.add(Shape::Fun {
            keys: Rc::from([p1.clone()]),
            range: old_seq,
        });
        let new_fun = s.add(Shape::Fun {
            keys: Rc::from([p1.clone()]),
            range: new_seq,
        });
        let widened_fun = s.widen(old_fun, new_fun, &[]);
        assert_eq!(
            s.get(widened_fun),
            &Shape::Fun {
                keys: Rc::from([p1]),
                range: widened_seq,
            }
        );
    }
}
