//! The guesses the state layout is chosen from: for each state variable, a [`Shape`] that
//! should hold every value the search gives it
//!
//! Shapes live in one arena ([`Shapes`]) that interns them, so two equal shapes have one
//! [`ShapeId`] and inference compares and hashes ids, never trees. A shape too small only
//! makes a store stop the run, and one too large only wastes bits, so nothing here has to be
//! proven and nothing after the layout may read it

mod ops;
mod orbit;

use std::collections::{BTreeMap, HashMap, HashSet};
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

/// The place of a shape in its arena
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct ShapeId(u32);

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
pub(crate) struct Row(pub Rc<[(Rc<str>, ShapeId)]>);

impl Row {
    pub fn field(&self, name: &str) -> Option<ShapeId> {
        self.0.iter().find(|(n, _)| &**n == name).map(|(_, s)| *s)
    }

    fn same_names(&self, o: &Row) -> bool {
        self.0.len() == o.0.len() && self.0.iter().zip(o.0.iter()).all(|((a, _), (b, _))| a == b)
    }
}

/// What the values of one expression may look like
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Shape {
    /// No value
    Bottom,
    /// This value
    Value(CanonValue),
    /// A finite list, including mixtures of model values and other values
    Atoms(Rc<[CanonValue]>),
    Int(Span),
    /// Sets of members of `elem`, at most `card` where that is known
    Set {
        elem: ShapeId,
        card: Option<u32>,
    },
    /// Sequences of several lengths
    Seq {
        elem: ShapeId,
        len: Option<u32>,
    },
    /// Sequences of one length
    Tuple(Rc<[ShapeId]>),
    /// Records of any of these forms
    Records(Rc<[Row]>),
    /// Functions on exactly these keys, in TLC's order
    Fun {
        keys: Rc<[CanonValue]>,
        range: ShapeId,
    },
    /// Functions, sequences and records on any of these keys
    Map {
        keys: Rc<[CanonValue]>,
        range: ShapeId,
    },
    /// Values with no common form
    Dynamic,
}

/// Values read as functions
pub(crate) struct Graph {
    pub keys: Vec<CanonValue>,
    pub range: ShapeId,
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
pub(crate) struct Shapes<'t> {
    pub(super) symbols: bool,
    pub tree: &'t Tree,
    all: Vec<Shape>,
    ids: HashMap<Shape, ShapeId>,
    opened: HashMap<ShapeId, ShapeId>,
    joined: HashMap<(ShapeId, ShapeId), ShapeId>,
}

impl<'t> Shapes<'t> {
    /// The same shapes over an equal `tree` borrowed for longer
    pub fn over(self, tree: &Tree) -> Shapes<'_> {
        Shapes {
            tree,
            symbols: self.symbols,
            all: self.all,
            ids: self.ids,
            opened: self.opened,
            joined: self.joined,
        }
    }

    pub const BOTTOM: ShapeId = ShapeId(0);
    pub const DYNAMIC: ShapeId = ShapeId(1);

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

    pub fn add(&mut self, shape: Shape) -> ShapeId {
        if let Some(id) = self.ids.get(&shape) {
            return *id;
        }
        // an arena past `u32` ids would hold more shapes than a compilation has memory for
        let id = ShapeId(u32::try_from(self.all.len()).unwrap_or(Self::DYNAMIC.0));
        self.all.push(shape.clone());
        self.ids.insert(shape, id);
        id
    }

    pub fn get(&self, id: ShapeId) -> &Shape {
        &self.all[id.0 as usize]
    }

    pub fn value(&mut self, v: CanonValue) -> ShapeId {
        self.add(Shape::Value(v))
    }

    pub fn bool(&mut self, b: bool) -> ShapeId {
        let v = self.tree.bool(b);
        self.value(v)
    }

    pub fn booleans(&mut self) -> ShapeId {
        let both = [self.tree.bool(false), self.tree.bool(true)];
        self.add(Shape::Atoms(both.into()))
    }

    pub fn int(&mut self, span: Span) -> ShapeId {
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

    pub fn set(&mut self, elem: ShapeId, card: Option<u32>) -> ShapeId {
        self.add(Shape::Set { elem, card })
    }

    pub fn known(&self, id: ShapeId) -> Option<&CanonValue> {
        match self.get(id) {
            Shape::Value(v) => Some(v),
            _ => None,
        }
    }

    /// The most members a set of shape `id` has, where its shape bounds them
    pub fn most(&mut self, id: ShapeId) -> Option<u32> {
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
    pub fn truth(&self, id: ShapeId) -> Option<bool> {
        match self.known(id)?.node() {
            Node::Bool(b) => Some(b),
            _ => None,
        }
    }

    /// Whether `id` may take a Boolean value
    pub fn may_be_bool(&self, id: ShapeId) -> bool {
        match self.get(id) {
            Shape::Dynamic => true,
            Shape::Value(v) => matches!(v.node(), Node::Bool(_)),
            Shape::Atoms(vs) => vs.iter().any(|v| matches!(v.node(), Node::Bool(_))),
            _ => false,
        }
    }

    pub fn every_row_has(&self, id: ShapeId, name: &CanonValue) -> bool {
        let (Shape::Records(rows), Node::Str(name)) = (self.get(id), name.node()) else {
            return false;
        };
        rows.iter().all(|r| r.field(name.as_str()).is_some())
    }

    pub fn span(&self, id: ShapeId) -> Option<Span> {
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
    pub fn open(&mut self, id: ShapeId) -> ShapeId {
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
                let mut row: Vec<(Rc<str>, ShapeId)> = fs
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

    fn join_values(&mut self, xs: &[CanonValue]) -> ShapeId {
        let ids: Vec<ShapeId> = xs.iter().map(|x| self.value(x.clone())).collect();
        self.join_all(ids)
    }

    pub fn join_all(&mut self, ids: impl IntoIterator<Item = ShapeId>) -> ShapeId {
        ids.into_iter()
            .fold(Self::BOTTOM, |acc, id| self.join(acc, id))
    }

    /// The least shape known here that holds every value of `a` and `b`; `a` itself where it
    /// already does
    pub fn join(&mut self, a: ShapeId, b: ShapeId) -> ShapeId {
        self.join_with(a, b, JoinMode::Standard)
    }

    /// Like [`Self::join`], but preserves finite integer endpoints when the other side is open
    pub fn cover(&mut self, a: ShapeId, b: ShapeId) -> ShapeId {
        self.join_with(a, b, JoinMode::KeepFinite)
    }

    fn join_with(&mut self, a: ShapeId, b: ShapeId, mode: JoinMode) -> ShapeId {
        if a == b || b == Self::BOTTOM {
            return a;
        }
        if a == Self::BOTTOM {
            return b;
        }
        if a == Self::DYNAMIC || b == Self::DYNAMIC {
            return Self::DYNAMIC;
        }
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

    fn join_open(&mut self, a: ShapeId, b: ShapeId, mode: JoinMode) -> ShapeId {
        if a == b {
            return a;
        }
        let shape = match (self.get(a).clone(), self.get(b).clone()) {
            (Shape::Atoms(x), Shape::Atoms(y)) => {
                let mut all = x.to_vec();
                all.extend(y.iter().filter(|v| !x.contains(v)).cloned());
                if all.len() <= MAX_SET_BITS {
                    Shape::Atoms(all.into())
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
            (Shape::Tuple(xs), Shape::Tuple(ys)) if xs.len() == ys.len() => Shape::Tuple(
                (xs.iter().zip(ys.iter()))
                    .map(|(x, y)| self.join_with(*x, *y, mode))
                    .collect(),
            ),
            (Shape::Tuple(_) | Shape::Seq { .. }, Shape::Tuple(_) | Shape::Seq { .. }) => {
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
                        for v in ys {
                            if !xs.contains(&v) {
                                xs.push(v);
                            }
                        }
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

    /// The functions on some of `keys` with their values in `range`
    pub fn map(&mut self, keys: Vec<CanonValue>, range: ShapeId) -> ShapeId {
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
    pub fn graph(&mut self, id: ShapeId) -> Option<Graph> {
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
    fn join_row(&mut self, rows: &mut Vec<Row>, row: &Row, mode: JoinMode) {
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

    fn told_apart(&self, a: &Row, b: &Row) -> bool {
        let text = |id| match self.known(id).map(CanonValue::node) {
            Some(Node::Str(n)) => Some(n.rank()),
            _ => None,
        };
        (a.0.iter().zip(b.0.iter())).any(|((_, x), (_, y))| match (text(*x), text(*y)) {
            (Some(x), Some(y)) => x != y,
            _ => false,
        })
    }

    /// The values of `a` that `b` may hold too, as far as shapes tell: none where they share
    /// nothing
    pub fn meet(&mut self, a: ShapeId, b: ShapeId) -> ShapeId {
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
                    self.add(Shape::Records(kept.into()))
                }
            }
            _ => a,
        }
    }

    pub fn atoms(&mut self, mut vs: Vec<CanonValue>) -> ShapeId {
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
    pub fn widen(&mut self, old: ShapeId, new: ShapeId, steps: &[i64]) -> ShapeId {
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
            (Shape::Tuple(_) | Shape::Seq { .. }, Shape::Seq { elem: y, len: d }) => {
                let (x, c) = self.run(o);
                Shape::Seq {
                    elem: self.widen(x, y, steps),
                    len: grown(c, d),
                }
            }
            (Shape::Tuple(xs), Shape::Tuple(ys)) if xs.len() == ys.len() => Shape::Tuple(
                (xs.iter().zip(ys.iter()))
                    .map(|(x, y)| self.widen(*x, *y, steps))
                    .collect(),
            ),
            (Shape::Records(xs), Shape::Records(ys)) => {
                let rows = ys.iter().enumerate().map(|(i, y)| match xs.get(i) {
                    Some(x) if x.same_names(y) => Row((x.0.iter().zip(y.0.iter()))
                        .map(|((n, a), (_, b))| (n.clone(), self.widen(*a, *b, steps)))
                        .collect()),
                    _ => y.clone(),
                });
                Shape::Records(rows.collect())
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
            (_, shape) => shape,
        };
        self.add(shape)
    }

    /// The members of the sets `id` holds
    pub fn elem(&mut self, id: ShapeId) -> ShapeId {
        let id = self.open(id);
        match self.get(id) {
            Shape::Set { elem, .. } => *elem,
            Shape::Bottom => Self::BOTTOM,
            _ => Self::DYNAMIC,
        }
    }

    /// The values of the functions of `f` at `key`
    pub fn apply(&mut self, f: ShapeId, key: ShapeId) -> ShapeId {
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
            _ => Self::DYNAMIC,
        }
    }

    /// The functions whose value at each of `keys` is the shape beside it, in the form TLC
    /// gives their domain
    pub fn function(&mut self, keys: Vec<CanonValue>, vals: Vec<ShapeId>) -> ShapeId {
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

    pub fn empty_seq(&mut self) -> ShapeId {
        match self.tree.seq(Vec::new()) {
            Ok(v) => self.value(v),
            Err(_) => Self::DYNAMIC,
        }
    }

    pub fn record(&mut self, mut fields: Vec<(Rc<str>, ShapeId)>) -> ShapeId {
        if fields.iter().any(|(_, s)| *s == Self::BOTTOM) {
            return Self::BOTTOM;
        }
        fields.sort_by(|a, b| a.0.cmp(&b.0));
        self.add(Shape::Records([Row(fields.into())].into()))
    }

    /// How many values `id` holds, none past what a `u64` counts or where nothing bounds them
    pub fn count(&self, id: ShapeId) -> Option<u64> {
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
            Shape::Seq { .. } | Shape::Dynamic => None,
        }
    }

    fn product(&self, parts: impl Iterator<Item = ShapeId>) -> Option<u64> {
        parts
            .into_iter()
            .try_fold(1u64, |n, p| n.checked_mul(self.count(p)?))
    }

    /// Every value of `id`, none past `limit` of them
    pub fn list(&self, id: ShapeId, limit: usize) -> Option<Vec<CanonValue>> {
        if self.count(id)? > limit as u64 {
            return None;
        }
        let rows = |parts: &[ShapeId]| -> Option<Vec<Vec<CanonValue>>> {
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
                    let parts: Vec<ShapeId> = form.0.iter().map(|(_, s)| *s).collect();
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
            Shape::Seq { .. } | Shape::Dynamic => None,
        }
    }

    /// The members of `vs` once each in TLC's order, none where it orders no two of them
    pub fn sorted(&self, vs: Vec<CanonValue>) -> Option<Vec<CanonValue>> {
        CheckedSet::new(self.tree, vs)
            .ok()
            .map(|s| s.members().to_vec())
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
                    // a model value can stand for an empty cell beside an integer or
                    // record. keep the checked list even when operations need the arena
                    Some(vs)
                        if sort == Sort::Dynamic
                            && vs.len() <= 64
                            && vs.iter().any(|v| matches!(v.node(), Node::Model(_)))
                            && vs.iter().all(|v| match v.node() {
                                Node::Model(m) => m.model_type().is_none(),
                                Node::Int(_) => true,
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
                let listed = self
                    .list(elem, MAX_SET_BITS)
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
                let exact_parts: Option<Vec<ShapeId>> = exact.and_then(|e| match self.get(e) {
                    Shape::Tuple(ys) if ys.len() == xs.len() => Some(ys.to_vec()),
                    _ => None,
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
                    return dynamic;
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
                            && one_leaf(&range, &bounds) =>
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
fn one_leaf(sort: &Sort, bounds: &Bounds) -> bool {
    match (sort, bounds) {
        (Sort::Bool | Sort::Int, _) => true,
        (Sort::Str | Sort::Model | Sort::Variants(_), Bounds::FiniteDomain(_)) => true,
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
