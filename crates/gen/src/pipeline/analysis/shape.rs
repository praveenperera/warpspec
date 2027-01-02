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

mod join;
mod list;
mod meet;
mod ops;
mod orbit;
mod project;
mod span;
mod widen;

pub use self::project::Seen;

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::Hash;
use std::marker::PhantomData;
use std::rc::Rc;

use warpspec_value::canon::{CanonValue, Node, OpError, Tree, ops as canon};

pub(crate) use join::joined;
pub(crate) use project::text;
pub(crate) use span::Span;

/// Most members a universe a layout lists may have
pub(crate) const MAX_SET_BITS: usize = 4096;

/// Most keys a map's register tells the presence of
const MAX_MAP_KEYS: usize = 64;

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

/// The shape of a function's value at each of its keys by position, none where all share one
pub(crate) type OwnShapes<C> = Option<Rc<[ShapeId<C>]>>;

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
    /// Functions on exactly these keys, in TLC's order. `range` holds the value at every key, and
    /// `own` the value at each by position, where one is narrower than the others
    Fun {
        keys: Rc<[CanonValue]>,
        range: ShapeId<C>,
        own: OwnShapes<C>,
    },
    /// Functions, sequences and records on any of these keys
    Map {
        keys: Rc<[CanonValue]>,
        range: ShapeId<C>,
    },
    /// Values with no common form
    Dynamic,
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

    /// The sequences of at most `len` elements of shape `elem`
    pub fn sequence(&mut self, elem: ShapeId<C>, len: Option<u32>) -> ShapeId<C> {
        self.add(Shape::Seq { elem, len })
    }

    pub fn known(&self, id: ShapeId<C>) -> Option<&CanonValue> {
        match self.get(id) {
            Shape::Value(v) => Some(v),
            _ => None,
        }
    }

    /// The most members a set of shape `id` has, where its shape bounds them. Where a value of
    /// it may be no set the bound is never zero, which would call that value an empty set
    pub fn most(&mut self, id: ShapeId<C>) -> Option<u32> {
        self.most_of(id, true)
    }

    /// [`Self::most`] where the size of the set itself is known. How many members a set could be
    /// drawn from does not tell how many it holds, so a guessed size does not take that
    pub fn told(&mut self, id: ShapeId<C>) -> Option<u32> {
        self.most_of(id, false)
    }

    fn most_of(&mut self, id: ShapeId<C>, drawn: bool) -> Option<u32> {
        if let Some(Node::Set(xs)) = self.known(id).map(CanonValue::node) {
            return u32::try_from(xs.len()).ok();
        }
        let id = self.open(id);
        match *self.get(id) {
            Shape::Set { elem, card } => {
                let listed = match drawn {
                    true => self.count(elem).and_then(|n| u32::try_from(n).ok()),
                    false => None,
                };
                match (card, listed) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                }
            }
            Shape::Bottom => Some(0),
            Shape::Atoms(ref all) => {
                let sizes = all.iter().filter_map(|c| match c.node() {
                    Node::Set(xs) => Some(xs.len()),
                    _ => None,
                });
                u32::try_from(sizes.max()?.max(1)).ok()
            }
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
            return match canon::applied::<_, OpError>(self.tree, g, k) {
                Ok(Some(v)) => self.value(v),
                Ok(None) | Err(_) => Self::BOTTOM,
            };
        }
        let f = self.open(f);
        match self.get(f).clone() {
            Shape::Bottom => Self::BOTTOM,
            Shape::Fun {
                keys,
                own: Some(own),
                range,
            } => match self.positions(&keys, key) {
                Some(at) => self.join_all(at.into_iter().map(|i| own[i])),
                None => range,
            },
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
                                if let Ok(Some(x)) = canon::applied::<_, OpError>(self.tree, v, k) {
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
        self.valued(keys.into(), vals)
    }

    /// The functions whose value at each of `keys` is the shape beside it
    pub(super) fn valued(&mut self, keys: Rc<[CanonValue]>, vals: Vec<ShapeId<C>>) -> ShapeId<C> {
        let range = self.join_all(vals.iter().copied());
        let own = vals.iter().any(|v| *v != range).then(|| vals.into());
        self.add(Shape::Fun { keys, range, own })
    }

    /// The functions on `keys` with a value of `range` at each, and of `own` by position
    pub(super) fn ranged(
        &self,
        keys: Rc<[CanonValue]>,
        range: ShapeId<C>,
        own: Option<Vec<ShapeId<C>>>,
    ) -> Shape<C> {
        let own = own.filter(|own| own.iter().any(|v| *v != range));
        Shape::Fun {
            keys,
            range,
            own: own.map(Into::into),
        }
    }

    /// The shapes two functions on the same keys have at each, put together by `with`, none where
    /// neither tells its keys apart
    pub(super) fn paired(
        &mut self,
        (x, xs): (ShapeId<C>, OwnShapes<C>),
        (y, ys): (ShapeId<C>, OwnShapes<C>),
        mut with: impl FnMut(&mut Self, ShapeId<C>, ShapeId<C>) -> ShapeId<C>,
    ) -> Option<Vec<ShapeId<C>>> {
        let count = xs.as_ref().or(ys.as_ref())?.len();
        let at = |own: &OwnShapes<C>, all, i: usize| match own {
            Some(own) => own[i],
            None => all,
        };
        Some(
            (0..count)
                .map(|i| with(self, at(&xs, x, i), at(&ys, y, i)))
                .collect(),
        )
    }

    /// Where in `keys` a value of `key` may be, none where its shape lists no values
    pub(super) fn positions(&mut self, keys: &[CanonValue], key: ShapeId<C>) -> Option<Vec<usize>> {
        let held: HashSet<CanonValue> = self.list(key, MAX_SET_BITS)?.into_iter().collect();
        let at = (keys.iter().enumerate()).filter(|(_, k)| held.contains(k));
        Some(at.map(|(i, _)| i).collect())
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::types::{Bounds, Size, Sort};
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
            own: None,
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
        let (sort, bounds) = s.project_with(first, Seen::NOTHING, Maps::Stored);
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
        let (h_sort, h_bounds) = s.project_with(h_first, Seen::NOTHING, Maps::Stored);
        assert_eq!(h_sort, Sort::Seq(Box::new(Sort::Int)));
        assert!(matches!(
            h_bounds,
            Bounds::SeqLen {
                max_len: Size::Within(2),
                fixed: false,
                elem,
            } if matches!(&*elem, Bounds::IntRange { min: 1, max: 2, open_low: false, open_high: false })
        ));
    }

    #[test]
    fn a_shape_lists_no_set_past_its_most_members() {
        let tree = test_tree();
        let mut s: Shapes<'_> = Shapes::new(&tree);
        for n in 0..7 {
            let of = s.int(Span::new(1, n));
            let every = s.set(of, None);
            let all = s.list(every, 64).unwrap();
            assert_eq!(all.len(), 1 << n);
            for most in 0..8 {
                let some = s.set(of, Some(most));
                let few: Vec<CanonValue> = (all.iter())
                    .filter(|v| matches!(v.node(), Node::Set(xs) if xs.len() <= most as usize))
                    .cloned()
                    .collect();
                assert_eq!(s.count(some), Some(1 << n), "{n} {most}");
                assert_eq!(s.list(some, 64), Some(few), "{n} {most}");
            }
        }
        let pairs = s.int(Span::new(1, 4000));
        let pairs = s.set(pairs, Some(2));
        assert_eq!(s.list(pairs, 4096), None);
        // 9,901 possible sets say nothing of how many a set of them holds
        let one = s.int(Span::new(1, 9900));
        let one = s.set(one, Some(1));
        let many = s.set(one, None);
        assert_eq!(s.most(many), None);
        let ints = s.int(Span::new(0, 999));
        let (some, held) = (s.set(ints, None), s.set(ints, Some(40)));
        assert_eq!((s.most(some), s.told(some)), (Some(1000), None));
        assert_eq!(s.told(held), Some(40));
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
        let (sort, bounds) = s.project_with(joined, Seen::NOTHING, Maps::Stored);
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
            own: None,
        });
        let new_fun = s.add(Shape::Fun {
            keys: Rc::from([p1.clone()]),
            range: new_seq,
            own: None,
        });
        let widened_fun = s.widen(old_fun, new_fun, &[]);
        assert_eq!(
            s.get(widened_fun),
            &Shape::Fun {
                keys: Rc::from([p1]),
                range: widened_seq,
                own: None,
            }
        );
    }
}
