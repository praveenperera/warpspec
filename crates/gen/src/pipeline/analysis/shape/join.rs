//! The least shape that holds two

use std::cmp::Ordering;
use std::collections::HashSet;
use std::rc::Rc;

use warpspec_value::canon::{CanonValue, Node};

use super::list::{canonical_values, cmp_canon, merge_canonical_values};
use super::span::Span;
use super::{Claim, Guessed, JoinMode, MAX_ROWS, MAX_SET_BITS, Row, Shape, ShapeId, Shapes};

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

/// The span of `xs` where every one is an integer and there is one
fn integers(xs: &[CanonValue]) -> Option<Span> {
    let mut ints = xs.iter().map(|x| match x.node() {
        Node::Int(i) => Some(i64::from(i)),
        Node::Bool(_)
        | Node::Str(_)
        | Node::Model(_)
        | Node::Set(_)
        | Node::Unsorted(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => None,
    });
    let first = ints.next()??;
    let (lo, hi) = ints.try_fold((first, first), |(lo, hi), i| {
        i.map(|i| (lo.min(i), hi.max(i)))
    })?;
    Some(Span::new(lo, hi))
}

impl<'t, C: Claim> Shapes<'t, C> {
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
            Node::Set(xs) | Node::Unsorted(xs) => {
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
                let keys = kv.iter().map(|(k, _)| k.clone()).collect();
                let vals = kv.iter().map(|(_, x)| self.value(x.clone())).collect();
                let out = self.valued(keys, vals);
                self.opened.insert(id, out);
                return out;
            }
        };
        let out = self.add(shape);
        self.opened.insert(id, out);
        out
    }

    pub(in crate::pipeline::analysis) fn join_values(&mut self, xs: &[CanonValue]) -> ShapeId<C> {
        if let Some(span) = integers(xs) {
            return self.int(span);
        }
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

    pub(super) fn join_with(&mut self, a: ShapeId<C>, b: ShapeId<C>, mode: JoinMode) -> ShapeId<C> {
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
            (
                Shape::Fun {
                    keys,
                    range: x,
                    own: xs,
                },
                Shape::Fun {
                    keys: k,
                    range: y,
                    own: ys,
                },
            ) if keys == k => {
                let range = self.join_with(x, y, mode);
                let own = self.paired((x, xs), (y, ys), |s, x, y| s.join_with(x, y, mode));
                self.ranged(keys, range, own)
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
    pub(super) fn uniform_tuple(&mut self, id: ShapeId<C>) -> Option<Rc<[ShapeId<C>]>> {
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
    pub(super) fn join_row(&mut self, rows: &mut Vec<Row<C>>, row: &Row<C>, mode: JoinMode) {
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

    pub(super) fn told_apart(&self, a: &Row<C>, b: &Row<C>) -> bool {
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
    pub(super) fn canonicalize_rows(&mut self, rows: &mut Vec<Row<C>>, mode: JoinMode) {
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
}
