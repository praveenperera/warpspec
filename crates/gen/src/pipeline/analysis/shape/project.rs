//! The storage a shape asks for, with what it cannot hold exactly

use std::collections::{BTreeMap, HashMap};

use warpspec_value::canon::{CanonValue, Node};

use super::list::shared_length;
use super::widen::STEP_SIZE;
use super::{Guessed, MAX_MAP_KEYS, MAX_SET_BITS, Maps, Shape, ShapeId, Shapes};
use crate::pipeline::specialize::sorts;
use crate::pipeline::types::{Bounds, SeqLength, Size, Slots, Sort};

/// Most bits of one packed leaf
const LEAF_BITS: usize = 64;

/// What a variable held before its shape was widened
#[derive(Clone, Copy)]
pub struct Seen {
    /// In the rounds no shape is widened in, whose integers tell where an open range starts
    pub exact: Option<ShapeId>,
    /// In the states of Init alone, whose sizes tell how large an open set or sequence starts
    pub first: Option<ShapeId>,
}

impl Seen {
    pub const NOTHING: Self = Self {
        exact: None,
        first: None,
    };

    /// The same part of both
    fn part(self, mut of: impl FnMut(ShapeId) -> Option<ShapeId>) -> Self {
        Self {
            exact: self.exact.and_then(&mut of),
            first: self.first.and_then(of),
        }
    }
}

impl Shapes<'_, Guessed> {
    /// The most members or elements a set or sequence of this shape has, where the shape tells. How
    /// many members a set could be drawn from does not tell that
    fn longest(&self, id: ShapeId) -> Option<u32> {
        let len = |v: &CanonValue| match v.node() {
            Node::Set(xs) | Node::Unsorted(xs) | Node::Seq(xs) => u32::try_from(xs.len()).ok(),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        };
        match self.get(id) {
            Shape::Value(v) => len(v),
            Shape::Atoms(vs) => vs.iter().filter_map(len).max(),
            Shape::Set { card: size, .. } | Shape::Seq { len: size, .. } => *size,
            Shape::Tuple(xs) => u32::try_from(xs.len()).ok(),
            Shape::Bottom
            | Shape::Int(_)
            | Shape::Records(_)
            | Shape::Fun { .. }
            | Shape::Map { .. }
            | Shape::Dynamic => None,
        }
    }

    /// The values the records of `id` have at the field `name`, where some have it
    fn field(&mut self, id: ShapeId, name: &str) -> Option<ShapeId> {
        let Shape::Records(rows) = self.get(id).clone() else {
            return None;
        };
        let values: Vec<ShapeId> = (rows.iter())
            .filter_map(|row| row.0.iter().find(|(n, _)| &**n == name))
            .map(|(_, s)| *s)
            .collect();
        (!values.is_empty()).then(|| self.join_all(values))
    }

    /// The sort and bounds a layout stores the values of `id` by, functions on several domains
    /// as `maps` says. Where a range, a length or a size is left open, `seen` tells the values
    /// known of
    pub fn project_with(&mut self, id: ShapeId, seen: Seen, maps: Maps) -> (Sort, Bounds) {
        let dynamic = (Sort::Dynamic, Bounds::Dynamic);
        let nothing = (Sort::Bottom, Bounds::None);
        let id = self.open(id);
        let seen = seen.part(|e| Some(self.open(e)));
        match self.get(id).clone() {
            Shape::Bottom => nothing,
            Shape::Value(_) | Shape::Dynamic => dynamic,
            Shape::Atoms(vs) => {
                if let Some(cols) = self.uniform_tuple(id) {
                    let tuple_shape = self.add(Shape::Tuple(cols));
                    return self.project_with(tuple_shape, seen, maps);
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
                        let longest = seen.first.and_then(|e| self.longest(e));
                        let seen_elem = seen.part(|e| match self.get(e).clone() {
                            Shape::Seq { elem, .. } => Some(elem),
                            Shape::Tuple(xs) if !xs.is_empty() => {
                                Some(self.join_all(xs.iter().copied()))
                            }
                            Shape::Atoms(_) if self.is_seq_like(e) => Some(self.run(e).0),
                            _ => None,
                        });
                        let (elem_sort, elem_bounds) = self.project_with(elem, seen_elem, maps);
                        let len = match (shared_length(&vs), &elem_sort) {
                            (Some(n), _) => SeqLength::Exactly(n),
                            (None, Sort::Bottom) => SeqLength::AtMost(Size::Within(0)),
                            (None, _) => SeqLength::AtMost(Size::of(len, longest)),
                        };
                        (
                            Sort::Seq(Box::new(elem_sort)),
                            Bounds::SeqLen {
                                len,
                                elem: Slots::alike(elem_bounds),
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
                let span = seen.exact.and_then(|e| self.span(e));
                let mut min =
                    s.lo.or_else(|| span.and_then(|x| x.lo))
                        .or(s.hi.map(|h| h.min(0)))
                        .unwrap_or(0);
                let mut max =
                    s.hi.or_else(|| span.and_then(|x| x.hi))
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
                let seen_elem = seen.part(|e| match self.get(e) {
                    Shape::Set { elem, .. } => Some(*elem),
                    _ => None,
                });
                let longest = seen.first.and_then(|e| self.longest(e));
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
                    match (self.project_with(elem, seen_elem, Maps::Interned), listed) {
                        // the ints of a set keep their range, which orders them as their universe
                        (shape @ (Sort::Int | Sort::Bottom, _), _) | (shape, None) => shape,
                        // mixed-length sequences keep their `SeqLen` form so lowering can still
                        // coerce fixed-length tuple sets into them without a mask universe mismatch
                        (shape @ (Sort::Seq(_), Bounds::SeqLen { .. }), Some(vs))
                            if shared_length(&vs).is_none() =>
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
                let max_len = match sort {
                    Sort::Bottom => Size::Within(0),
                    _ => Size::of(Some(max_len), longest),
                };
                (
                    Sort::Set(Box::new(sort)),
                    Bounds::SetCap {
                        max_len,
                        elem: Box::new(bounds),
                    },
                )
            }
            Shape::Seq { elem, len } => {
                let seen_elem = seen.part(|e| match self.get(e).clone() {
                    Shape::Seq { elem, .. } => Some(elem),
                    Shape::Tuple(xs) if !xs.is_empty() => Some(self.join_all(xs.iter().copied())),
                    _ => None,
                });
                let longest = seen.first.and_then(|e| self.longest(e));
                let (sort, bounds) = self.project_with(elem, seen_elem, maps);
                let most = match sort {
                    Sort::Bottom => Size::Within(0),
                    _ => Size::of(len, longest),
                };
                (
                    Sort::Seq(Box::new(sort)),
                    Bounds::SeqLen {
                        len: SeqLength::AtMost(most),
                        elem: Slots::alike(bounds),
                    },
                )
            }
            Shape::Tuple(xs) => {
                let parts_of = |this: &mut Self, e: ShapeId| {
                    let ys = this.uniform_tuple(e)?;
                    (ys.len() == xs.len()).then(|| ys.to_vec())
                };
                let parts: Vec<(Sort, Bounds)> = xs
                    .iter()
                    .enumerate()
                    .map(|(i, x)| {
                        let part = seen.part(|e| Some(parts_of(self, e)?[i]));
                        self.project_with(*x, part, maps)
                    })
                    .collect();
                if parts.iter().any(|(sort, _)| *sort == Sort::Bottom) {
                    return nothing;
                }
                if parts.windows(2).any(|w| w[0].0 != w[1].0) {
                    let (sorts, bounds) = parts.into_iter().unzip();
                    return (Sort::Tuple(sorts), Bounds::Tuple(bounds));
                }
                let elem = self.join_all(xs.iter().copied());
                let seen_elem = seen.part(|e| {
                    let ys = parts_of(self, e)?;
                    Some(self.join_all(ys.iter().copied()))
                });
                let (sort, bounds) = self.project_with(elem, seen_elem, maps);
                let own = parts.iter().map(|(_, b)| bounds.narrowed(b)).collect();
                let Ok(len) = u32::try_from(xs.len()) else {
                    return dynamic;
                };
                (
                    Sort::Seq(Box::new(sort)),
                    Bounds::SeqLen {
                        len: SeqLength::Exactly(len),
                        elem: Slots::each(bounds, own),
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
                let (mut sorts, mut bounds) = (BTreeMap::new(), BTreeMap::new());
                for (n, s) in fields {
                    let part = seen.part(|e| self.field(e, &n));
                    let (sort, bound) = self.project_with(s, part, maps);
                    if sort == Sort::Bottom {
                        return nothing;
                    }
                    sorts.insert(n.clone(), sort);
                    bounds.insert(n, bound);
                }
                (Sort::Record(sorts), Bounds::Record(bounds))
            }
            Shape::Fun { keys, range, own } => {
                let seen_range = seen.part(|e| match self.get(e) {
                    Shape::Fun { range, .. } | Shape::Map { range, .. } => Some(*range),
                    _ => None,
                });
                let dom = sorts::listed(&keys, self.symbols);
                let (range, bounds) = self.project_with(range, seen_range, maps);
                if range == Sort::Bottom {
                    return nothing;
                }
                let at: HashMap<&CanonValue, ShapeId> = (own.iter())
                    .flat_map(|own| keys.iter().zip(own.iter().copied()))
                    .collect();
                // neighbours mostly share their shape
                let mut told: HashMap<ShapeId, Bounds> = HashMap::new();
                let mut slot = |this: &mut Self, v: ShapeId| {
                    told.entry(v)
                        .or_insert_with(|| {
                            let (_, own) = this.project_with(v, seen_range, maps);
                            bounds.narrowed(&own)
                        })
                        .clone()
                };
                match self.sorted(keys.to_vec()) {
                    Some(sorted) if !sorts::has_dynamic(&dom) => {
                        let own = sorted
                            .iter()
                            .filter_map(|k| at.get(k).copied())
                            .map(|v| slot(self, v))
                            .collect::<Vec<_>>();
                        let range_bounds = match own.len() == sorted.len() {
                            true => Slots::each(bounds, own),
                            false => Slots::alike(bounds),
                        };
                        (
                            Sort::Function {
                                dom: Box::new(dom),
                                range: Box::new(range),
                            },
                            Bounds::Function {
                                keys: sorted,
                                range: range_bounds,
                            },
                        )
                    }
                    _ => dynamic,
                }
            }
            Shape::Map { keys, range } => {
                let seen_range = seen.part(|e| match self.get(e) {
                    Shape::Fun { range, .. } | Shape::Map { range, .. } => Some(*range),
                    _ => None,
                });
                let dom = sorts::listed(&keys, self.symbols);
                let (range, bounds) = self.project_with(range, seen_range, Maps::Interned);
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
