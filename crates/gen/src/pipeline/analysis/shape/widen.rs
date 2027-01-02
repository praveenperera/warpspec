//! A shape past which growth stops, and the cover a guess takes of a proof

use warpspec_value::canon::Node;

use super::span::Span;
use super::{Claim, Guessed, JoinMode, Row, Shape, ShapeId, Shapes};

/// The largest size a growing set or sequence is moved out to: a larger integer the model names
/// is more likely a value than a size, and room for that many members makes a state too wide
pub(super) const STEP_SIZE: u32 = 256;

impl<'t, C: Claim> Shapes<'t, C> {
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
            (
                Shape::Fun {
                    keys: was,
                    range: x,
                    own: xs,
                },
                Shape::Fun {
                    keys,
                    range: y,
                    own: ys,
                },
            ) => {
                let range = self.widen(x, y, steps);
                let own = match was == keys {
                    true => self.paired((x, xs), (y, ys), |s, x, y| s.widen(x, y, steps)),
                    false => None,
                };
                self.ranged(keys, range, own)
            }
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

    /// `x` with no end to any integer in it. Two integers that grow by turns open one side for
    /// each call of [`Self::widen`]
    pub fn unending(&mut self, x: ShapeId<C>) -> ShapeId<C> {
        let x = self.open(x);
        let shape = match self.get(x).clone() {
            Shape::Int(_) => Shape::Int(Span::OPEN),
            Shape::Set { elem, card } => Shape::Set {
                elem: self.unending(elem),
                card,
            },
            Shape::Seq { elem, len } => Shape::Seq {
                elem: self.unending(elem),
                len,
            },
            Shape::Tuple(xs) => Shape::Tuple(xs.iter().map(|x| self.unending(*x)).collect()),
            Shape::Records(rows) => {
                let mut rows: Vec<Row<C>> = (rows.iter())
                    .map(|row| {
                        let fields = row.0.iter();
                        Row(fields
                            .map(|(n, x)| (n.clone(), self.unending(*x)))
                            .collect())
                    })
                    .collect();
                self.canonicalize_rows(&mut rows, JoinMode::Standard);
                Shape::Records(rows.into())
            }
            Shape::Fun { keys, range, own } => {
                let range = self.unending(range);
                let own = own.map(|own| own.iter().map(|x| self.unending(*x)).collect());
                self.ranged(keys, range, own)
            }
            Shape::Map { keys, range } => Shape::Map {
                keys,
                range: self.unending(range),
            },
            shape @ (Shape::Bottom | Shape::Dynamic | Shape::Value(_) | Shape::Atoms(_)) => shape,
        };
        self.add(shape)
    }
}

impl Shapes<'_, Guessed> {
    /// Like [`Self::join`], but preserves finite integer endpoints when the other side is open
    pub fn cover(&mut self, a: ShapeId, b: ShapeId) -> ShapeId {
        self.join_with(a, b, JoinMode::KeepFinite)
    }
}
