//! Layout hints made wrong on purpose, for the tests that no hint decides an answer

use super::PipelineFacts;
use super::shape::{Row, Seen, Shape, ShapeId, Shapes, Span};

impl PipelineFacts<'_, '_> {
    /// The same facts with every hint replaced by a wrong one: for `seed` 0 the narrowest of
    /// its kind, and for any other a narrower or wider one or one of another kind
    pub fn misguess(mut self, seed: u64) -> Self {
        let hints = &mut self.hints;
        let mut draw = Draw(seed);
        for v in hints.vars.iter_mut().chain(&mut hints.view) {
            *v = draw.wrong(&mut hints.shapes, *v);
        }
        let seen = |v| Seen { exact: v, first: v };
        hints.seen = hints.vars.iter().map(|v| seen(Some(*v))).collect();
        hints.seen_view = seen(hints.view);
        self
    }
}

/// The choices one seed makes, the first of every list for seed 0
struct Draw(u64);

impl Draw {
    fn below(&mut self, n: u64) -> u64 {
        if self.0 == 0 {
            return 0;
        }
        // splitmix64, whose state only 2^64 steps take back to 0
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % n
    }

    fn size(&mut self, was: Option<u32>) -> Option<u32> {
        [Some(1), Some(0), Some(2), was, was, None][self.below(6) as usize]
    }

    fn wrong(&mut self, shapes: &mut Shapes<'_>, id: ShapeId) -> ShapeId {
        if self.below(24) == 23 {
            return self.alien(shapes);
        }
        let id = shapes.open(id);
        let shape = match shapes.get(id).clone() {
            Shape::Bottom | Shape::Value(_) | Shape::Dynamic => return self.alien(shapes),
            Shape::Atoms(vs) => {
                let kept = 1 + self.below(vs.len() as u64) as usize;
                Shape::Atoms(vs.iter().take(kept).cloned().collect())
            }
            Shape::Int(s) => {
                let lo = s.lo.or(s.hi).unwrap_or(0);
                Shape::Int(match self.below(6) {
                    0 => Span::new(lo, lo),
                    1 => Span::new(lo, lo.saturating_add(1)),
                    2 => Span::new(lo.saturating_add(1), lo.saturating_add(3)),
                    3 => Span::new(-3, lo),
                    4 => Span::OPEN,
                    _ => s,
                })
            }
            Shape::Set { elem, card } => Shape::Set {
                elem: self.wrong(shapes, elem),
                card: self.size(card),
            },
            Shape::Seq { elem, len } => Shape::Seq {
                elem: self.wrong(shapes, elem),
                len: self.size(len),
            },
            Shape::Tuple(xs) => Shape::Tuple(xs.iter().map(|x| self.wrong(shapes, *x)).collect()),
            Shape::Records(rows) => {
                let kept = 1 + self.below(rows.len() as u64) as usize;
                let mut row = |r: &Row| {
                    let field = |(n, x): &(_, ShapeId)| (Clone::clone(n), self.wrong(shapes, *x));
                    Row(r.0.iter().map(field).collect())
                };
                Shape::Records(rows.iter().take(kept).map(&mut row).collect())
            }
            Shape::Fun { keys, range, own } => {
                let kept = keys.len() - usize::from(keys.len() > 1 && self.below(8) == 7);
                let own = own.map(|own| {
                    let own = own.iter().take(kept);
                    own.map(|x| self.wrong(shapes, *x)).collect()
                });
                Shape::Fun {
                    keys: keys.iter().take(kept).cloned().collect(),
                    range: self.wrong(shapes, range),
                    own,
                }
            }
            Shape::Map { keys, range } => {
                let kept = 1 + self.below(keys.len() as u64) as usize;
                Shape::Map {
                    keys: keys.iter().take(kept).cloned().collect(),
                    range: self.wrong(shapes, range),
                }
            }
        };
        shapes.add(shape)
    }

    fn alien(&mut self, shapes: &mut Shapes<'_>) -> ShapeId {
        let int = shapes.add(Shape::Int(Span::new(0, 2)));
        match self.below(5) {
            0 => shapes.booleans(),
            1 => int,
            2 => shapes.set(int, Some(2)),
            3 => shapes.add(Shape::Seq {
                elem: int,
                len: Some(2),
            }),
            _ => shapes.add(Shape::Tuple([int, int].into())),
        }
    }
}
