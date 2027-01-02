//! The values two shapes share

use super::{Claim, JoinMode, Row, Shape, ShapeId, Shapes};

impl<'t, C: Claim> Shapes<'t, C> {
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
                    own: oa,
                },
                Shape::Fun {
                    keys: kb,
                    range: rb,
                    own: ob,
                },
            ) => {
                if ka != kb && (ka.len() != kb.len() || !ka.iter().all(|k| kb.contains(k))) {
                    return Self::BOTTOM;
                }
                let range = self.meet(ra, rb);
                if range == Self::BOTTOM && !ka.is_empty() {
                    return Self::BOTTOM;
                }
                let own = match ka == kb {
                    true => self.paired((ra, oa), (rb, ob), Self::meet),
                    false => None,
                };
                if own.as_ref().is_some_and(|own| own.contains(&Self::BOTTOM)) {
                    return Self::BOTTOM;
                }
                let met = self.ranged(ka, range, own);
                self.add(met)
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
                    own,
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
                    own,
                },
            ) => {
                if !ka.iter().all(|k| kb.contains(k)) {
                    return Self::BOTTOM;
                }
                let range = self.meet(ra, rb);
                if range == Self::BOTTOM && !ka.is_empty() {
                    return Self::BOTTOM;
                }
                let own = self.paired((ra, own), (rb, None), Self::meet);
                if own.as_ref().is_some_and(|own| own.contains(&Self::BOTTOM)) {
                    return Self::BOTTOM;
                }
                let met = self.ranged(ka, range, own);
                self.add(met)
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
}
