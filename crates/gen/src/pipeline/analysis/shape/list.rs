//! The values a shape holds, where they are few

use std::cmp::Ordering;

use warpspec_value::canon::{CanonValue, CheckedSet, Node, OpError, ops as canon};

use super::{Claim, Shape, ShapeId, Shapes};

/// Which sets of a shape's members a count of its values takes in
#[derive(Clone, Copy, PartialEq, Eq)]
enum Subsets {
    Every,
    /// Those no larger than the shape says
    OfKnownSize,
}

impl<'t, C: Claim> Shapes<'t, C> {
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

    /// How many values `id` holds at most, none past what a `u64` counts or where nothing bounds
    /// them. Every set of its members counts, whatever size a set may have
    ///
    /// Callers take a set's size from it. The few sets of a known size that many members make are
    /// still far more than any set of them holds, and a guess serves better
    pub fn count(&self, id: ShapeId<C>) -> Option<u64> {
        self.counted(id, Subsets::Every)
    }

    fn counted(&self, id: ShapeId<C>, sets: Subsets) -> Option<u64> {
        let count = |id: &ShapeId<C>| self.counted(*id, sets);
        let product = |n: u64, part: &ShapeId<C>| n.checked_mul(count(part)?);
        match self.get(id) {
            Shape::Bottom => Some(0),
            Shape::Value(_) => Some(1),
            Shape::Atoms(vs) => u64::try_from(vs.len()).ok(),
            Shape::Int(s) => {
                let (lo, hi) = s.lo.zip(s.hi)?;
                u64::try_from(hi.checked_sub(lo)?.checked_add(1)?).ok()
            }
            Shape::Set { elem, card } => {
                let card = card.filter(|_| sets == Subsets::OfKnownSize);
                subsets(count(elem)?, card)
            }
            Shape::Tuple(xs) => xs.iter().try_fold(1, product),
            Shape::Records(rows) => rows.iter().try_fold(0u64, |n, r| {
                n.checked_add(r.0.iter().map(|(_, s)| s).try_fold(1, product)?)
            }),
            Shape::Fun { keys, range, .. } => {
                count(range)?.checked_pow(u32::try_from(keys.len()).ok()?)
            }
            Shape::Map { keys, range } => count(range)?
                .checked_add(1)?
                .checked_pow(u32::try_from(keys.len()).ok()?),
            Shape::Seq { elem, len } if *len == Some(0) || *elem == Self::BOTTOM => Some(1),
            Shape::Seq { .. } | Shape::Dynamic => None,
        }
    }

    /// The sets of at most `most` of `members`
    fn up_to(&self, members: &[CanonValue], most: usize) -> Option<Vec<CanonValue>> {
        let mut out = vec![self.tree.set(Vec::new()).ok()?];
        // the picks of one size, each by the places of its members, and then of the next
        let mut picks: Vec<Vec<usize>> = vec![Vec::new()];
        for _ in 0..most {
            picks = (picks.iter())
                .flat_map(|pick| {
                    let from = pick.last().map_or(0, |last| last + 1);
                    (from..members.len()).map(move |i| [&pick[..], &[i]].concat())
                })
                .collect();
            for pick in &picks {
                let set = pick.iter().map(|i| members[*i].clone()).collect();
                out.push(self.tree.set(set).ok()?);
            }
        }
        Some(out)
    }

    /// Every value of `id`, none past `limit` of them
    pub fn list(&self, id: ShapeId<C>, limit: usize) -> Option<Vec<CanonValue>> {
        if self.counted(id, Subsets::OfKnownSize)? > limit as u64 {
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
            Shape::Set { card: Some(0), .. } => Some(vec![self.tree.set(Vec::new()).ok()?]),
            Shape::Set { elem, card } => {
                let all = self.tree.set(self.list(*elem, limit)?).ok()?;
                let Node::Set(members) = all.node() else {
                    return None;
                };
                let sets = match card.and_then(|n| usize::try_from(n).ok()) {
                    Some(most) if most < members.len() => {
                        self.tree.set(self.up_to(members, most)?).ok()?
                    }
                    _ => canon::subset::<_, OpError>(self.tree, &all).ok()?,
                };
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
            Shape::Fun { keys, range, .. } => rows(&vec![*range; keys.len()])?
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

/// Deduplicates and sorts canonical values in a total deterministic order
pub(super) fn canonical_values(mut vs: Vec<CanonValue>) -> Vec<CanonValue> {
    vs.sort_by(cmp_canon);
    vs.dedup();
    vs
}

/// Merges two already-canonical value slices in linear time
pub(super) fn merge_canonical_values(xs: &[CanonValue], ys: &[CanonValue]) -> Vec<CanonValue> {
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
pub(super) fn cmp_canon(a: &CanonValue, b: &CanonValue) -> Ordering {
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
            Node::Unsorted(_) => 8,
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
        (Node::Set(x), Node::Set(y))
        | (Node::Unsorted(x), Node::Unsorted(y))
        | (Node::Seq(x), Node::Seq(y)) => cmp_slice(x, y),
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

/// The length `vs` share, all of them sequences
pub(super) fn shared_length(vs: &[CanonValue]) -> Option<u32> {
    let length = |v: &CanonValue| match v.node() {
        Node::Seq(xs) => u32::try_from(xs.len()).ok(),
        Node::Bool(_)
        | Node::Int(_)
        | Node::Str(_)
        | Node::Model(_)
        | Node::Set(_)
        | Node::Unsorted(_)
        | Node::Rec(_)
        | Node::Fun(_) => None,
    };
    let first = length(vs.first()?)?;
    vs.iter().all(|v| length(v) == Some(first)).then_some(first)
}

/// How many sets of at most `most` members `n` values make, all their sets where nothing bounds
/// the members
fn subsets(n: u64, most: Option<u32>) -> Option<u64> {
    let most = most.map(u64::from).filter(|most| *most < n);
    let Some(most) = most else {
        return 1u64.checked_shl(u32::try_from(n).ok()?).filter(|_| n < 63);
    };
    let (mut all, mut picks) = (1u64, 1u64);
    for i in 0..most {
        picks = picks.checked_mul(n - i)? / (i + 1);
        all = all.checked_add(picks)?;
    }
    Some(all)
}
