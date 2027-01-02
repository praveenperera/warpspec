//! What the pure operators give on shapes: every value the operator has on operands of these
//! shapes, where it has one, is in the shape it gives

use std::collections::HashSet;

use super::{Claim, MAX_SET_BITS, Row, Shape, ShapeId, Shapes, Span, joined, text};
use crate::pipeline::analysis::{BitCall, JavaPlan};
use crate::pipeline::types::BitOp;
use warpspec_sema::hir::{BuiltinId, JavaNative};
use warpspec_sema::overrides::BagCheck;
use warpspec_value::canon::method::ValueMethod;
use warpspec_value::canon::{CanonValue, Node, OpError, ops};

/// The sets among the values of a shape, as one shape of set would hold them
struct Sets<C> {
    elem: ShapeId<C>,
    card: Option<u32>,
}

impl<C: Claim> Shapes<'_, C> {
    /// The values of the built-in `b` on operands of `xs`
    pub fn builtin(&mut self, b: BuiltinId, xs: &[ShapeId<C>]) -> ShapeId<C> {
        use BuiltinId as B;
        if let Some(call) = BitCall::of(b, xs) {
            return self.bitwise(call);
        }
        if let Some(plan) = JavaPlan::of(b) {
            return self.java(plan, xs);
        }
        if let Some(vs) = self.known_all(xs)
            && let Some(v) = self.computed(b, &vs)
        {
            return self.value(v);
        }
        match (b, xs) {
            (B::Plus | B::Minus | B::Times | B::Div | B::Mod | B::Pow | B::Neg, _) => {
                let spans: Option<Vec<Span>> = xs.iter().map(|x| self.span(*x)).collect();
                match spans {
                    Some(spans) => self.int(arithmetic(b, &spans)),
                    None if xs.contains(&Shapes::BOTTOM) => Shapes::BOTTOM,
                    None => self.int(Span::OPEN),
                }
            }
            (B::Range, [lo, hi]) => {
                let lo = self.span(*lo).and_then(|s| s.lo);
                let hi = self.span(*hi).and_then(|s| s.hi);
                if lo.zip(hi).is_some_and(|(l, h)| l > h) {
                    return self.set(Shapes::BOTTOM, Some(0));
                }
                let elem = self.int(Span { lo, hi });
                self.set(elem, None)
            }
            (B::Union, [x, y]) => {
                let (Some(x), Some(y)) = (self.sets(*x), self.sets(*y)) else {
                    return Shapes::DYNAMIC;
                };
                let card = x.card.zip(y.card).and_then(|(n, m)| n.checked_add(m));
                let elem = self.join(x.elem, y.elem);
                self.set(elem, card)
            }
            (B::Intersect, [x, y]) => {
                let (a, b) = (self.elem(*x), self.elem(*y));
                let elem = self.meet(a, b);
                let card = self.most(*x).into_iter().chain(self.most(*y)).min();
                self.set(elem, card)
            }
            (B::SetMinus, [x, _]) => match self.sets(*x) {
                Some(x) => self.set(x.elem, x.card),
                None => Shapes::DYNAMIC,
            },
            (B::Subset, [x]) => {
                let set = match self.sets(*x) {
                    Some(x) => self.set(x.elem, x.card),
                    None => Shapes::DYNAMIC,
                };
                self.set(set, None)
            }
            (B::BigUnion, [x]) => {
                let sets = self.elem(*x);
                let elem = self.elem(sets);
                let card = self.most(*x).zip(self.most(sets));
                self.set(elem, card.and_then(|(n, m)| n.checked_mul(m)))
            }
            (B::Domain, [f]) => {
                let f = self.open(*f);
                let keys = match self.get(f).clone() {
                    Shape::Fun { keys, .. } => Some(keys.to_vec()),
                    Shape::Map { keys, .. } => {
                        let card = u32::try_from(keys.len()).ok();
                        let elem = self.join_values(&keys);
                        return self.set(elem, card);
                    }
                    Shape::Tuple(xs) => (1i32..)
                        .take(xs.len())
                        .map(|i| Some(self.tree.int(i)))
                        .collect(),
                    Shape::Seq { len: Some(0), .. } => {
                        return self.set(Shapes::BOTTOM, Some(0));
                    }
                    Shape::Seq { len, .. } => {
                        let elem = self.int(Span {
                            lo: Some(1),
                            hi: len.map(i64::from),
                        });
                        return self.set(elem, len);
                    }
                    Shape::Records(rows) => match &*rows {
                        [row] => (row.0.iter())
                            .map(|(n, _)| self.tree.str(self.tree.names().get(n)?).ok())
                            .collect(),
                        _ => {
                            let mut seen = HashSet::new();
                            let mut names = Vec::new();
                            for (n, _) in rows.iter().flat_map(|r| r.0.iter()) {
                                let Some(id) = self.tree.names().get(n) else {
                                    return self.set(Shapes::DYNAMIC, None);
                                };
                                let Ok(k) = self.tree.str(id) else {
                                    return self.set(Shapes::DYNAMIC, None);
                                };
                                if seen.insert(k.clone()) {
                                    names.push(k);
                                }
                            }
                            let card = rows
                                .iter()
                                .map(|r| r.0.len())
                                .max()
                                .and_then(|n| u32::try_from(n).ok());
                            let elem = self.join_values(&names);
                            return self.set(elem, card);
                        }
                    },
                    Shape::Atoms(vs) => {
                        let mut dedup = HashSet::new();
                        let mut seen = Vec::new();
                        let mut max_seq_len: usize = 0;
                        let mut min_seq_len: Option<usize> = None;
                        let mut all_seq = !vs.is_empty();
                        let mut card: Option<u32> = Some(0);
                        let mut saw_fcn = false;
                        for v in vs.iter() {
                            match v.node() {
                                Node::Seq(xs) => {
                                    saw_fcn = true;
                                    let len = xs.len();
                                    max_seq_len = max_seq_len.max(len);
                                    min_seq_len = Some(min_seq_len.map_or(len, |cur| cur.min(len)));
                                    card = card.zip(u32::try_from(len).ok()).map(|(a, b)| a.max(b));
                                }
                                Node::Rec(fs) => {
                                    all_seq = false;
                                    saw_fcn = true;
                                    card = card
                                        .zip(u32::try_from(fs.len()).ok())
                                        .map(|(a, b)| a.max(b));
                                    for (n, _) in fs {
                                        let Some(id) = self.tree.names().get(n.as_str()) else {
                                            return self.set(Shapes::DYNAMIC, None);
                                        };
                                        let Ok(k) = self.tree.str(id) else {
                                            return self.set(Shapes::DYNAMIC, None);
                                        };
                                        if dedup.insert(k.clone()) {
                                            seen.push(k);
                                        }
                                    }
                                }
                                Node::Fun(kv) => {
                                    all_seq = false;
                                    saw_fcn = true;
                                    card = card
                                        .zip(u32::try_from(kv.len()).ok())
                                        .map(|(a, b)| a.max(b));
                                    for (k, _) in kv {
                                        if dedup.insert(k.clone()) {
                                            seen.push(k.clone());
                                        }
                                    }
                                }
                                Node::Str(_) => return self.set(Shapes::DYNAMIC, None),
                                _ => {
                                    all_seq = false;
                                }
                            }
                        }
                        if all_seq
                            && saw_fcn
                            && min_seq_len == Some(max_seq_len)
                            && max_seq_len <= MAX_SET_BITS
                        {
                            (1i32..)
                                .take(max_seq_len)
                                .map(|i| Some(self.tree.int(i)))
                                .collect()
                        } else if saw_fcn {
                            let seq_elem = if max_seq_len > 0 {
                                let Ok(hi) = i64::try_from(max_seq_len) else {
                                    return self.set(Shapes::DYNAMIC, None);
                                };
                                self.int(Span::new(1, hi))
                            } else {
                                Shapes::BOTTOM
                            };
                            let other_elem = self.join_values(&seen);
                            let elem = self.join(seq_elem, other_elem);
                            return self.set(elem, card);
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                match keys.map(|k| self.tree.set(k)) {
                    Some(Ok(v)) => self.value(v),
                    Some(Err(_)) | None => self.set(Shapes::DYNAMIC, None),
                }
            }
            (B::Boolean, _) => {
                let elem = self.booleans();
                self.set(elem, Some(2))
            }
            (B::Nat, _) => {
                let elem = self.int(Span {
                    lo: Some(0),
                    hi: None,
                });
                self.set(elem, None)
            }
            (B::IntSet, _) => {
                let elem = self.int(Span::OPEN);
                self.set(elem, None)
            }
            (B::Seq, [x]) => {
                let elem = self.elem(*x);
                let seq = self.add(Shape::Seq { elem, len: None });
                self.set(seq, None)
            }
            (B::Len | B::Cardinality, [x]) => {
                let x = self.open(*x);
                let hi = match self.get(x).clone() {
                    Shape::Seq { len, .. } => len.map(i64::from),
                    Shape::Tuple(xs) => {
                        let n = i64::try_from(xs.len()).unwrap_or(i64::MAX);
                        return self.int(Span::new(n, n));
                    }
                    Shape::Set { elem, card } => {
                        let listed = self.count(elem).and_then(|n| i64::try_from(n).ok());
                        match (card.map(i64::from), listed) {
                            (Some(a), Some(b)) => Some(a.min(b)),
                            (a, b) => a.or(b),
                        }
                    }
                    Shape::Atoms(vs) => {
                        let mut lo: Option<i64> = None;
                        let mut hi: Option<i64> = None;
                        let mut all_seq = b == B::Len && !vs.is_empty();
                        for v in vs.iter() {
                            let n = match (b, v.node()) {
                                (B::Len, Node::Seq(xs)) | (B::Cardinality, Node::Set(xs)) => {
                                    i64::try_from(xs.len()).ok()
                                }
                                (B::Len, Node::Str(s)) => {
                                    all_seq = false;
                                    i64::try_from(s.as_str().encode_utf16().count()).ok()
                                }
                                _ => {
                                    all_seq = false;
                                    None
                                }
                            };
                            if let Some(n) = n {
                                lo = Some(lo.map_or(n, |cur| cur.min(n)));
                                hi = Some(hi.map_or(n, |cur| cur.max(n)));
                            }
                        }
                        if all_seq
                            && let (Some(l), Some(h)) = (lo, hi)
                            && l == h
                        {
                            return self.int(Span::new(l, h));
                        }
                        hi
                    }
                    _ => None,
                };
                self.int(Span { lo: Some(0), hi })
            }
            (B::Head, [x]) => {
                if *x == Shapes::BOTTOM {
                    return Shapes::BOTTOM;
                }
                self.run(*x).0
            }
            (B::Tail, [x]) => {
                if *x == Shapes::BOTTOM {
                    return Shapes::BOTTOM;
                }
                if self.may_be_str(*x) {
                    return Shapes::DYNAMIC;
                }
                let opened = self.open(*x);
                if let Shape::Atoms(vs) = self.get(opened).clone()
                    && vs.len() <= 64
                {
                    let mut out = Vec::new();
                    for v in vs.iter() {
                        if let Node::Seq(xs) = v.node()
                            && !xs.is_empty()
                            && let Ok(tail) = self.tree.seq(xs[1..].to_vec())
                        {
                            out.push(tail);
                        }
                    }
                    return self.join_values(&out);
                }
                let (elem, len) = self.run(*x);
                self.add(Shape::Seq {
                    elem,
                    len: len.map(|n| n.saturating_sub(1)),
                })
            }
            (B::SubSeq, [x, bounds @ ..]) => {
                if xs.contains(&Shapes::BOTTOM) {
                    return Shapes::BOTTOM;
                }
                if self.may_be_str(*x) {
                    return Shapes::DYNAMIC;
                }
                let exact = |s: Span| s.lo.filter(|_| s.lo == s.hi);
                if let [m, n] = bounds
                    && let (Some(lo), Some(hi)) =
                        (self.span(*m).and_then(exact), self.span(*n).and_then(exact))
                {
                    let opened = self.open(*x);
                    if let Shape::Atoms(vs) = self.get(opened).clone()
                        && vs.len() <= 64
                    {
                        let out = vs
                            .iter()
                            .filter_map(|v| {
                                let Node::Seq(elems) = v.node() else {
                                    return None;
                                };
                                let slice = if lo > hi {
                                    Vec::new()
                                } else {
                                    let start = usize::try_from(lo.checked_sub(1)?).ok()?;
                                    let end = usize::try_from(hi).ok()?;
                                    elems.get(start..end)?.to_vec()
                                };
                                self.tree.seq(slice).ok()
                            })
                            .collect::<Vec<_>>();
                        return self.join_values(&out);
                    }
                    let max_len = match self.get(opened) {
                        Shape::Tuple(es) => i64::try_from(es.len()).ok(),
                        Shape::Seq { len: Some(n), .. } => Some(i64::from(*n)),
                        _ => None,
                    };
                    if lo <= hi && max_len.is_some_and(|len| lo < 1 || hi > len) {
                        return Shapes::BOTTOM;
                    }
                }
                let (elem, len) = self.run(*x);
                self.add(Shape::Seq { elem, len })
            }
            (B::Append, [x, y]) => {
                if *x == Shapes::BOTTOM || *y == Shapes::BOTTOM {
                    return Shapes::BOTTOM;
                }
                let (elem, len) = self.run(*x);
                let elem = self.join(elem, *y);
                self.add(Shape::Seq {
                    elem,
                    len: len.and_then(|n| n.checked_add(1)),
                })
            }
            (B::Concat, [x, y]) => {
                if *x == Shapes::BOTTOM || *y == Shapes::BOTTOM {
                    return Shapes::BOTTOM;
                }
                if self.may_be_str(*x) && self.may_be_str(*y) {
                    return Shapes::DYNAMIC;
                }
                let ((a, n), (b, m)) = (self.run(*x), self.run(*y));
                let elem = self.join(a, b);
                self.add(Shape::Seq {
                    elem,
                    len: n.zip(m).and_then(|(n, m)| n.checked_add(m)),
                })
            }
            (B::ColonGt, [k, v]) => {
                let Some(keys) = self.list(*k, MAX_SET_BITS) else {
                    return Shapes::DYNAMIC;
                };
                match keys.len() {
                    1 => self.function(keys, vec![*v]),
                    _ => self.map(keys, *v),
                }
            }
            (B::Java(JavaNative::BagCup), [a, b]) => {
                let (Some(l), Some(r)) = (self.graph(*a), self.graph(*b)) else {
                    return Shapes::DYNAMIC;
                };
                let keys = joined(l.keys.clone(), &r.keys);
                let count = self.int(Span::new(1, i32::MAX.into()));
                self.map(keys, count)
            }
            // the left function gives the value at a key both have
            (B::AtAt, [f, g]) => {
                let (Some(l), Some(r)) = (self.graph(*f), self.graph(*g)) else {
                    return Shapes::DYNAMIC;
                };
                let keys = joined(l.keys.clone(), &r.keys);
                if !(l.exact && r.exact) {
                    let range = self.join(l.range, r.range);
                    return self.map(keys, range);
                }
                let Some(keys) = self.sorted(keys) else {
                    return Shapes::DYNAMIC;
                };
                let vals = keys.iter().map(|k| {
                    let key = self.value(k.clone());
                    self.apply(if l.keys.contains(k) { *f } else { *g }, key)
                });
                let vals = vals.collect();
                self.function(keys, vals)
            }
            (B::Print, [_, v]) | (B::TlcEval, [v]) => *v,
            // the source body gives the same function or set as the Java method
            (B::BagMethod(BagCheck::Set | BagCheck::Function | BagCheck::Difference), [.., v]) => {
                *v
            }
            // TLC gives a lone bag or count back unread where the source body would fail
            (B::BagMethod(BagCheck::Union), _) => Shapes::DYNAMIC,
            (B::TlcGet, _) => match C::REGISTER {
                Some(span) => self.int(span),
                None => Shapes::DYNAMIC,
            },
            (
                B::Lt
                | B::Gt
                | B::Le
                | B::Ge
                | B::Subseteq
                | B::IsFiniteSet
                | B::PrintT
                | B::Assert
                | B::TlcSet,
                _,
            ) => self.booleans(),
            _ => Shapes::DYNAMIC,
        }
    }

    /// What the Java method of `plan` computes of operands of the shapes `xs`, which passed its
    /// checks
    pub(in crate::pipeline) fn java(&mut self, plan: JavaPlan, xs: &[ShapeId<C>]) -> ShapeId<C> {
        let Some(&x) = xs.first() else {
            return Shapes::DYNAMIC;
        };
        match plan {
            JavaPlan::Contains | JavaPlan::SubBag => self.booleans(),
            JavaPlan::Find { .. } => {
                let (_, len) = self.run(x);
                self.up_to(len)
            }
            JavaPlan::Count => {
                let most = self.most(x);
                self.up_to(most)
            }
            JavaPlan::List => {
                let (elem, len) = (self.elem(x), self.most(x));
                self.add(Shape::Seq { elem, len })
            }
            JavaPlan::Sort | JavaPlan::RemoveFirst | JavaPlan::RemoveMatch => {
                let (elem, len) = self.run(x);
                self.add(Shape::Seq { elem, len })
            }
            // a count no other key shares is copied, of any kind
            JavaPlan::BagImage => Shapes::DYNAMIC,
            JavaPlan::Value(method) => self.method(method, x),
        }
    }

    /// The numbers from 0 to `most`
    fn up_to(&mut self, most: Option<u32>) -> ShapeId<C> {
        self.int(Span::new(0, most.map_or(i32::MAX.into(), i64::from)))
    }

    /// What `method` gives for a value of the shape `x`
    pub(in crate::pipeline) fn method(&mut self, method: ValueMethod, x: ShapeId<C>) -> ShapeId<C> {
        match method {
            ValueMethod::StronglyConnected | ValueMethod::InStrings => self.booleans(),
            ValueMethod::SetToSeqs => {
                let (elem, len) = (self.elem(x), self.most(x));
                let order = self.add(Shape::Seq { elem, len });
                let card = len.and_then(|n| (1..=n).try_fold(1, u32::checked_mul));
                self.add(Shape::Set { elem: order, card })
            }
            ValueMethod::LongestCommonPrefix => {
                let seq = self.elem(x);
                if self.may_be_str(seq) {
                    return Shapes::DYNAMIC;
                }
                let (elem, len) = self.run(seq);
                self.add(Shape::Seq { elem, len })
            }
            ValueMethod::ConnectedComponents => {
                let node = self
                    .tree
                    .names()
                    .get("node")
                    .and_then(|n| self.tree.str(n).ok());
                let Some(node) = node.map(|n| self.value(n)) else {
                    return Shapes::DYNAMIC;
                };
                let nodes = self.apply(x, node);
                let (elem, card) = (self.elem(nodes), self.most(nodes));
                let part = self.add(Shape::Set { elem, card });
                self.add(Shape::Set { elem: part, card })
            }
            ValueMethod::DyadicReduce | ValueMethod::ToString => Shapes::DYNAMIC,
        }
    }

    /// The sets among the values of `id`, none where its shape does not tell them. Another
    /// value among them is no operand of a set operator, which fails on it
    fn sets(&mut self, id: ShapeId<C>) -> Option<Sets<C>> {
        let id = self.open(id);
        match self.get(id).clone() {
            Shape::Bottom => Some(Sets {
                elem: Shapes::BOTTOM,
                card: Some(0),
            }),
            Shape::Set { elem, card } => Some(Sets { elem, card }),
            Shape::Atoms(vs) => {
                let sets = vs.iter().filter_map(|v| match v.node() {
                    Node::Set(xs) => Some(xs),
                    _ => None,
                });
                let mut seen = HashSet::new();
                let mut elems = Vec::new();
                let mut most = 0;
                for xs in sets {
                    most = most.max(xs.len());
                    elems.extend(xs.iter().filter(|x| seen.insert((*x).clone())).cloned());
                }
                Some(Sets {
                    elem: self.join_values(&elems),
                    card: u32::try_from(most).ok(),
                })
            }
            Shape::Value(_)
            | Shape::Int(_)
            | Shape::Seq { .. }
            | Shape::Tuple(_)
            | Shape::Records(_)
            | Shape::Fun { .. }
            | Shape::Map { .. }
            | Shape::Dynamic => None,
        }
    }

    /// The functions of `f` with the value at `key` one of `new`
    pub fn updated(&mut self, f: ShapeId<C>, key: ShapeId<C>, new: ShapeId<C>) -> ShapeId<C> {
        if let (Some(g), Some(k), Some(v)) = (self.known(f), self.known(key), self.known(new)) {
            let updated = ops::except::<_, OpError>(self.tree, g, k, v);
            return match updated {
                Ok(v) => self.value(v),
                Err(OpError::Tlc(_) | OpError::Decline(_)) => f,
                Err(OpError::Stop(_)) => Shapes::DYNAMIC,
            };
        }
        let f = self.open(f);
        let shape = match self.get(f).clone() {
            Shape::Fun { keys, range } => Shape::Fun {
                keys,
                range: self.join(range, new),
            },
            Shape::Map { keys, range } => Shape::Map {
                keys,
                range: self.join(range, new),
            },
            Shape::Seq { elem, len } => Shape::Seq {
                elem: self.join(elem, new),
                len,
            },
            Shape::Tuple(xs) => {
                let span = self.span(key).unwrap_or(Span::OPEN);
                let one = span.lo.filter(|_| span.lo == span.hi);
                Shape::Tuple(
                    (1i64..)
                        .zip(xs.iter())
                        .map(|(i, x)| match one {
                            Some(k) if k == i => new,
                            Some(_) => *x,
                            None => self.join(*x, new),
                        })
                        .collect(),
                )
            }
            Shape::Records(rows) => {
                let at = self.known(key).and_then(text);
                let rows = rows.iter().map(|row| {
                    let fields = row.0.iter().map(|(n, s)| {
                        let s = match &at {
                            Some(t) if **t == **n => new,
                            Some(_) => *s,
                            None => self.join(*s, new),
                        };
                        (n.clone(), s)
                    });
                    Row(fields.collect())
                });
                Shape::Records(rows.collect())
            }
            Shape::Atoms(vs) => {
                if let Some(ks) = self.list(key, 64) {
                    let mut kept = Vec::new();
                    let mut hit = Vec::new();
                    for v in vs.iter() {
                        if !matches!(v.node(), Node::Seq(_) | Node::Rec(_) | Node::Fun(_)) {
                            continue;
                        }
                        let mut keep = false;
                        for k in &ks {
                            match ops::except_value::<_, OpError>(self.tree, v, k) {
                                Ok(None) | Err(OpError::Decline(_)) => keep = true,
                                Ok(Some(_)) => hit.push((v, k)),
                                Err(OpError::Tlc(_)) => {}
                                Err(OpError::Stop(_)) => return Shapes::DYNAMIC,
                            }
                        }
                        if keep {
                            kept.push(v.clone());
                        }
                    }
                    if hit.is_empty() || new == Shapes::BOTTOM {
                        return self.join_values(&kept);
                    }
                    if let Some(ns) = self.list(new, 64)
                        && hit.len().saturating_mul(ns.len()) <= 64
                    {
                        let mut out = kept;
                        for (v, k) in hit {
                            for n in &ns {
                                match ops::except::<_, OpError>(self.tree, v, k, n) {
                                    Ok(updated) => out.push(updated),
                                    Err(_) => return Shapes::DYNAMIC,
                                }
                            }
                        }
                        return self.join_values(&out);
                    }
                }
                if self.is_seq_like(f) {
                    let (elem, len) = self.run(f);
                    Shape::Seq {
                        elem: self.join(elem, new),
                        len,
                    }
                } else {
                    Shape::Dynamic
                }
            }
            Shape::Bottom => Shape::Bottom,
            _ => Shape::Dynamic,
        };
        self.add(shape)
    }

    /// The same bounds size the state layout and describe values in registers
    pub(in crate::pipeline) fn bitwise(&mut self, call: BitCall<'_, ShapeId<C>>) -> ShapeId<C> {
        let known = |&id: &ShapeId<C>| ops::as_int(self.tree, self.known(id)?).ok();
        let upper = |&id: &ShapeId<C>| {
            let span = self.span(id)?;
            (span.lo? >= 0).then_some(span.hi?)
        };
        // the input is at most i32::MAX, so the next bit fits in i64
        let mask = |hi: i64| (1_i64 << (i64::BITS - hi.leading_zeros())) - 1;
        let full = Span::new(i32::MIN.into(), i32::MAX.into());
        let span = match call {
            BitCall::Not(x) => {
                if let Some(x) = known(x) {
                    // Java masks the shift distance to five bits, including when it is -1
                    let mask = i32::MAX.wrapping_shr(x.leading_zeros().wrapping_sub(1));
                    return self.value(self.tree.int(!x & mask));
                }
                Span::new(0, upper(x).map_or(i32::MAX.into(), mask))
            }
            BitCall::Binary(op, x, y) => {
                if let (Some(x), Some(y)) = (known(x), known(y)) {
                    let n = match op {
                        BitOp::And => x & y,
                        BitOp::Or => x | y,
                        BitOp::Xor => x ^ y,
                        BitOp::ShiftRight => x
                            .cast_unsigned()
                            .wrapping_shr(y.cast_unsigned())
                            .cast_signed(),
                    };
                    return self.value(self.tree.int(n));
                }
                match (op, upper(x), upper(y)) {
                    (BitOp::And, a, b) => a
                        .into_iter()
                        .chain(b)
                        .min()
                        .map_or(full, |hi| Span::new(0, hi)),
                    (BitOp::Or | BitOp::Xor, Some(a), Some(b)) => Span::new(0, mask(a.max(b))),
                    (BitOp::ShiftRight, Some(a), _) => Span::new(0, a),
                    _ => full,
                }
            }
        };
        self.int(span)
    }

    fn known_all(&self, xs: &[ShapeId<C>]) -> Option<Vec<CanonValue>> {
        xs.iter().map(|x| self.known(*x).cloned()).collect()
    }

    fn may_be_str(&self, id: ShapeId<C>) -> bool {
        match self.get(id) {
            Shape::Value(v) => matches!(v.node(), Node::Str(_)),
            Shape::Atoms(vs) => vs.iter().any(|v| matches!(v.node(), Node::Str(_))),
            Shape::Dynamic => true,
            Shape::Bottom
            | Shape::Int(_)
            | Shape::Set { .. }
            | Shape::Seq { .. }
            | Shape::Tuple(_)
            | Shape::Records(_)
            | Shape::Fun { .. }
            | Shape::Map { .. } => false,
        }
    }

    /// The element and the greatest length of the sequences `x` holds
    pub fn run(&mut self, x: ShapeId<C>) -> (ShapeId<C>, Option<u32>) {
        let x = self.open(x);
        match self.get(x).clone() {
            Shape::Seq { elem, len } => (elem, len),
            Shape::Tuple(xs) => (
                self.join_all(xs.iter().copied()),
                u32::try_from(xs.len()).ok(),
            ),
            Shape::Atoms(vs) => {
                if vs.is_empty() || vs.iter().any(|v| !matches!(v.node(), Node::Seq(_))) {
                    return (Shapes::DYNAMIC, None);
                }
                let mut elems = Vec::new();
                let mut max_len: Option<u32> = Some(0);
                for v in vs.iter() {
                    if let Node::Seq(xs) = v.node() {
                        max_len = max_len
                            .zip(u32::try_from(xs.len()).ok())
                            .map(|(a, b)| a.max(b));
                        elems.extend(xs.iter().cloned());
                    }
                }
                (self.join_values(&elems), max_len)
            }
            Shape::Bottom => (Shapes::BOTTOM, Some(0)),
            _ => (Shapes::DYNAMIC, None),
        }
    }

    /// The value of a pure built-in on known operands, none where it has another rule
    fn computed(&self, b: BuiltinId, xs: &[CanonValue]) -> Option<CanonValue> {
        use BuiltinId as B;
        let t = self.tree;
        let int = |i: usize| ops::as_int(t, xs.get(i)?).ok().map(i64::from);
        let compared = |f: fn(&i64, &i64) -> bool| Some(t.bool(f(&int(0)?, &int(1)?)));
        let count = |n: usize| i32::try_from(n).ok().map(|n| t.int(n));
        match (b, xs) {
            (B::Lt, [_, _]) => compared(i64::lt),
            (B::Le, [_, _]) => compared(i64::le),
            (B::Gt, [_, _]) => compared(i64::gt),
            (B::Ge, [_, _]) => compared(i64::ge),
            (B::Range, [_, _]) => {
                let (lo, hi) = (int(0)?, int(1)?);
                if hi.checked_sub(lo)? >= MAX_SET_BITS as i64 {
                    return None;
                }
                let xs = (lo..=hi).map(|i| i32::try_from(i).ok().map(|i| t.int(i)));
                t.set(xs.collect::<Option<_>>()?).ok()
            }
            (B::Union, [x, y]) => ops::union::<_, OpError>(t, x, y).ok(),
            (B::Intersect, [x, y]) => ops::intersect::<_, OpError>(t, x, y).ok(),
            (B::SetMinus, [x, y]) => ops::diff::<_, OpError>(t, x, y).ok(),
            (B::Subseteq, [x, y]) => {
                (ops::is_subseteq::<_, OpError>(t, x, y).ok()).map(|b| t.bool(b))
            }
            (B::Subset, [x]) if matches!(x.node(), Node::Set(xs) if xs.len() <= 12) => {
                ops::subset::<_, OpError>(t, x).ok()
            }
            (B::BigUnion, [x]) => ops::big_union::<_, OpError>(t, x).ok(),
            (B::Domain, [x]) => ops::domain::<_, OpError>(t, x).ok(),
            (B::Cardinality, [x]) => count(ops::cardinality(t, x).ok()?),
            (B::Len, [x]) => count(ops::len(t, x).ok()?),
            (B::Head, [x]) => ops::head::<_, OpError>(t, x).ok(),
            (B::Tail, [x]) => ops::tail::<_, OpError>(t, x).ok(),
            (B::Append, [x, y]) if ops::len(t, x).ok()? < MAX_SET_BITS => {
                ops::append::<_, OpError>(t, x, y).ok()
            }
            (B::Concat, [x, y]) if ops::len(t, x).ok()? + ops::len(t, y).ok()? <= MAX_SET_BITS => {
                ops::concat::<_, OpError>(t, x, y).ok()
            }
            (B::ColonGt, [x, y]) => t.function(vec![(x.clone(), y.clone())]).ok(),
            (B::AtAt, [x, y]) => ops::merge_fcn::<_, OpError>(t, x, y).ok(),
            _ => None,
        }
    }
}

fn arithmetic(b: BuiltinId, xs: &[Span]) -> Span {
    use BuiltinId as B;
    let both = |a: Option<i64>, b: Option<i64>, f: fn(i64, i64) -> Option<i64>| {
        a.zip(b).and_then(|(a, b)| f(a, b))
    };
    let corners = |x: Span, y: Span, f: fn(i64, i64) -> Option<i64>| -> Span {
        let all = [(x.lo, y.lo), (x.lo, y.hi), (x.hi, y.lo), (x.hi, y.hi)];
        let all: Option<Vec<i64>> = all.into_iter().map(|(a, b)| both(a, b, f)).collect();
        match all.as_deref() {
            Some([first, rest @ ..]) => Span::new(
                rest.iter().fold(*first, |a, b| a.min(*b)),
                rest.iter().fold(*first, |a, b| a.max(*b)),
            ),
            Some([]) | None => Span::OPEN,
        }
    };
    match (b, xs) {
        (B::Plus, [x, y]) => Span {
            lo: both(x.lo, y.lo, i64::checked_add),
            hi: both(x.hi, y.hi, i64::checked_add),
        },
        (B::Minus, [x, y]) => Span {
            lo: both(x.lo, y.hi, i64::checked_sub),
            hi: both(x.hi, y.lo, i64::checked_sub),
        },
        (B::Neg, [x]) => Span {
            lo: x.hi.and_then(i64::checked_neg),
            hi: x.lo.and_then(i64::checked_neg),
        },
        (B::Times, [x, y]) if x.lo.is_some_and(|l| l >= 0) && y.lo.is_some_and(|l| l >= 0) => {
            Span {
                lo: both(x.lo, y.lo, i64::checked_mul),
                hi: both(x.hi, y.hi, i64::checked_mul),
            }
        }
        (B::Times, [x, y]) => corners(*x, *y, i64::checked_mul),
        (B::Div, [x, y]) if y.lo.is_some_and(|l| l > 0) => corners(*x, *y, checked_div_floor),
        (B::Div, [x, y]) if y.lo == Some(0) && y.hi.is_some_and(|h| h > 0) => corners(
            *x,
            Span {
                lo: Some(1),
                hi: y.hi,
            },
            checked_div_floor,
        ),
        (B::Div, [x, y]) if y.hi.is_some_and(|h| h < 0) => corners(*x, *y, checked_div_floor),
        (B::Div, [x, y]) if y.hi == Some(0) && y.lo.is_some_and(|l| l < 0) => corners(
            *x,
            Span {
                lo: y.lo,
                hi: Some(-1),
            },
            checked_div_floor,
        ),
        (B::Mod, [_, y]) if y.hi.is_some_and(|h| h > 0) => Span {
            lo: Some(0),
            hi: y.hi.and_then(|h| h.checked_sub(1)),
        },
        _ => Span::OPEN,
    }
}

/// Floor division matching TLA+ / TLC `\div` for all signs of dividend and divisor
fn checked_div_floor(a: i64, b: i64) -> Option<i64> {
    let q = a.checked_div(b)?;
    let r = a.checked_rem(b)?;
    if r != 0 && (a ^ b) < 0 {
        q.checked_sub(1)
    } else {
        Some(q)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::analysis::shape::{Guessed, Proven, ProvenShape, ProvenShapes};
    use warpspec_value::canon::{NameTable, Tree};

    #[test]
    fn checked_div_floor_matches_tlc_all_signs_and_edges() {
        assert_eq!(checked_div_floor(7, 2), Some(3));
        assert_eq!(checked_div_floor(-7, 2), Some(-4));
        assert_eq!(checked_div_floor(7, -2), Some(-4));
        assert_eq!(checked_div_floor(-7, -2), Some(3));
        assert_eq!(checked_div_floor(6, -2), Some(-3));
        assert_eq!(checked_div_floor(-6, 2), Some(-3));
        assert_eq!(checked_div_floor(7, 0), None);
        assert_eq!(checked_div_floor(i64::MIN, -1), None);
    }

    #[test]
    fn div_and_mod_spans_handle_negative_and_non_positive_divisors() {
        // -7 \div y for y \in {-2, -1, 0} gives {3, 7}, never [4, 7]
        assert_eq!(
            arithmetic(BuiltinId::Div, &[Span::new(-7, -7), Span::new(-2, 0)]),
            Span::new(3, 7)
        );
        // strictly negative divisor range [-3, -2]
        assert_eq!(
            arithmetic(BuiltinId::Div, &[Span::new(-7, -7), Span::new(-3, -2)]),
            Span::new(2, 3)
        );
        // non-positive divisor for % must not produce an inverted span (lo > hi)
        assert_eq!(
            arithmetic(BuiltinId::Mod, &[Span::new(-7, -7), Span::new(-2, 0)]),
            Span::OPEN
        );
        assert_eq!(
            arithmetic(BuiltinId::Mod, &[Span::new(-7, -7), Span::new(-5, -1)]),
            Span::OPEN
        );
        // positive upper bound for % yields [0, hi - 1]
        assert_eq!(
            arithmetic(BuiltinId::Mod, &[Span::new(-7, 7), Span::new(-2, 3)]),
            Span::new(0, 2)
        );
    }

    /// What `v` maps each key to where it is a function
    fn graph_of(tree: &Tree, v: &CanonValue) -> Option<Vec<(CanonValue, CanonValue)>> {
        Some(match v.node() {
            Node::Seq(xs) => (1i32..)
                .zip(xs)
                .map(|(i, x)| (tree.int(i), x.clone()))
                .collect(),
            Node::Rec(fs) => (fs.iter())
                .map(|(n, x)| {
                    let id = tree.names().get(n.as_str()).expect("a field name");
                    (tree.str(id).expect("a string"), x.clone())
                })
                .collect(),
            Node::Fun(kv) => kv.to_vec(),
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => {
                return None;
            }
        })
    }

    /// Whether `shape` holds `v`, read from the meaning of each shape and from no operator
    fn holds<C: Claim>(s: &Shapes<'_, C>, shape: ShapeId<C>, v: &CanonValue) -> bool {
        let within = |len: usize, most: Option<u32>| most.is_none_or(|n| len <= n as usize);
        match s.get(shape) {
            Shape::Bottom => false,
            Shape::Dynamic => true,
            Shape::Value(x) => x == v,
            Shape::Atoms(xs) => xs.contains(v),
            Shape::Int(span) => match v.node() {
                Node::Int(i) => {
                    let i = i64::from(i);
                    span.lo.is_none_or(|lo| lo <= i) && span.hi.is_none_or(|hi| i <= hi)
                }
                _ => false,
            },
            Shape::Set { elem, card } => match v.node() {
                Node::Set(xs) => within(xs.len(), *card) && xs.iter().all(|x| holds(s, *elem, x)),
                _ => false,
            },
            Shape::Seq { elem, len } => match v.node() {
                Node::Seq(xs) => within(xs.len(), *len) && xs.iter().all(|x| holds(s, *elem, x)),
                _ => false,
            },
            Shape::Tuple(parts) => match v.node() {
                Node::Seq(xs) => {
                    xs.len() == parts.len() && parts.iter().zip(xs).all(|(p, x)| holds(s, *p, x))
                }
                _ => false,
            },
            Shape::Records(rows) => match v.node() {
                Node::Rec(fs) => rows.iter().any(|row| {
                    row.0.len() == fs.len()
                        && (row.0.iter()).all(|(n, p)| {
                            fs.iter()
                                .any(|(m, x)| m.as_str() == &**n && holds(s, *p, x))
                        })
                }),
                _ => false,
            },
            Shape::Fun { keys, range } => graph_of(s.tree, v).is_some_and(|kv| {
                kv.len() == keys.len()
                    && (kv.iter()).all(|(k, x)| keys.contains(k) && holds(s, *range, x))
            }),
            Shape::Map { keys, range } => graph_of(s.tree, v).is_some_and(|kv| {
                (kv.iter()).all(|(k, x)| keys.contains(k) && holds(s, *range, x))
            }),
        }
    }

    fn sample_tree() -> Tree {
        Tree::new(NameTable::new(["None", "m1", "a", "b", "ab", "level"]))
    }

    fn string(t: &Tree, name: &str) -> CanonValue {
        t.str(t.names().get(name).expect("a name"))
            .expect("a string")
    }

    fn model(t: &Tree, name: &str) -> CanonValue {
        t.model(t.names().get(name).expect("a name"))
            .expect("a model value")
    }

    /// Values of every kind, with a model value beside each
    fn samples(t: &Tree) -> Vec<CanonValue> {
        let set = |xs: Vec<CanonValue>| t.set(xs).expect("a set");
        let seq = |xs: Vec<CanonValue>| t.seq(xs).expect("a sequence");
        let fun = |kv: Vec<(CanonValue, CanonValue)>| t.function(kv).expect("a function");
        let int = |i| t.int(i);
        let (none, a, b) = (model(t, "None"), string(t, "a"), string(t, "b"));
        let bag = fun(vec![(none.clone(), int(1)), (model(t, "m1"), int(2))]);
        vec![
            none.clone(),
            t.bool(true),
            int(-3),
            int(0),
            int(1),
            int(2),
            a.clone(),
            b.clone(),
            set(vec![]),
            set(vec![int(1)]),
            set(vec![int(2), int(3)]),
            set((0..=4).map(int).collect()),
            set(vec![none.clone(), int(1)]),
            set(vec![none.clone()]),
            set(vec![a.clone(), b.clone()]),
            set(vec![set(vec![int(1)]), set(vec![int(2), int(3)])]),
            seq(vec![]),
            seq(vec![int(1)]),
            seq(vec![int(2), int(1)]),
            seq(vec![a.clone(), int(1)]),
            seq(vec![int(1), int(1), int(2)]),
            fun(vec![(a.clone(), int(1))]),
            fun(vec![(a.clone(), int(2)), (b.clone(), none.clone())]),
            fun(vec![(int(0), int(1)), (int(2), int(3))]),
            fun(vec![(none.clone(), set(vec![int(1)]))]),
            bag,
        ]
    }

    /// Shapes with sampled values each holds
    struct Sampled<C> {
        shape: ShapeId<C>,
        values: Vec<CanonValue>,
    }

    /// Each sample alone, listed with others and in every looser form
    fn operands<C: Claim>(s: &mut Shapes<'_, C>) -> Vec<Sampled<C>> {
        let vs = samples(s.tree);
        let mut shapes = vec![Shapes::BOTTOM, Shapes::DYNAMIC];
        shapes.extend(vs.iter().map(|v| s.value(v.clone())));
        let open: Vec<_> = shapes[2..].to_vec();
        shapes.extend(open.into_iter().map(|id| s.open(id)));
        // a listed form holds exactly its values, unlike the join of the same ones
        for step in [1, 7] {
            let pairs = vs.iter().zip(vs.iter().skip(step));
            let listed: Vec<_> = pairs.map(|(x, y)| vec![x.clone(), y.clone()]).collect();
            for pair in listed {
                shapes.push(s.join_values(&pair));
                shapes.push(s.atoms(pair));
            }
        }
        shapes.push(s.atoms(vs.clone()));
        let sets = vs.iter().filter(|v| matches!(v.node(), Node::Set(_)));
        let sets: Vec<_> = sets.chain(&vs[..1]).cloned().collect();
        shapes.push(s.atoms(sets));
        let int = s.int(Span::new(-3, 4));
        for elem in [int, Shapes::DYNAMIC] {
            shapes.push(elem);
            for most in [Some(2), None] {
                shapes.push(s.set(elem, most));
                shapes.push(s.add(Shape::Seq { elem, len: most }));
            }
            shapes.push(s.add(Shape::Tuple([elem, elem].into())));
            let keys = [s.tree.int(1), s.tree.int(2)];
            shapes.push(s.map(keys.to_vec(), elem));
            let keys = keys.into();
            shapes.push(s.add(Shape::Fun { keys, range: elem }));
        }
        let mut seen = HashSet::new();
        shapes.retain(|id| seen.insert(*id));
        (shapes.into_iter())
            .map(|shape| Sampled {
                shape,
                values: (vs.iter())
                    .filter(|v| holds(s, shape, v))
                    .cloned()
                    .collect(),
            })
            .collect()
    }

    /// The values `b` may have on `xs`, none where it fails, and nothing where shapes give it
    /// no rule of its own
    fn results(t: &Tree, b: BuiltinId, xs: &[CanonValue]) -> Option<Vec<CanonValue>> {
        use BuiltinId as B;
        let int = |i: usize| ops::as_int(t, &xs[i]).ok().map(i64::from);
        let ints = |f: fn(i64, i64) -> Option<i64>| {
            let n = int(0).zip(int(1)).and_then(|(x, y)| f(x, y));
            n.and_then(|n| i32::try_from(n).ok()).map(|n| t.int(n))
        };
        let count = |n: usize| t.int(i32::try_from(n).expect("a small count"));
        let both = || vec![t.bool(false), t.bool(true)];
        let positive = |v: &CanonValue| {
            graph_of(t, v)
                .filter(|kv| (kv.iter()).all(|(_, n)| ops::as_int(t, n).is_ok_and(|n| n > 0)))
        };
        let one = match b {
            B::Plus => ints(i64::checked_add),
            B::Minus => ints(i64::checked_sub),
            B::Times => ints(i64::checked_mul),
            B::Div => ints(checked_div_floor),
            B::Mod => ints(|x, y| (y > 0).then(|| x.rem_euclid(y))),
            B::Pow => ints(|x, y| x.checked_pow(u32::try_from(y).ok()?)),
            B::Neg => int(0).map(|x| t.int(i32::try_from(-x).expect("a small integer"))),
            B::Range => int(0).zip(int(1)).map(|(lo, hi)| {
                let xs = (lo..=hi).map(|i| t.int(i32::try_from(i).expect("a small integer")));
                t.set(xs.collect()).expect("an interval")
            }),
            B::Union => ops::union::<_, OpError>(t, &xs[0], &xs[1]).ok(),
            B::Intersect => ops::intersect::<_, OpError>(t, &xs[0], &xs[1]).ok(),
            B::SetMinus => ops::diff::<_, OpError>(t, &xs[0], &xs[1]).ok(),
            B::Subset => ops::subset::<_, OpError>(t, &xs[0]).ok(),
            B::BigUnion => ops::big_union::<_, OpError>(t, &xs[0]).ok(),
            B::Domain => ops::domain::<_, OpError>(t, &xs[0]).ok(),
            B::Len => ops::len(t, &xs[0]).ok().map(count),
            B::Cardinality => ops::cardinality(t, &xs[0]).ok().map(count),
            B::Head => ops::head::<_, OpError>(t, &xs[0]).ok(),
            B::Tail => ops::tail::<_, OpError>(t, &xs[0]).ok(),
            B::SubSeq => int(1)
                .zip(int(2))
                .and_then(|(m, n)| ops::subseq::<_, OpError>(t, &xs[0], m, n).ok()),
            B::Append => ops::append::<_, OpError>(t, &xs[0], &xs[1]).ok(),
            B::Concat => ops::concat::<_, OpError>(t, &xs[0], &xs[1]).ok(),
            B::ColonGt => t.function(vec![(xs[0].clone(), xs[1].clone())]).ok(),
            B::AtAt => ops::merge_fcn::<_, OpError>(t, &xs[0], &xs[1]).ok(),
            B::Java(JavaNative::BagCup) => {
                positive(&xs[0])
                    .zip(positive(&xs[1]))
                    .and_then(|(mut sum, right)| {
                        for (k, n) in right {
                            match sum.iter_mut().find(|(key, _)| *key == k) {
                                Some((_, m)) => {
                                    let n = ops::as_int(t, m).ok()? + ops::as_int(t, &n).ok()?;
                                    *m = t.int(n);
                                }
                                None => sum.push((k, n)),
                            }
                        }
                        t.function(sum).ok()
                    })
            }
            B::Print => Some(xs[1].clone()),
            B::TlcEval => Some(xs[0].clone()),
            // the last operand is what the source body gave
            B::BagMethod(BagCheck::Set | BagCheck::Function | BagCheck::Difference) => {
                xs.last().cloned()
            }
            // the sole member of a set of bags or a count no other key shares, of any kind
            B::BagMethod(BagCheck::Image | BagCheck::Union) => return Some(samples(t)),
            // a register holds whatever TLCSet gave it
            B::TlcGet => return Some(samples(t)),
            B::Boolean => t.set(both()).ok(),
            B::Lt
            | B::Gt
            | B::Le
            | B::Ge
            | B::Subseteq
            | B::IsFiniteSet
            | B::PrintT
            | B::Assert
            | B::TlcSet
            | B::BagMethod(BagCheck::Subset) => {
                // both, except where the operands decide it
                return Some(match (b, int(0), xs.get(1).and_then(|_| int(1))) {
                    (B::Lt, Some(x), Some(y)) => vec![t.bool(x < y)],
                    (B::Le, Some(x), Some(y)) => vec![t.bool(x <= y)],
                    (B::Gt, Some(x), Some(y)) => vec![t.bool(x > y)],
                    (B::Ge, Some(x), Some(y)) => vec![t.bool(x >= y)],
                    (B::Subseteq, ..) => ops::is_subseteq::<_, OpError>(t, &xs[0], &xs[1])
                        .ok()
                        .map(|b| t.bool(b))
                        .into_iter()
                        .collect(),
                    _ => both(),
                });
            }
            // infinite sets, checked by their members apart
            B::Nat | B::IntSet | B::Seq => return None,
            B::Real
            | B::Strings
            | B::SelectSeq
            | B::JavaTime
            | B::Permutations
            | B::SortSeq
            | B::RandomElement
            | B::Any
            | B::ToString
            | B::FoldSet
            | B::FoldFunction
            | B::FoldSeq
            | B::FoldFunctionOnSet
            | B::FoldLeft
            | B::FoldRight
            | B::FoldLeftDomain
            | B::FoldRightDomain
            | B::Quantify
            | B::SelectInSeq
            | B::SelectInSubSeq
            | B::SelectLastInSeq
            | B::SelectLastInSubSeq
            | B::RemoveFirstMatch
            | B::FoldBag
            | B::DotDiGraph
            | B::Java(_) => return None,
        };
        Some(one.into_iter().collect())
    }

    const UNARY: [BuiltinId; 14] = {
        use BuiltinId as B;
        [
            B::Neg,
            B::Subset,
            B::BigUnion,
            B::Domain,
            B::Len,
            B::Cardinality,
            B::Head,
            B::Tail,
            B::TlcEval,
            B::IsFiniteSet,
            B::PrintT,
            B::TlcGet,
            B::BagMethod(BagCheck::Image),
            B::BagMethod(BagCheck::Union),
        ]
    };

    const BINARY: [BuiltinId; 28] = {
        use BuiltinId as B;
        [
            B::Plus,
            B::Minus,
            B::Times,
            B::Div,
            B::Mod,
            B::Pow,
            B::Range,
            B::Union,
            B::Intersect,
            B::SetMinus,
            B::Append,
            B::Concat,
            B::ColonGt,
            B::AtAt,
            B::Java(JavaNative::BagCup),
            B::Print,
            B::BagMethod(BagCheck::Set),
            B::BagMethod(BagCheck::Function),
            B::BagMethod(BagCheck::Difference),
            B::BagMethod(BagCheck::Subset),
            B::Lt,
            B::Le,
            B::Gt,
            B::Ge,
            B::Subseteq,
            B::Assert,
            B::TlcSet,
            B::SubSeq,
        ]
    };

    /// Checks `b` on every value of `xs`, and gives how many results it had
    fn check(s: &mut ProvenShapes<'_>, b: BuiltinId, xs: &[&Sampled<Proven>]) -> usize {
        let ids: Vec<ProvenShape> = xs.iter().map(|x| x.shape).collect();
        let shape = s.builtin(b, &ids);
        let mut rows: Vec<Vec<CanonValue>> = vec![Vec::new()];
        for x in xs {
            rows = (rows.iter())
                .flat_map(|row| {
                    (x.values.iter()).map(move |v| row.iter().chain([v]).cloned().collect())
                })
                .collect();
        }
        let mut checked = 0;
        for row in rows {
            for v in results(s.tree, b, &row).expect("a rule for the operator") {
                assert!(
                    holds(s, shape, &v),
                    "{b:?} of {row:?} is {v:?}, outside {:?}, from {:?}",
                    s.get(shape),
                    ids.iter().map(|id| s.get(*id)).collect::<Vec<_>>(),
                );
                checked += 1;
            }
        }
        checked
    }

    #[test]
    fn every_builtin_result_is_in_its_shape() {
        let tree = sample_tree();
        let mut s: ProvenShapes<'_> = Shapes::new(&tree);
        let all = operands(&mut s);
        for b in UNARY {
            let checked: usize = all.iter().map(|x| check(&mut s, b, &[x])).sum();
            assert!(checked > 0, "{b:?} was given no operand it has a value on");
        }
        for b in BINARY.into_iter().filter(|b| *b != BuiltinId::SubSeq) {
            let mut checked = 0;
            for x in &all {
                for y in &all {
                    checked += check(&mut s, b, &[x, y]);
                }
            }
            assert!(checked > 0, "{b:?} was given no operands it has a value on");
        }
        let bounds: Vec<_> = (all.iter())
            .filter(|x| s.span(x.shape).is_some() || x.shape == Shapes::DYNAMIC)
            .collect();
        let mut checked = 0;
        for x in &all {
            for m in &bounds {
                for n in &bounds {
                    checked += check(&mut s, BuiltinId::SubSeq, &[x, m, n]);
                }
            }
        }
        assert!(checked > 0);
        let booleans = Sampled {
            shape: s.builtin(BuiltinId::Boolean, &[]),
            values: Vec::new(),
        };
        for v in results(&tree, BuiltinId::Boolean, &[]).expect("a rule for BOOLEAN") {
            assert!(holds(&s, booleans.shape, &v));
        }
    }

    #[test]
    fn infinite_sets_hold_their_sampled_members() {
        let tree = sample_tree();
        let mut s: ProvenShapes<'_> = Shapes::new(&tree);
        let nat = s.builtin(BuiltinId::Nat, &[]);
        let int = s.builtin(BuiltinId::IntSet, &[]);
        let (nat, int) = (s.elem(nat), s.elem(int));
        for i in [0, 1, i32::MAX] {
            assert!(holds(&s, nat, &tree.int(i)) && holds(&s, int, &tree.int(-i)));
        }
        assert!(!holds(&s, nat, &tree.int(-1)));
        for x in operands(&mut s) {
            let seqs = s.builtin(BuiltinId::Seq, &[x.shape]);
            let seqs = s.elem(seqs);
            for set in &x.values {
                let Node::Set(members) = set.node() else {
                    continue;
                };
                let all = tree.seq(members.to_vec()).expect("a sequence");
                assert!(holds(&s, seqs, &all), "{all:?} is outside Seq({set:?})");
            }
        }
    }

    #[test]
    fn joins_meets_and_listings_keep_every_value() {
        let tree = sample_tree();
        let mut s: ProvenShapes<'_> = Shapes::new(&tree);
        let all = operands(&mut s);
        for x in &all {
            let (open, most) = (s.open(x.shape), s.most(x.shape));
            let (count, listed) = (s.count(x.shape), s.list(x.shape, 4096));
            for v in &x.values {
                assert!(holds(&s, open, v), "opening lost {v:?}");
                if let (Node::Set(xs), Some(most)) = (v.node(), most) {
                    assert!(xs.len() <= most as usize, "{v:?} is past {most}");
                }
                assert!(listed.as_ref().is_none_or(|vs| vs.contains(v)));
            }
            assert!(count.is_none_or(|n| n >= x.values.len() as u64));
            for y in &all {
                let (joined, met) = (s.join(x.shape, y.shape), s.meet(x.shape, y.shape));
                for steps in [&[][..], &[0, 4, 16]] {
                    let widened = s.widen(x.shape, y.shape, steps);
                    for v in x.values.iter().chain(&y.values) {
                        assert!(holds(&s, widened, v), "widening lost {v:?}");
                    }
                }
                for v in x.values.iter().chain(&y.values) {
                    assert!(holds(&s, joined, v), "joining lost {v:?}");
                }
                for v in x.values.iter().filter(|v| y.values.contains(v)) {
                    assert!(holds(&s, met, v), "meeting lost {v:?}");
                }
            }
        }
    }

    #[test]
    fn applications_and_updates_stay_in_their_shapes() {
        let tree = sample_tree();
        let mut s: ProvenShapes<'_> = Shapes::new(&tree);
        let all = operands(&mut s);
        let news: Vec<_> = all.iter().step_by(9).collect();
        let (mut applied, mut updated) = (0, 0);
        for f in &all {
            for k in &all {
                let at = s.apply(f.shape, k.shape);
                for (g, key) in (f.values.iter()).flat_map(|g| k.values.iter().map(move |k| (g, k)))
                {
                    if let Ok(v) = ops::apply::<_, OpError>(&tree, g, key) {
                        assert!(holds(&s, at, &v), "{g:?}[{key:?}] left its shape");
                        applied += 1;
                    }
                }
                for new in &news {
                    let to = s.updated(f.shape, k.shape, new.shape);
                    for g in &f.values {
                        for (key, x) in
                            (k.values.iter()).flat_map(|k| new.values.iter().map(move |x| (k, x)))
                        {
                            let v = match ops::except::<_, OpError>(&tree, g, key, x) {
                                Ok(v) => v,
                                // TLC keeps a function whose key it may only compare
                                Err(OpError::Decline(_)) => g.clone(),
                                Err(OpError::Tlc(_) | OpError::Stop(_)) => continue,
                            };
                            assert!(holds(&s, to, &v), "[{g:?} EXCEPT ![{key:?}] = {x:?}]");
                            updated += 1;
                        }
                    }
                }
            }
        }
        assert!(applied > 0 && updated > 0);
    }

    #[test]
    fn a_union_of_listed_operands_holds_their_combined_members() {
        let tree = sample_tree();
        let mut s: ProvenShapes<'_> = Shapes::new(&tree);
        let set = |xs: &[i32]| {
            let xs = xs.iter().map(|i| tree.int(*i)).collect();
            tree.set(xs).expect("a set of integers")
        };
        // IF p = 0 THEN None ELSE {p}, for p in 1..2
        let w = s.atoms(vec![model(&tree, "None"), set(&[1]), set(&[2])]);
        let three = s.value(set(&[3]));
        let union = s.builtin(BuiltinId::Union, &[w, three]);
        let elem = s.int(Span::new(1, 3));
        assert_eq!(
            s.get(union),
            &Shape::Set {
                elem,
                card: Some(2)
            }
        );
        assert!(holds(&s, union, &set(&[2, 3])));
        let less = s.builtin(BuiltinId::SetMinus, &[w, three]);
        assert!(holds(&s, less, &set(&[])));
        let unknown = s.builtin(BuiltinId::Union, &[w, Shapes::DYNAMIC]);
        assert_eq!(unknown, Shapes::DYNAMIC);
    }

    #[test]
    fn the_domain_of_a_bag_of_an_interval_lists_its_members() {
        let tree = sample_tree();
        let mut s: ProvenShapes<'_> = Shapes::new(&tree);
        let (lo, hi) = (s.value(tree.int(1)), s.value(tree.int(3)));
        let interval = s.builtin(BuiltinId::Range, &[lo, hi]);
        let keys: Vec<_> = (1..=3).map(|i| tree.int(i)).collect();
        let one = s.value(tree.int(1));
        let body = s.function(keys.clone(), vec![one; 3]);
        let bag = s.builtin(BuiltinId::BagMethod(BagCheck::Set), &[interval, body]);
        let domain = s.builtin(BuiltinId::Domain, &[bag]);
        assert_eq!(s.known(domain), Some(&tree.set(keys).expect("a set")));
    }

    #[test]
    fn only_a_guess_takes_a_register_to_hold_an_integer() {
        let tree = sample_tree();
        let mut proven: ProvenShapes<'_> = Shapes::new(&tree);
        let mut guessed: Shapes<'_, Guessed> = Shapes::new(&tree);
        let key = proven.value(tree.int(1));
        assert_eq!(proven.builtin(BuiltinId::TlcGet, &[key]), Shapes::DYNAMIC);
        let key = guessed.value(tree.int(1));
        let integer = guessed.int(Span::OPEN);
        assert_eq!(guessed.builtin(BuiltinId::TlcGet, &[key]), integer);
    }

    #[test]
    fn bit_operations_stay_in_their_shapes() {
        let tree = sample_tree();
        let mut s: ProvenShapes<'_> = Shapes::new(&tree);
        let values = [i32::MIN, -7, -1, 0, 1, 6, 9, i32::MAX];
        let mut spans = vec![Span::OPEN, Span::new(0, 9), Span::new(-7, 6)];
        spans.extend(values.map(|v| Span::new(v.into(), v.into())));
        let held = |s: Span, v: i32| {
            s.lo.is_none_or(|lo| lo <= v.into()) && s.hi.is_none_or(|hi| i64::from(v) <= hi)
        };
        for (a, b) in spans
            .iter()
            .flat_map(|a| spans.iter().map(move |b| (*a, *b)))
        {
            let (x, y) = (s.int(a), s.int(b));
            for op in [BitOp::And, BitOp::Or, BitOp::Xor, BitOp::ShiftRight] {
                let shape = s.bitwise(BitCall::Binary(op, &x, &y));
                for v in values.into_iter().filter(|v| held(a, *v)) {
                    for w in values.into_iter().filter(|w| held(b, *w)) {
                        let n = match op {
                            BitOp::And => v & w,
                            BitOp::Or => v | w,
                            BitOp::Xor => v ^ w,
                            BitOp::ShiftRight => {
                                (v.cast_unsigned() >> (w.cast_unsigned() & 31)).cast_signed()
                            }
                        };
                        assert!(holds(&s, shape, &tree.int(n)), "{op:?} of {v} and {w}");
                    }
                }
            }
            // Java flips the bits below the highest one set
            let shape = s.bitwise(BitCall::Not(&x));
            for v in values.into_iter().filter(|v| held(a, *v) && *v > 0) {
                let mask = i32::MAX >> (v.leading_zeros() - 1);
                assert!(holds(&s, shape, &tree.int(!v & mask)), "not {v}");
            }
        }
    }
}
