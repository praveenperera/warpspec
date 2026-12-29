//! What the pure operators give on shapes: every value the operator has on operands of these
//! shapes, where it has one, is in the shape it gives

use std::collections::HashSet;

use super::{MAX_SET_BITS, Row, Shape, ShapeId, Shapes, Span, joined, text};
use crate::pipeline::analysis::BitCall;
use crate::pipeline::types::BitOp;
use warpspec_sema::hir::{BuiltinId, JavaNative};
use warpspec_value::canon::{CanonValue, Node, OpError, ops};

impl Shapes<'_> {
    /// The values of the built-in `b` on operands of `xs`
    pub fn builtin(&mut self, b: BuiltinId, xs: &[ShapeId]) -> ShapeId {
        use BuiltinId as B;
        if let Some(call) = BitCall::of(b, xs) {
            return self.bitwise(call);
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
                let (x, y) = (self.open(*x), self.open(*y));
                match (self.get(x), self.get(y)) {
                    (Shape::Set { elem: a, card: n }, Shape::Set { elem: b, card: m }) => {
                        let (a, b) = (*a, *b);
                        let card = n.zip(*m).and_then(|(n, m)| n.checked_add(m));
                        let elem = self.join(a, b);
                        self.set(elem, card)
                    }
                    _ => self.join(x, y),
                }
            }
            (B::Intersect, [x, y]) => {
                let (a, b) = (self.elem(*x), self.elem(*y));
                let elem = self.meet(a, b);
                let card = self.most(*x).into_iter().chain(self.most(*y)).min();
                self.set(elem, card)
            }
            (B::SetMinus, [x, _]) => self.open(*x),
            (B::Subset, [x]) => {
                let set = self.open(*x);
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
            (B::SubSeq, [x, m, n]) => {
                if xs.contains(&Shapes::BOTTOM) {
                    return Shapes::BOTTOM;
                }
                if self.may_be_str(*x) {
                    return Shapes::DYNAMIC;
                }
                if let (Some(lo), Some(hi)) = (self.span(*m), self.span(*n))
                    && let (Some(lo_min), Some(lo_max), Some(hi_min), Some(hi_max)) =
                        (lo.lo, lo.hi, hi.lo, hi.hi)
                    && lo_min == lo_max
                    && hi_min == hi_max
                {
                    let opened = self.open(*x);
                    if let Shape::Atoms(vs) = self.get(opened).clone()
                        && vs.len() <= 64
                    {
                        let mut out = Vec::new();
                        for v in vs.iter() {
                            if let Node::Seq(elems) = v.node() {
                                if lo_min > hi_min {
                                    if let Ok(empty) = self.tree.seq(Vec::new()) {
                                        out.push(empty);
                                    }
                                } else if lo_min >= 1
                                    && let (Ok(start), Ok(end)) =
                                        (usize::try_from(lo_min - 1), usize::try_from(hi_min))
                                    && end <= elems.len()
                                    && let Ok(slice) = self.tree.seq(elems[start..end].to_vec())
                                {
                                    out.push(slice);
                                }
                            }
                        }
                        return self.join_values(&out);
                    }
                    if lo_min <= hi_min {
                        let max_len = match self.get(opened) {
                            Shape::Tuple(es) => i64::try_from(es.len()).ok(),
                            Shape::Seq { len: Some(n), .. } => Some(i64::from(*n)),
                            _ => None,
                        };
                        if max_len.is_some_and(|len| lo_min < 1 || hi_min > len) {
                            return Shapes::BOTTOM;
                        }
                    }
                }
                let (elem, len) = self.run(*x);
                self.add(Shape::Seq { elem, len })
            }
            (B::SubSeq, [x, ..]) => {
                if xs.contains(&Shapes::BOTTOM) {
                    return Shapes::BOTTOM;
                }
                if self.may_be_str(*x) {
                    return Shapes::DYNAMIC;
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
                if self.may_be_str(*x) || self.may_be_str(*y) {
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
            // the definition's own body gives a bag operation's result
            (B::Print, [_, v]) | (B::TlcEval, [v]) | (B::BagMethod(_), [.., v]) => *v,
            (B::TlcGet, _) => self.int(Span::OPEN),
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

    /// The functions of `f` with the value at `key` one of `new`
    pub fn updated(&mut self, f: ShapeId, key: ShapeId, new: ShapeId) -> ShapeId {
        if let (Some(g), Some(k), Some(v)) = (self.known(f), self.known(key), self.known(new)) {
            let updated = ops::except::<_, OpError>(self.tree, g, k, v);
            return match updated {
                Ok(v) => self.value(v),
                Err(_) => f,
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
                        if matches!(v.node(), Node::Seq(_) | Node::Rec(_) | Node::Fun(_)) {
                            let mut kept_v = false;
                            for k in &ks {
                                match ops::except_value::<_, OpError>(self.tree, v, k) {
                                    Ok(None) | Err(OpError::Decline(_)) => {
                                        if !kept_v {
                                            kept.push(v.clone());
                                            kept_v = true;
                                        }
                                    }
                                    Ok(Some(_)) => hit.push((v, k)),
                                    Err(OpError::Tlc(_) | OpError::Stop(_)) => {}
                                }
                            }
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
                                if let Ok(updated) = ops::except::<_, OpError>(self.tree, v, k, n) {
                                    out.push(updated);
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
    pub(in crate::pipeline) fn bitwise(&mut self, call: BitCall<'_, ShapeId>) -> ShapeId {
        let known = |&id: &ShapeId| ops::as_int(self.tree, self.known(id)?).ok();
        let upper = |&id: &ShapeId| {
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

    fn known_all(&self, xs: &[ShapeId]) -> Option<Vec<CanonValue>> {
        xs.iter().map(|x| self.known(*x).cloned()).collect()
    }

    fn may_be_str(&self, id: ShapeId) -> bool {
        match self.get(id) {
            Shape::Value(v) => matches!(v.node(), Node::Str(_)),
            Shape::Atoms(vs) => vs.iter().any(|v| matches!(v.node(), Node::Str(_))),
            _ => false,
        }
    }

    /// The element and the greatest length of the sequences `x` holds
    pub fn run(&mut self, x: ShapeId) -> (ShapeId, Option<u32>) {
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
            (B::Append, [x, y]) => ops::append::<_, OpError>(t, x, y).ok(),
            (B::Concat, [x, y]) => ops::concat::<_, OpError>(t, x, y).ok(),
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
}
