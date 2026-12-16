//! CommunityModules operators whose Java methods differ from their TLA+ definitions
//!
//! TLC's `BagsExt.foldBag` walks the bag's domain in the order TLC holds it, applying
//! `acc := op(acc, key)` once per copy of each key from `base`, and stops on a multiplicity
//! that is no positive integer when it reaches that key. The definition instead folds
//! `op(handle(x), acc)` through MapThenFoldSet and counts `base` once per distinct key. TLC
//! holds a function built with `:>` and `@@` in the order it was built, which the
//! generator's sorted values do not keep, so a bag that may hold more than one key is folded
//! only with an operator no order of its keys can change the result of: `+` or `*` of
//! integers no order overflows, or `/\` or `\/` of Booleans, as the interpreter's
//! `Bi::FoldBag` decides. Any other is refused.
//!
//! TLC's `FiniteSetsExt.quantify` lists its set with `toSetEnum` and counts the members its
//! test holds of, where the definition counts a filter of the set. An interval, a set
//! enumeration and a `SUBSET` list into an array of their exact size, so `-maxSetSize` does
//! not bound them; any other set grows a `ValueVec`, which fails past the bound. The
//! filter TLC never builds would be bounded instead

use super::*;
use crate::stage::BindTy;
use crate::stage::Root;
use crate::univ::Staged;
use warpspec_lir::ir::BinOp;

/// The most applications of FoldBag's operator one call stages on constants
const MAX_FOLD_BAG_STEPS: u64 = 1 << 20;

/// The most applications of FoldBag's operator or Quantify's test one call stages where a
/// value is known only at run time, each of which emits code
const MAX_RUNTIME_STEPS: u64 = 1 << 12;

/// The most applications of FoldBag's operator one call stages where the accumulator is a
/// compound value known only at run time, such as a sequence an Append grows
const MAX_COMPOUND_STEPS: u64 = 1 << 4;

/// The Java signature TLC's `MethodValue` names in the error a method's body raises
const QUANTIFY_METHOD: &str = "public static tlc2.value.impl.Value tlc2.overrides.FiniteSetsExt.quantify(tlc2.value.impl.Value,tlc2.value.impl.OpValue)";

/// An operator passed to FoldBag whose result no order of the bag's keys changes, given
/// arguments of the right kind and no overflow
#[derive(Clone, Copy, PartialEq, Eq)]
enum Commuting {
    Plus,
    Times,
    And,
    Or,
}

/// One key a bag may hold: the key, where the bag holds it, and its multiplicity there
struct Copies {
    key: Value,
    held: V,
    count: V,
}

/// Tuple slots and the length up to which the Java method can read them
struct Sequence {
    len: V,
    slots: Vec<V>,
}

/// How `op`, an operator of two parameters, combines them, where its body is one of the
/// commuting operations of its two parameters
fn commuting(op: &Bind<'_>) -> Option<Commuting> {
    let Bind::Op(ps, _, body, _) = op else {
        return None;
    };
    let [p, q] = ps else { return None };
    let params = |a: &Ast, b: &Ast| match (a, b) {
        (Ast::Ident(x), Ast::Ident(y)) => (x == p && y == q) || (x == q && y == p),
        _ => false,
    };
    match body {
        Ast::Bin("+", a, b) if params(a, b) => Some(Commuting::Plus),
        Ast::Bin("*", a, b) if params(a, b) => Some(Commuting::Times),
        Ast::And(xs) if xs.len() == 2 && params(&xs[0], &xs[1]) => Some(Commuting::And),
        Ast::Or(xs) if xs.len() == 2 && params(&xs[0], &xs[1]) => Some(Commuting::Or),
        _ => None,
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// Only a packed sequence or a function on exactly 1..n can stand in for
    /// Java's toTuple. In particular an arbitrary record is not an empty tuple
    fn java_sequence(&self, cx: &mut Cx, s: &V) -> R<Sequence> {
        if let V::Seq(t, c, _) = s {
            cx.raise_cuts_read_by(c);
            let len = self.seq_len(cx, t, c);
            let slots = (1..=Self::seq_parts(t).2)
                .map(|i| self.seq_at(cx, t, c, &V::C(Value::Int(i as i64))))
                .collect::<R<_>>()?;
            return Ok(Sequence { len, slots });
        }
        let g =
            seq_graph(&self.order, s).ok_or("Java sequence method without a known tuple domain")?;
        Ok(Sequence {
            len: V::C(Value::Int(g.len() as i64)),
            slots: g.into_iter().map(|(_, x)| x).collect(),
        })
    }

    /// IsPrefix checks the lengths before comparing any pair of elements
    pub(super) fn java_prefix(&self, cx: &mut Cx, a: &V, b: &V) -> R<V> {
        if let V::E(u, c) = a {
            return self.per_member(cx, u, c, Raise::Core, |g, cx, x| {
                g.java_prefix(cx, &V::C(x), b)
            });
        }
        if let V::E(u, c) = b {
            return self.per_member(cx, u, c, Raise::Core, |g, cx, x| {
                g.java_prefix(cx, a, &V::C(x))
            });
        }
        if let (V::C(p @ Value::Str(_)), V::C(s @ Value::Str(_))) = (a, b) {
            return self
                .order
                .tlc(|b| warpspec_tlc_value::stdlib::is_prefix(p, s, b))
                .map(|v| V::C(Value::Bool(v)));
        }
        // an opaque value could take the string overload instead of toTuple
        if top(a).is_none() || top(b).is_none() {
            return Err("IsPrefix with an unknown argument kind".into());
        }
        // a null tuple in IsPrefix raises a method error without formatting the argument
        if self.invalid_tuple(a) || self.invalid_tuple(b) {
            self.raise_if(cx, V::C(Value::Bool(true)), Kind::Error(Raise::Module))?;
            return Ok(V::C(Value::Bool(false)));
        }
        let p = self.java_sequence(cx, a)?;
        let s = self.java_sequence(cx, b)?;
        let fits = self.arith(cx, "<=", p.len.clone(), s.len)?;
        let tri = self.ordered_tri(
            cx,
            fits,
            p.slots.len().min(s.slots.len()),
            |cx, k| self.arith(cx, "<=", V::C(Value::Int(k as i64 + 1)), p.len.clone()),
            |_, k| Ok((p.slots[k].clone(), s.slots[k].clone())),
        )?;
        self.raise_if(cx, tri.err, Kind::Error(Raise::Core))?;
        Ok(tri.eq)
    }

    /// Contains calls element.equals(x) until the first hit, never on padding
    pub(super) fn java_contains(&self, cx: &mut Cx, s: &V, x: &V) -> R<V> {
        if let V::E(u, c) = s {
            return self.per_member(cx, u, c, Raise::Core, |g, cx, v| {
                g.java_contains(cx, &V::C(v), x)
            });
        }
        if self.rejects_tuple(cx, s)? {
            return Ok(V::C(Value::Bool(false)));
        }
        let s = self.java_sequence(cx, s)?;
        let mut found = V::C(Value::Bool(false));
        for (i, item) in s.slots.iter().enumerate() {
            let inside = self.arith(cx, "<=", V::C(Value::Int(i as i64 + 1)), s.len.clone())?;
            let next = self.not(cx, found.clone())?;
            let reached = self.and(cx, inside, next)?;
            let hit = self.and_eq(cx, reached, |cx| self.tlc_eq(cx, item, x))?;
            found = self.or(cx, found, hit)?;
        }
        Ok(found)
    }

    /// RemoveFirst stops comparing after the first hit, even if a later
    /// element would raise an error. The remaining slots stay in order
    pub(super) fn java_remove_first(&self, cx: &mut Cx, s: &V, x: &V) -> R<V> {
        if self.rejects_tuple(cx, s)? {
            return Ok(V::Tup(Vec::new()));
        }
        let mut open = V::C(Value::Bool(true));
        let mut keep = |cx: &mut Cx, item: &V| {
            let hit = self.and_eq(cx, open.clone(), |cx| self.tlc_eq(cx, item, x))?;
            let keep = self.not(cx, hit)?;
            open = self.and(cx, open.clone(), keep.clone())?;
            Ok(keep)
        };
        if let V::Seq(t, c, _) = s {
            cx.raise_cuts_read_by(c);
            return self.compact_seq(cx, t, c, &mut |cx, _, item| keep(cx, item));
        }
        let slots = self.java_sequence(cx, s)?.slots;
        let mut result = V::Tup(slots.clone());
        for (i, item) in slots.iter().enumerate() {
            let stays = keep(cx, item)?;
            if !matches!(stays, V::C(Value::Bool(true))) {
                let mut shorter = slots.clone();
                shorter.remove(i);
                result = self.select(cx, &stays, result, V::Tup(shorter))?;
            }
        }
        Ok(result)
    }

    /// AllSubSeqs builds an unnormalized enumeration in mask order. A
    /// changing length cannot be represented by padding that enumeration
    pub(super) fn java_subsequences(&self, s: &V) -> R<V> {
        let items = seq_graph(&self.order, s).ok_or("AllSubSeqs without a fixed tuple domain")?;
        if items.len() > MAX_RUNTIME_STEPS.ilog2() as usize {
            return Err("too many subsequences to stage".into());
        }
        Ok(V::Elems(
            (0..1usize << items.len())
                .map(|mask| {
                    V::Tup(
                        items
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| mask & (1 << i) != 0)
                            .map(|(_, (_, x))| x.clone())
                            .collect(),
                    )
                })
                .collect(),
        ))
    }

    /// Java lists the suffixes in increasing length, including the empty tuple
    pub(super) fn java_suffixes(&self, cx: &mut Cx, s: &V) -> R<V> {
        let mut entries = vec![(V::Tup(Vec::new()), V::C(Value::Bool(true)))];
        if let V::Seq(t, c, _) = s {
            cx.raise_cuts_read_by(c);
            let len = self.seq_len(cx, t, c);
            for k in 1..=Self::seq_parts(t).2 {
                let size = V::C(Value::Int(k as i64));
                let present = self.arith(cx, "<=", size, len.clone())?;
                let start = self.arith(cx, "-", len.clone(), V::C(Value::Int(k as i64 - 1)))?;
                let first = self.select(cx, &present, start, V::C(Value::Int(1)))?;
                entries.push((self.seq_subseq(cx, t, c, &first, &len)?, present));
            }
        } else {
            let items = self.java_sequence(cx, s)?.slots;
            for i in (0..items.len()).rev() {
                entries.push((V::Tup(items[i..].to_vec()), V::C(Value::Bool(true))));
            }
        }
        Ok(V::X(Box::new(SetX::Guarded(entries))))
    }

    /// SequencesExt checks both endpoints before testing any element. The
    /// TLA+ definition can skip the index operation if the test ignores it
    pub(super) fn select_in_subseq(
        &self,
        cx: &mut Cx,
        seq: &V,
        from: &V,
        to: &V,
        op: &Bind<'a>,
        last: bool,
    ) -> R<V> {
        let none = V::C(Value::Int(0));
        if self.rejects_tuple(cx, seq)? {
            return Ok(none);
        }
        let xs = seq_graph(&self.order, seq).ok_or("subsequence selection on a variable domain")?;
        let mut bound = |v: &V| -> R<Option<i64>> {
            match v {
                V::C(Value::Int(index)) => Ok(Some(*index)),
                V::C(_) => {
                    self.check_argument(cx, V::C(Value::Bool(false)), v)?;
                    Ok(None)
                }
                _ => Err("subsequence selection with runtime bounds".into()),
            }
        };
        let Some(f) = bound(from)? else {
            return Ok(none);
        };
        let Some(t) = bound(to)? else { return Ok(none) };
        if f > t {
            return Ok(none);
        }
        if f < 1 || t > xs.len() as i64 {
            self.check_argument(cx, V::C(Value::Bool(false)), seq)?;
            return Ok(none);
        }
        for step in 0..=t - f {
            let index = if last { t - step } else { f + step };
            let x = xs[index as usize - 1].1.clone();
            match self.call_vals(cx, op, vec![x])? {
                V::C(Value::Bool(true)) => return Ok(V::C(Value::Int(index))),
                V::C(Value::Bool(false)) => {}
                _ => return Err("subsequence selection without a fixed Boolean test result".into()),
            }
        }
        Ok(none)
    }

    /// `FoldBag(op, base, bag)` as TLC's Java computes it, its arguments evaluated
    pub(super) fn fold_bag(&self, cx: &mut Cx, op: &Bind<'a>, base: V, bag: &V) -> R<V> {
        if let V::E(u, c) = bag {
            return self.fold_bag_listed(cx, op, base, u, c);
        }
        let Some(copies) = self.bag_copies(cx, bag)? else {
            if let V::C(c) = bag {
                let msg = c.argument_error(format!(
                    "The third argument of FoldBag should be a bag, but instead it is:\n{c}"
                ));
                return Err(self.with_effects(|b| b.fail(msg.clone())).unwrap_or(msg));
            }
            // a value of a kind that is never a function, which TLC's method fails on
            self.check_argument(cx, V::C(Value::Bool(false)), bag)?;
            return Ok(base);
        };
        let copies: Vec<Copies> = copies
            .into_iter()
            .filter(|c| !matches!(c.held, V::C(Value::Bool(false))))
            .collect();
        if copies.len() > 1 && !self.order_free(op, &base, &copies) {
            return Err(
                "BagsExt!FoldBag of a bag that may hold several keys, with an operator whose \
                 result may depend on the order TLC built the bag in, which the generator does \
                 not keep"
                    .into(),
            );
        }
        let mut acc = base;
        let (mut const_steps, mut runtime_steps) = (0u64, 0u64);
        for Copies { key, held, count } in copies {
            let (count, lo, hi) = match count {
                V::C(Value::Int(n)) if n > 0 => (V::C(Value::Int(n)), n, n),
                V::C(c) => {
                    // TLC raises its error where it reaches the key, once it holds it
                    if !self.raising() && matches!(held, V::C(Value::Bool(true))) {
                        let text = format!(
                            "Applying FoldBag to the following value,\nwhich is not an element of Nat:\n{c} (in: {key}:>{c})"
                        );
                        let msg = Value::tuple_entries(vec![c, key]).argument_error(text);
                        return Err(self.with_effects(|b| b.fail(msg.clone())).unwrap_or(msg));
                    }
                    let out = self.not(cx, held)?;
                    self.check_argument(cx, out, &V::C(Value::tuple_entries(vec![c, key])))?;
                    continue;
                }
                v @ (V::I(_) | V::E(..) | V::H(_)) => {
                    let v = Self::after_with(cx, &held, true, |cx| self.int_of(cx, v))?;
                    let Some((lo, hi)) = self.irange(&v) else {
                        return Err(format!(
                            "BagsExt!FoldBag of a bag whose multiplicity at {key} has no known bound"
                        ).into());
                    };
                    if lo <= 0 {
                        let positive = self.positive(cx, v.clone())?;
                        let out = self.not(cx, held.clone())?;
                        let ok = self.or(cx, out, positive)?;
                        self.check_argument(cx, ok, &V::C(key.clone()))?;
                    }
                    (v, lo, hi)
                }
                v => {
                    return Err(format!(
                        "BagsExt!FoldBag of a bag whose multiplicity at {key} is {v:?}"
                    )
                    .into());
                }
            };
            for j in 1..=hi {
                let more = if j <= lo {
                    V::C(Value::Bool(true))
                } else {
                    self.arith(cx, ">=", count.clone(), V::C(Value::Int(j)))?
                };
                let cond = self.and(cx, held.clone(), more)?;
                let (taken, limit) = if matches!(cond, V::C(_)) && is_const(&acc) {
                    (&mut const_steps, MAX_FOLD_BAG_STEPS)
                } else if super::fold::is_scalar(&acc) {
                    (&mut runtime_steps, MAX_RUNTIME_STEPS)
                } else {
                    // each step on a compound value known only at run time stages it anew
                    (&mut runtime_steps, MAX_COMPOUND_STEPS)
                };
                *taken += 1;
                if *taken > limit {
                    return Err(format!(
                        "BagsExt!FoldBag applying its operator more than {limit} times"
                    )
                    .into());
                }
                let step =
                    |cx: &mut Cx| self.call_vals(cx, op, vec![acc.clone(), V::C(key.clone())]);
                let next = match &cond {
                    V::C(Value::Bool(false)) => break,
                    V::C(Value::Bool(true)) => step(cx)?,
                    c => match Self::under(cx, &bv(c)?, true, step) {
                        // an error on constants is TLC's only where the step is taken
                        Err(m) if m.is_tlc_error() => {
                            let out = self.not(cx, c.clone())?;
                            self.check(cx, bv(&out)?, Kind::Error(crate::univ::raise_of(&m)));
                            break;
                        }
                        r => r?,
                    },
                };
                acc = self.select(cx, &cond, next, acc)?;
            }
        }
        Ok(acc)
    }

    /// FoldBag of a bag held as one of the constants `u` lists, chosen by `c`: each folded
    /// where it is the bag
    fn fold_bag_listed(&self, cx: &mut Cx, op: &Bind<'a>, base: V, u: &Univ, c: &Root) -> R<V> {
        if u.list.len() as u64 > MAX_RUNTIME_STEPS {
            return Err(format!(
                "BagsExt!FoldBag of a bag held as one of {} values",
                u.list.len()
            )
            .into());
        }
        let mut out: Option<V> = None;
        for (i, x) in u.list.iter().enumerate().rev() {
            let is = V::B(self.t(
                cx,
                BindTy::Bool,
                Root::from(&c).binary(BinOp::Eq, Root::from(&i)),
            ));
            let cs = bv(&is)?;
            let r = Self::under(cx, &cs, true, |cx| {
                self.fold_bag(cx, op, base.clone(), &V::C(x.clone()))
            });
            let r = match r {
                Err(m) if m.is_tlc_error() => {
                    self.check(
                        cx,
                        Root::from(&c).binary(BinOp::Ne, Root::from(&i)),
                        Kind::Error(crate::univ::raise_of(&m)),
                    );
                    continue;
                }
                r => r?,
            };
            out = Some(match out {
                None => r,
                Some(rest) => self.select(cx, &is, r, rest)?,
            });
        }
        Ok(out.unwrap_or(base))
    }

    /// The keys `bag` may hold, with where it holds each and its multiplicity there, in the
    /// generator's order of the keys; None for a value that is never a function
    fn bag_copies(&self, cx: &mut Cx, bag: &V) -> R<Option<Vec<Copies>>> {
        let yes = || V::C(Value::Bool(true));
        Ok(Some(match bag {
            V::C(c) => match c.stage_graph() {
                Some(g) => g
                    .into_iter()
                    .map(|(key, n)| Copies {
                        key,
                        held: yes(),
                        count: V::C(n),
                    })
                    .collect(),
                None => return Ok(None),
            },
            V::Map {
                keys, dom, vals, ..
            } => {
                let mut out = Vec::new();
                for (i, n) in vals.iter().enumerate() {
                    out.push(Copies {
                        key: keys.list[i].clone(),
                        held: self.dom_bit(cx, dom, i),
                        count: n.clone(),
                    });
                }
                out
            }
            V::Seq(t, c, _) => {
                let Ty::Seq { cap: Some(cap), .. } = &**t else {
                    return Err(format!("BagsExt!FoldBag of the sequence {bag:?}").into());
                };
                let len = self.seq_len(cx, t, c);
                let mut out = Vec::new();
                for k in 1..=*cap as i64 {
                    let held = self.arith(cx, "<=", V::C(Value::Int(k)), len.clone())?;
                    let n = self.seq_at(cx, t, c, &V::C(Value::Int(k)))?;
                    out.push(Copies {
                        key: Value::Int(k),
                        held,
                        count: n,
                    });
                }
                out
            }
            // a record is a function of its fields, those of its field set
            V::Var(u, c, fields) => {
                let shape = V::E(u.clone(), c.clone());
                let mut out = Vec::new();
                for (f, n) in fields {
                    out.push(Copies {
                        key: self.order.string(f.clone()),
                        held: self.has_field(cx, &shape, f)?,
                        count: n.clone(),
                    });
                }
                out
            }
            V::RtFun(f) => {
                let mut out = Vec::new();
                for (m, has, n) in f.listed()?.1 {
                    let V::C(key) = m else {
                        return Err(format!(
                            "BagsExt!FoldBag of a function over a runtime set of {m:?}"
                        )
                        .into());
                    };
                    out.push(Copies {
                        key: key.clone(),
                        held: has.clone(),
                        count: n.clone(),
                    });
                }
                out
            }
            V::H(_) => {
                return Err("BagsExt!FoldBag of a bag the model holds interned".into());
            }
            V::I(_) | V::B(_) | V::Set(..) | V::Elems(_) | V::X(_) | V::Sparse(..) => {
                return Ok(None);
            }
            _ => match graph(&self.order, bag) {
                Some(g) => g
                    .into_iter()
                    .map(|(key, n)| Copies {
                        key,
                        held: yes(),
                        count: n,
                    })
                    .collect(),
                None => return Err(format!("BagsExt!FoldBag of {bag:?}").into()),
            },
        }))
    }

    /// Whether folding `op` over `copies` from `base` gives one result in every order of the
    /// keys, as the interpreter decides it: `+` and `*` of integers where no order can pass
    /// TLC's 32-bit integers, and `/\` and `\/` of Booleans. A multiplicity that is a
    /// constant other than a positive integer is refused, as TLC's error at it may follow
    /// another key's in TLC's order
    fn order_free(&self, op: &Bind<'a>, base: &V, copies: &[Copies]) -> bool {
        let Some(how) = commuting(op) else {
            return false;
        };
        let mut counts = Vec::with_capacity(copies.len());
        for c in copies {
            match &c.count {
                V::C(Value::Int(n)) if *n > 0 => counts.push(*n),
                V::C(_) => return false,
                v => match self.irange(v) {
                    Some((_, hi)) => counts.push(hi.max(0)),
                    None => return false,
                },
            }
        }
        let keys = || copies.iter().map(|c| &c.key);
        let (lo32, hi32) = (i128::from(i32::MIN), i128::from(i32::MAX));
        match how {
            Commuting::And | Commuting::Or => {
                matches!(base, V::C(Value::Bool(_)) | V::B(_))
                    && keys().all(|k| matches!(k, Value::Bool(_)))
            }
            Commuting::Plus => {
                let Some((blo, bhi)) = self.irange(base) else {
                    return false;
                };
                let (mut pos, mut neg) = (0i128, 0i128);
                for (k, n) in keys().zip(&counts) {
                    let Value::Int(k) = k else { return false };
                    let term = i128::from(*k).saturating_mul(i128::from(*n));
                    if term >= 0 {
                        pos = pos.saturating_add(term);
                    } else {
                        neg = neg.saturating_add(term);
                    }
                }
                i128::from(blo).saturating_add(neg) >= lo32
                    && i128::from(bhi).saturating_add(pos) <= hi32
            }
            Commuting::Times => {
                let Some((blo, bhi)) = self.irange(base) else {
                    return false;
                };
                if !keys().all(|k| matches!(k, Value::Int(_))) {
                    return false;
                }
                if (blo, bhi) == (0, 0) {
                    return true;
                }
                // a permutation may multiply every other key before a zero one
                let mut mag = i128::from(blo).abs().max(i128::from(bhi).abs());
                for (k, n) in keys().zip(&counts) {
                    let Value::Int(k) = k else { return false };
                    let ak = i128::from(*k).abs();
                    if ak <= 1 {
                        continue;
                    }
                    for _ in 0..*n {
                        mag = mag.saturating_mul(ak);
                        if mag > hi32 {
                            return false;
                        }
                    }
                }
                mag <= hi32
            }
        }
    }

    /// `Quantify(s, op)` as TLC's Java computes it, `s` evaluated: the members of `s` its
    /// test holds of, counted in TLC's order of `s`
    pub(super) fn quantify(&self, cx: &mut Cx, s: V, op: &Bind<'a>) -> R<V> {
        if let V::C(c) = &s {
            let too_many = || {
                crate::univ::eval_error(format!(
                    "Attempted to apply the operator overridden by the Java method\n{QUANTIFY_METHOD},\nbut it produced the following error:\nAttempted to construct a set with too many elements (>{}).",
                    self.read_builtins(|b| b.max_set_size())
                ))
            };
            let fail =
                |m: crate::univ::Fault| self.with_effects(|b| b.fail(m.clone())).unwrap_or(m);
            match c {
                Value::Set(_) => {}
                Value::Lazy(sym) => match &**sym {
                    // listed into an array of their exact size, which -maxSetSize does not bound
                    Lazy::Interval(..) | Lazy::Subset(_) | Lazy::Perms(_) => {}
                    Lazy::Held(_, _) => return Err(fail(too_many())),
                    Lazy::Product(_) | Lazy::FunSet(..) | Lazy::RecSet(_) => match c.count() {
                        Some(n) if n <= u128::from(self.value_vec_bound()) => {}
                        Some(_) => return Err(fail(too_many())),
                        None => return Err(format!("FiniteSetsExt!Quantify of the set {c}").into()),
                    },
                    _ => {
                        return Err(format!(
                            "FiniteSetsExt!Quantify of the set {c}, which TLC may not list"
                        )
                        .into());
                    }
                },
                _ => {
                    return Err(fail(crate::univ::module_error(format!(
                        "The first argument of Quantify should be a set, but instead it is:\n{c}"
                    ))));
                }
            }
        }
        let members = self.domain_vals_of(cx, &s, true)?;
        if !matches!(s, V::C(_)) && members.len() as u64 > self.value_vec_bound() {
            return Err(format!(
                "FiniteSetsExt!Quantify of a runtime set that may hold more than {} members, \
                 which TLC lists or not depending on how it built the set",
                self.value_vec_bound()
            )
            .into());
        }
        let mut n: i64 = 0;
        let mut runtime: Vec<V> = Vec::new();
        for (x, held) in members {
            let test = |cx: &mut Cx| self.call_vals(cx, op, vec![x.clone()]);
            let r = match &held {
                V::C(Value::Bool(false)) => continue,
                V::C(Value::Bool(true)) => test(cx)?,
                h => match Self::under(cx, &bv(h)?, true, test) {
                    // an error on constants is TLC's only where the set holds the member
                    Err(m) if m.is_tlc_error() => {
                        let out = self.not(cx, h.clone())?;
                        self.check(cx, bv(&out)?, Kind::Error(crate::univ::raise_of(&m)));
                        continue;
                    }
                    r => r?,
                },
            };
            match r {
                V::C(Value::Bool(true)) if matches!(held, V::C(_)) => n += 1,
                V::C(Value::Bool(false)) => {}
                r @ (V::C(Value::Bool(true)) | V::B(_)) => {
                    if runtime.len() as u64 >= MAX_RUNTIME_STEPS {
                        return Err(format!(
                            "FiniteSetsExt!Quantify testing more than {MAX_RUNTIME_STEPS} members at run time"
                        ).into());
                    }
                    runtime.push(self.and(cx, held, r)?);
                }
                // TLC prints the operator in its error, which the generator does not
                r => {
                    return Err(format!(
                        "FiniteSetsExt!Quantify's test giving the non-Boolean {r:?}, whose error \
                         TLC prints with the operator"
                    )
                    .into());
                }
            }
        }
        let most = n + runtime.len() as i64;
        let mut count = V::C(Value::Int(n));
        for hit in runtime {
            let one = self.select(cx, &hit, V::C(Value::Int(1)), V::C(Value::Int(0)))?;
            count = self.arith(cx, "+", count, one)?;
        }
        Ok(match count {
            V::I(c) => self.ti(cx, c, Some((n, most))),
            v => v,
        })
    }
}
