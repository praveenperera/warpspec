//! Functions over runtime domains: `[x \in S |-> e]` where `S` is known only at run time
//!
//! Such a function is staged as `V::RtFun`: its domain, and for each member the domain may
//! hold (each value of a bitset's universe, or each slot of a sparse set) that member,
//! whether the domain holds it, and the body's value there. Applying it tests membership
//! (outside the domain is TLC's error) and selects the entry whose member matches

use super::*;

type Entry = (V, V, V);

/// A held lambda can be applied in written order even if TLC cannot list its graph
#[derive(Clone, Debug)]
pub struct Function {
    domain: Domain,
    entries: Vec<Entry>,
}

#[derive(Clone, Debug)]
enum Domain {
    Enumerable(Box<V>),
    ApplyOnly(Box<V>),
}

impl Function {
    fn enumerable(domain: V, entries: Vec<Entry>) -> Self {
        Self {
            domain: Domain::Enumerable(Box::new(domain)),
            entries,
        }
    }

    pub(super) fn apply_only(domain: V, entries: Vec<Entry>) -> Self {
        Self {
            domain: Domain::ApplyOnly(Box::new(domain)),
            entries,
        }
    }

    /// Listing a lambda as a function would normalize its domain
    pub(super) fn listed(&self) -> R<(&V, &[Entry])> {
        match &self.domain {
            Domain::Enumerable(d) => Ok((d, &self.entries)),
            Domain::ApplyOnly(_) => {
                Err("listing a held function whose domain TLC cannot sort".into())
            }
        }
    }

    // structural visitors track code and representation without evaluating the function
    pub(super) fn parts(&self) -> impl Iterator<Item = &V> {
        let (Domain::Enumerable(d) | Domain::ApplyOnly(d)) = &self.domain;
        std::iter::once(d.as_ref()).chain(self.entries.iter().flat_map(|(k, g, v)| [k, g, v]))
    }

    pub(super) fn images(&self) -> impl Iterator<Item = &V> {
        self.entries.iter().map(|(_, _, x)| x)
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// `[x \in S |-> e]` for one bound over a set known only at run time, reusing the already
    /// evaluated bound set `sets` and enumerated `combos`; None when the bound's domain is
    /// constant or every member is constant and surely in the domain, which the constant-domain
    /// path stages
    pub(super) fn rtfun_cons(
        &self,
        cx: &mut Cx,
        bounds: &'a [Bound],
        sets: &[V],
        combos: &[(Env<'a>, V, Vec<String>)],
        body: &'a Ast,
    ) -> R<Option<V>> {
        let ([b], [dom]) = (bounds, sets) else {
            return Ok(None);
        };
        if b.tuple || b.names.len() != 1 || matches!(dom, V::C(_)) {
            return Ok(None);
        }
        // every member constant and surely in the domain: the constant-domain path
        if combos.iter().all(|(e2, g, _)| {
            matches!(g, V::C(Value::Bool(true)))
                && matches!(lookup(e2, &b.names[0]), Some(Bind::Val(V::C(_))))
        }) {
            return Ok(None);
        }
        let dom = self.materialize(cx, dom)?;
        let mut entries = Vec::new();
        for (e2, g, _) in combos {
            if matches!(g, V::C(Value::Bool(false))) {
                continue;
            }
            let Some(Bind::Val(key)) = lookup(e2, &b.names[0]) else {
                unreachable!()
            };
            let key = key.clone();
            // a member TLC could not evaluate the body on is its error where it is one
            if let Some(v) = self.member_ev(cx, e2, g, body)? {
                entries.push((key, g.clone(), v));
            }
        }
        Ok(Some(V::RtFun(Function::enumerable(dom, entries))))
    }

    /// `f[k]` for a function over a runtime domain
    pub(super) fn rtfun_apply(&self, cx: &mut Cx, f: &V, k: &V) -> R<V> {
        let V::RtFun(fun) = f else { unreachable!() };
        let inside = match &fun.domain {
            Domain::ApplyOnly(dom) => self.mem(cx, k, dom)?,
            Domain::Enumerable(dom) => self.holds(cx, k, dom)?,
        };
        match &inside {
            V::C(Value::Bool(true)) => {}
            V::C(Value::Bool(false)) => {
                return Err(crate::univ::eval_error(format!(
                    "{k:?} outside a function's domain"
                )));
            }
            _ => self.check(cx, bv(&inside)?, Kind::Error(crate::stage::Raise::Core)),
        }
        let mut cands = Vec::new();
        for (key, g, v) in &fun.entries {
            let same = self.eq(cx, k, key)?;
            let hit = self.and(cx, g.clone(), same)?;
            if matches!(hit, V::C(Value::Bool(false))) {
                continue;
            }
            let sure = matches!(hit, V::C(Value::Bool(true)));
            cands.push((hit, v.clone()));
            if sure {
                break;
            }
        }
        let mut acc: Option<V> = None;
        for (hit, v) in cands.into_iter().rev() {
            acc = Some(match acc {
                None => v,
                Some(rest) => self.select(cx, &hit, v, rest)?,
            });
        }
        acc.ok_or_else(|| crate::univ::eval_error(format!("{k:?} outside a function's domain")))
    }

    /// The domain of a function-like value, as a set
    fn fn_domain(&self, f: &V) -> R<Option<V>> {
        Ok(match f {
            V::RtFun(fun) => Some(fun.listed()?.0.clone()),
            _ => graph(&self.order, f).map(|g| {
                V::C(
                    self.order
                        .tracker
                        .stage_set(g.into_iter().map(|(k, _)| k).collect()),
                )
            }),
        })
    }

    /// `a = b` where either is a function over a runtime domain: equal domains, and equal
    /// values at each member of them
    pub(super) fn rtfun_eq(&self, cx: &mut Cx, a: &V, b: &V) -> R<V> {
        let (m, other) = if matches!(a, V::RtFun(..)) {
            (a, b)
        } else {
            (b, a)
        };
        let V::RtFun(fun) = m else { unreachable!() };
        let (dom, es) = fun.listed()?;
        match other {
            V::Seq(t, c, _) => return self.rtfun_eq_seq(cx, m, t, c),
            // a function among several: equal to the one it is
            V::E(u, _) => {
                let mut acc = V::C(Value::Bool(false));
                for y in u.list.clone() {
                    let is = self.eq(cx, other, &V::C(y.clone()))?;
                    if matches!(is, V::C(Value::Bool(false))) {
                        continue;
                    }
                    let e = match &is {
                        V::B(g) => Self::under(cx, g, true, |cx| self.rtfun_eq(cx, m, &V::C(y)))?,
                        _ => self.rtfun_eq(cx, m, &V::C(y))?,
                    };
                    let both = self.and(cx, is, e)?;
                    acc = self.or(cx, acc, both)?;
                }
                return Ok(acc);
            }
            _ => {}
        }
        let Some(od) = self.fn_domain(other)? else {
            return Err(
                format!("comparing a function over a runtime domain with {other:?}").into(),
            );
        };
        let same = self.eq(cx, dom, &od)?;
        if matches!(same, V::C(Value::Bool(false))) {
            return Ok(same);
        }
        let mut acc = same.clone();
        for (key, g, v) in es {
            // the other function is applied only at a member of both domains, so a constant
            // function is never applied, at generation time, outside its own
            let reach = self.and(cx, same.clone(), g.clone())?;
            let inside = self.holds(cx, key, &od)?;
            let reach = self.and(cx, reach, inside)?;
            let w = match &reach {
                V::C(Value::Bool(false)) => continue,
                V::B(c) => Self::under(cx, c, true, |cx| self.apply(cx, other, key))?,
                _ => self.apply(cx, other, key)?,
            };
            let e = self.eq(cx, v, &w)?;
            let out = self.not(cx, g.clone())?;
            let ok = self.or(cx, out, e)?;
            acc = self.and(cx, acc, ok)?;
        }
        Ok(acc)
    }

    /// `m = q` for a function `m` over a runtime domain and a sequence `q` (of type `t`,
    /// code `c`): the domain has Len(q) members, each in 1..Len(q), and the values agree
    fn rtfun_eq_seq(&self, cx: &mut Cx, m: &V, t: &Ty, c: &super::Root) -> R<V> {
        let V::RtFun(fun) = m else { unreachable!() };
        let (_, es) = fun.listed()?;
        let len = self.seq_len(cx, t, c);
        let mut count = V::C(Value::Int(0));
        let mut acc = V::C(Value::Bool(true));
        for (key, g, _) in es {
            let one = self.select(cx, g, V::C(Value::Int(1)), V::C(Value::Int(0)))?;
            count = self.arith(cx, "+", count, one)?;
            let inside = match key {
                V::C(Value::Int(_)) | V::I(_) => {
                    let lo = self.arith(cx, ">=", key.clone(), V::C(Value::Int(1)))?;
                    let hi = self.arith(cx, "<=", key.clone(), len.clone())?;
                    self.and(cx, lo, hi)?
                }
                _ => V::C(Value::Bool(false)),
            };
            let out = self.not(cx, g.clone())?;
            let ok = self.or(cx, out, inside)?;
            acc = self.and(cx, acc, ok)?;
        }
        let sized = self.eq(cx, &count, &len)?;
        let same = self.and(cx, acc, sized)?;
        if matches!(same, V::C(Value::Bool(false))) {
            return Ok(same);
        }
        let mut acc = same.clone();
        for (key, g, v) in es {
            let reach = self.and(cx, same.clone(), g.clone())?;
            let w = match &reach {
                V::C(Value::Bool(false)) => continue,
                V::B(r) => Self::under(cx, r, true, |cx| self.seq_at(cx, t, c, key))?,
                _ => self.seq_at(cx, t, c, key)?,
            };
            let e = self.eq(cx, v, &w)?;
            let out = self.not(cx, g.clone())?;
            let ok = self.or(cx, out, e)?;
            acc = self.and(cx, acc, ok)?;
        }
        Ok(acc)
    }

    /// A function over a runtime domain as the record (`is_rec`) or function on the constant
    /// domain `keys` it must have to be stored there; another domain cannot be encoded and stops
    /// the run
    pub(super) fn rtfun_on(&self, cx: &mut Cx, f: &V, keys: &[Value], is_rec: bool) -> R<V> {
        let V::RtFun(fun) = f else { unreachable!() };
        let (dom, _) = fun.listed()?;
        let same = self.eq(cx, dom, &V::C(self.order.tracker.stage_set(keys.to_vec())))?;
        if !matches!(same, V::C(Value::Bool(true))) {
            let k = self
                .round
                .sites
                .overflow(Why::EncodingLimit, "function", "its fixed domain");
            self.check(cx, bv(&same)?, k);
        }
        let mut g = Vec::new();
        for k in keys {
            let v = match &same {
                V::B(c) => {
                    Self::under(cx, c, true, |cx| self.rtfun_apply(cx, f, &V::C(k.clone())))?
                }
                V::C(Value::Bool(false)) => {
                    return Ok(if is_rec {
                        V::Rec(vec![])
                    } else {
                        V::fun(vec![])
                    });
                }
                _ => self.rtfun_apply(cx, f, &V::C(k.clone()))?,
            };
            g.push((k.clone(), v));
        }
        if is_rec {
            Ok(norm(
                &self.order,
                V::Rec(
                    g.into_iter()
                        .map(|(k, v)| {
                            let Value::Str(n) = k else {
                                unreachable!("record keys are strings")
                            };
                            (n.to_string(), v)
                        })
                        .collect(),
                ),
            ))
        } else {
            Ok(norm(&self.order, V::fun(g)))
        }
    }

    /// `f \in S` for a function over a runtime domain: a function set by its domain and
    /// range, any other set member by member
    pub(super) fn rtfun_mem(&self, cx: &mut Cx, f: &V, s: &V) -> R<V> {
        let V::RtFun(fun) = f else { unreachable!() };
        let (dom, es) = fun.listed()?;
        let parts = match s {
            V::C(Value::Lazy(sym)) => match &**sym {
                Lazy::FunSet(d, c) => {
                    let d = self.materialize_small_interval(d.clone());
                    Some((V::C(d), V::C(c.clone())))
                }
                _ => None,
            },
            V::X(sx) => match &**sx {
                SetX::FuncSet(d, c, _) => Some((d.clone(), c.clone())),
                _ => None,
            },
            _ => None,
        };
        if let Some((d, c)) = parts {
            // TLC tests the range only for a function of the set's domain, so a value
            // outside the range of one with another domain is no error
            let same = self.eq(cx, dom, &d)?;
            if matches!(same, V::C(Value::Bool(false))) {
                return Ok(same);
            }
            let mut acc = same.clone();
            for (_, g, v) in es {
                if matches!(g, V::C(Value::Bool(false))) {
                    continue;
                }
                let guards: Vec<&super::Root> = [&same, g]
                    .into_iter()
                    .filter_map(|x| match x {
                        V::B(c) => Some(c),
                        _ => None,
                    })
                    .collect();
                // a value staging finds outside the range's kind is TLC's error only where
                // the guards say the test is reached
                let inside = Self::under_all(cx, &guards, |cx| match self.mem(cx, v, &c) {
                    Err(m) if m.is_tlc_error() && !guards.is_empty() => {
                        self.check(cx, false.into(), Kind::Error(crate::stage::Raise::Core));
                        Ok(V::C(Value::Bool(false)))
                    }
                    r => r,
                })?;
                let out = self.not(cx, g.clone())?;
                let ok = self.or(cx, out, inside)?;
                acc = self.and(cx, acc, ok)?;
            }
            return Ok(acc);
        }
        let mut acc = V::C(Value::Bool(false));
        for (y, g) in self.domain_vals_of(cx, s, false)? {
            let e = self.eq(cx, f, &y)?;
            let hit = self.and(cx, g, e)?;
            acc = self.or(cx, acc, hit)?;
        }
        Ok(acc)
    }

    /// `IF c THEN a ELSE b` between functions over runtime domains with the same candidate
    /// members, such as two over one bitset's universe
    pub(super) fn rtfun_select(&self, cx: &mut Cx, c: &V, a: &V, b: &V) -> R<V> {
        let (V::RtFun(fa), V::RtFun(fb)) = (a, b) else {
            return Err(format!(
                "IF between a function over a runtime domain and {:?}",
                if matches!(a, V::RtFun(..)) { b } else { a }
            )
            .into());
        };
        let (da, ea) = fa.listed()?;
        let (db, eb) = fb.listed()?;
        // two functions over one sparse set: one entry per slot of it in each, whose
        // members are the same values staged twice, so only the bodies differ
        if matches!(da, V::Sparse(..))
            && ea.len() == eb.len()
            && format!("{da:?}") == format!("{db:?}")
        {
            let mut es = Vec::new();
            for ((k, g, v), (_, _, w)) in ea.iter().zip(eb) {
                let v2 = self.select(cx, c, v.clone(), w.clone())?;
                es.push((k.clone(), g.clone(), v2));
            }
            return Ok(V::RtFun(Function::enumerable(da.clone(), es)));
        }
        let same_keys = ea.len() == eb.len()
            && ea
                .iter()
                .zip(eb)
                .all(|((k, _, _), (j, _, _))| matches!((k, j), (V::C(x), V::C(y)) if x == y));
        if !same_keys {
            return Err("IF between functions over runtime domains with different members".into());
        }
        let dom = self.select(cx, c, da.clone(), db.clone())?;
        let mut es = Vec::new();
        for ((k, g, v), (_, h, w)) in ea.iter().zip(eb) {
            let g2 = self.select(cx, c, g.clone(), h.clone())?;
            let v2 = self.select(cx, c, v.clone(), w.clone())?;
            es.push((k.clone(), g2, v2));
        }
        Ok(V::RtFun(Function::enumerable(dom, es)))
    }
}
