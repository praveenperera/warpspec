//! Action enumeration into slots, following TLC's successor semantics
//!
//! TLC's `getNextStates` walks an action as a conjunction list with a continuation: a
//! disjunction, an `\E`, an `x' \in S`, or an action-level IF or CASE forks the walk,
//! and each completed branch yields one successor. So a guard `A \/ B` with both true
//! yields the successor twice. With the cfg's constants known every fork is over a
//! constant set, so the walk unrolls at generation time into a flat list of slots, each
//! with literal bindings: guards over the current state (which become one bit of the
//! enabled mask), guards that read primed variables, and the primed assignments

use crate::cv::{CV, EVAL_ERROR, R, Sym};
use crate::stage::{
    Bind, CacheId, Cx, Env, FAMILY_COPY_BYTES, FAMILY_LEVELS, FAMILY_MIN, FAMILY_SPAN, Fresh, Gen,
    Kind, OriginTree, SetX, V, ViewNorm, WITNESS_ELEMS, bind, bound_before_enabled, is_fresh,
    lookup,
};
use std::collections::BTreeSet;
use std::rc::Rc;
use warpspec_syntax::lower::{Ast, Bound, Def};

/// Above this many members, an action-level `\E` over a constant set in a model that holds
/// interned values walks the set in one family slot rather than a slot per member
const FAMILY_CONST_MIN: usize = 64;

/// The code of an integer value
fn int_code(v: &V) -> String {
    match v {
        V::C(CV::Int(n)) => crate::stage::int_lit(*n),
        V::I(c) => c.clone(),
        _ => unreachable!("an integer"),
    }
}

/// Action composition
pub const CDOT: &str = "\\cdot";

/// What TLC's top-level `defns` table holds for a name in the cfg file
#[derive(Clone, Copy, Debug)]
pub enum CfgBinding<'s, 'a> {
    /// A standard module Java method (directly, even with a cfg value override, or via `x <- StdOp`)
    JavaMethod(&'s str),
    /// A spec definition, declared constant, cfg table, or user/built-in `<-` substitution
    Def(&'a Def),
    /// Defined in the root scope by an unlowered non-Java module (such as `TLAPS` or `Reals`),
    /// which TLC evaluates as a TLA+ definition but the generator skips
    Skipped(&'s str),
    /// Not defined in the spec
    Undefined,
}

impl<'a> Gen<'a> {
    /// Records the action a branch is named for, in the order Next reaches it, so coverage
    /// can list one no slot takes where TLC lists it
    pub(crate) fn note_action(&self, br: &Cx) {
        if let Some(n) = &br.act.name {
            let base = n.split_once('(').map_or(n.as_str(), |(b, _)| b);
            let mut seen = self.actions.borrow_mut();
            if !seen.iter().any(|a| a == base) {
                seen.push(base.to_string());
            }
        }
    }

    fn guard(&self, br: Cx, v: V) -> R<Option<Cx>> {
        self.note_action(&br);
        let mut br = br;
        Ok(match v {
            V::C(CV::Bool(true)) => Some(br),
            // errors raised and effects run before a guard that never holds are still TLC's
            V::C(CV::Bool(false))
                if br.err_at.is_empty()
                    && br.effects.run().is_empty()
                    && br.effects.start().is_empty() =>
            {
                // the action the branch is named for when it ends here, which TLC lists at 0:0
                // unless another branch of it builds a successor
                if let Some(n) = &br.act.name {
                    let base = n.split_once('(').map_or(n.as_str(), |(b, _)| b);
                    self.dead_actions.borrow_mut().insert(base.to_string());
                }
                None
            }
            V::C(CV::Bool(false)) => {
                br.dead = true;
                Some(br)
            }
            V::B(c) => {
                self.raise_cuts_read_by(&mut br, &c);
                if br.used_prime {
                    br.post.push(c);
                } else {
                    br.pre.push(c);
                }
                Some(br)
            }
            _ => return Err(format!("action guard is not a boolean: {v:?}")),
        })
    }

    /// Folds a primeless fork into branch `br` as a guard plus a branch count, so its
    /// branches, which all yield the same successor, stay one slot
    fn count_guard(&self, mut br: Cx, env: &Env<'a>, e: &'a Ast) -> R<Option<Cx>> {
        br.used_prime = false;
        let sets = self.rt.sets();
        let m = self.mult(&mut br, env, e)?;
        // a fork of at most one branch, such as an action's `\A` whose instances do not fork,
        // runs every write before its one successor in TLC too
        let one_branch =
            matches!(m, V::C(CV::Int(0 | 1))) || self.irange(&m).is_some_and(|(_, hi)| hi <= 1);
        if self.rt.sets() > sets && !one_branch {
            self.forked_sets.set(true);
        }
        match m {
            V::C(CV::Int(0)) => self.guard(br, V::C(CV::Bool(false))),
            V::C(CV::Int(1)) => Ok(Some(br)),
            V::C(CV::Int(_)) => {
                br.mult.push(m);
                Ok(Some(br))
            }
            _ => {
                let g = self.positive(&mut br, m.clone())?;
                let used = br.used_prime;
                let Some(mut b) = self.guard(br, g)? else {
                    return Ok(None);
                };
                b.used_prime = used;
                b.mult.push(m);
                Ok(Some(b))
            }
        }
    }

    /// Evaluates `e` as a guard in branch `br`
    fn guard_expr(&self, mut br: Cx, env: &Env<'a>, e: &'a Ast) -> R<Option<Cx>> {
        br.used_prime = false;
        let truncs = br.truncs;
        let (v, seen) = self.ev_watching(&mut br, env, e)?;
        match v {
            // the cap that cut the Append short also bounds its length, so a guard such as
            // `Len(Append(s, x)) > N` folds to false whatever TLC finds, and dropping the
            // branch would drop the check that catches the cut; where no successor is built the
            // check is kept where the guards before it hold, so the branch stays to raise it
            Some(V::C(CV::Bool(false))) if br.truncs > truncs && !br.builds_nothing() => Err(
                "a guard that appends past the sequence capacity a CONSTRAINT bounds, and is false by that bound alone, is not supported"
                    .into(),
            ),
            Some(v @ V::C(CV::Bool(_))) => {
                self.raise_folded_cuts(&mut br, &seen);
                self.guard(br, v)
            }
            Some(v) => self.guard(br, v),
            None => Ok(Some(br)),
        }
    }

    /// Evaluates `e` in branch `br` as `ev_branch` does, with the variables it reads primed
    fn ev_watching(
        &self,
        br: &mut Cx,
        env: &Env<'a>,
        e: &'a Ast,
    ) -> R<(Option<V>, BTreeSet<String>)> {
        let outer = br.primed_seen.replace(BTreeSet::new());
        let r = self.ev_branch(br, env, e);
        let seen = std::mem::replace(&mut br.primed_seen, outer).unwrap_or_default();
        if let Some(o) = &mut br.primed_seen {
            o.extend(seen.iter().cloned());
        }
        Ok((r?, seen))
    }

    /// Raises the cut of each value an Append cut short that a guard or IF condition, which
    /// folded to a constant, read through the variables `seen` it read primed: the cap that cut
    /// it, such as `Len(s') > N` past a cap of N, can decide the fold alone, so TLC may find
    /// the other value, and the run stops where the guards before it hold
    fn raise_folded_cuts(&self, br: &mut Cx, seen: &BTreeSet<String>) {
        let held: Vec<V> = seen
            .iter()
            .filter_map(|n| br.assigns.get(n).cloned())
            .collect();
        self.raise_cuts(br, |stmts, t| {
            held.iter().any(|v| crate::stage::v_reads(stmts, v, t))
        });
    }

    /// Evaluates `e` in branch `br`, or ends the branch at a TLA+ evaluation error, which TLC
    /// raises only when the branch's guards so far hold. A branch with no guard would raise it
    /// in every state, more likely a gap in the staging than in the spec, so it stays fatal,
    /// unless a search for a witness may stop at an earlier branch first
    fn ev_branch(&self, br: &mut Cx, env: &Env<'a>, e: &'a Ast) -> R<Option<V>> {
        let mark = (br.checks.len(), br.err_at.len());
        match self.ev(br, env, e) {
            Ok(v) => Ok(Some(v)),
            Err(m) => self.fail_branch(br, mark, m).map(|()| None),
        }
    }

    /// Ends branch `br` at error `m`, raised by staging that began when the branch had the
    /// checks and errors `mark` counts, as `ev_branch` does; any other error stays fatal
    fn fail_branch(&self, br: &mut Cx, mark: (usize, usize), m: String) -> R<()> {
        // under --tlc-ints an error of TLC's integer arithmetic in an action (an overflow,
        // 0^0, a negative exponent) is TLC's error, never a gap in the staging
        let overflow = self.tlc_ints
            && !br.init
            && m.strip_prefix(EVAL_ERROR)
                .is_some_and(crate::stage::is_int_error);
        // an Init branch that raises ends there, as TLC finds the states before it first
        let in_init = br.when == crate::rt::When::Init;
        let guarded =
            br.witness || overflow || in_init || !(br.pre.is_empty() && br.post.is_empty());
        if !(m.starts_with(EVAL_ERROR) && guarded) {
            return Err(m);
        }
        br.checks.truncate(mark.0);
        br.err_at.truncate(mark.1);
        br.checks.push(("false".into(), Kind::Error));
        br.failed = Some(m[EVAL_ERROR.len()..].to_string());
        Ok(())
    }

    fn is_var(&self, n: &str) -> bool {
        self.vars.iter().any(|v| v == n)
    }

    /// The variable an assignment target names: `x'` in Next, `x` in Init, also through an
    /// operator parameter that was passed one, and through the substitution of a variable of a
    /// parameterized instance
    fn target(&self, br: &Cx, env: &Env<'a>, lhs: &'a Ast) -> Option<String> {
        self.target_at(br.init, &br.fresh, env, lhs, false)
    }

    /// `target` for `lhs`, which sits under a prime when `primed`, with the fresh variables
    /// `fresh` (`Cx::fresh`)
    fn target_at(
        &self,
        init: bool,
        fresh: &Fresh,
        env: &Env<'a>,
        lhs: &'a Ast,
        primed: bool,
    ) -> Option<String> {
        match lhs {
            Ast::Prime(x) if !init && !primed => self.target_at(init, fresh, env, x, true),
            Ast::Ident(v) if primed && self.is_var(v) && lookup(env, v).is_none() => {
                Some(v.clone())
            }
            Ast::Ident(v) if primed && is_fresh(fresh, v) && lookup(env, v).is_none() => {
                Some(v.clone())
            }
            Ast::Ident(n) => match lookup(env, n) {
                // q' for a parameter q passed a variable
                Some(Bind::Lazy(a, e2, _))
                    if !primed || matches!(a, Ast::Ident(_) | Ast::Apply(..)) =>
                {
                    let e2 = e2.clone();
                    self.target_at(init, &self.narrowed(fresh, a), &e2, a, primed)
                }
                Some(_) => None,
                None if !primed && init && self.is_var(n) => Some(n.clone()),
                None => self
                    .alias(n)
                    .and_then(|a| self.target_at(init, fresh, &None, a, primed)),
            },
            // `P!__sub_v(k)` for `P(k) == INSTANCE M WITH v <- e`: the variable e names with the
            // instance's arguments; under ENABLED such a v is refused when primed (`Cx::fresh`)
            Ast::Apply(n, args)
                if !is_fresh(fresh, n)
                    && self.abstract_vars.contains(n)
                    && lookup(env, n).is_none() =>
            {
                let (body, e) = self.user_call(env, n, args).ok()??;
                self.target_at(init, fresh, &e, body, primed)
            }
            _ => None,
        }
    }

    /// The name a nullary definition such as `x == v` stands for, as INSTANCE's `contents <- v`
    /// defines one; `x` is then the variable `v` wherever it is assigned
    fn alias(&self, n: &str) -> Option<&'a Ast> {
        let n = self.resolve_subst(n)?;
        match self.defs.get(n).copied() {
            Some(d) if d.params.is_empty() && matches!(d.body, Ast::Ident(_)) => Some(&d.body),
            _ => None,
        }
    }

    /// For an `\E x \in D` over a large runtime domain, the branch with x bound to the
    /// value a new loop level of the slot is at, so one family slot walks the domain at run
    /// time instead of one slot per value. D is `SUBSET S` for a runtime set S of more than
    /// `FAMILY_MIN` candidates, or a range `a..b`, or a product of ranges, with runtime ends
    /// spanning more than `FAMILY_SPAN` values (a level per range)
    ///
    /// A subset level walks the subsets in increasing order from the empty set, as TLC's
    /// normalized enumeration does: its cursor is 0 before the empty set and after each
    /// subset holds the next with bit 63 set. A range level's cursor is 0 before `a`, or
    /// one more than the offset from `a`
    fn family(
        &self,
        br: &Cx,
        env: &Env<'a>,
        bounds: &'a [Bound],
        site: usize,
    ) -> R<Option<(Cx, Env<'a>)>> {
        if br.init || br.no_family || self.unroll_sites.borrow().contains(&site) {
            return Ok(None);
        }
        let [b] = bounds else { return Ok(None) };
        if b.tuple || b.names.len() != 1 {
            return Ok(None);
        }
        let name = &b.names[0];
        // a witness search's loop steps a cursor of its own (`Gen::witness_loop`)
        let it: &str = br.cursor.as_deref().unwrap_or("it");
        let mut b0 = br.clone();
        b0.used_prime = false;
        let ranges: Option<Vec<(&'a Ast, &'a Ast)>> = match &b.set {
            Ast::Bin("..", lo, hi) => Some(vec![(&**lo, &**hi)]),
            Ast::Product(ps) => ps
                .iter()
                .map(|p| match p {
                    Ast::Bin("..", lo, hi) => Some((&**lo, &**hi)),
                    _ => None,
                })
                .collect(),
            _ => None,
        };
        let value = if let Some(ranges) = ranges {
            if br.family.len() + ranges.len() > FAMILY_LEVELS {
                return Ok(None);
            }
            let mut ends = Vec::new();
            let mut span = 1i64;
            for (lo, hi) in &ranges {
                let lo = self.ev(&mut b0, env, lo)?;
                let hi = self.ev(&mut b0, env, hi)?;
                if !matches!(lo, V::C(CV::Int(_)) | V::I(_))
                    || !matches!(hi, V::C(CV::Int(_)) | V::I(_))
                {
                    return Ok(None);
                }
                span = match (self.irange(&lo), self.irange(&hi)) {
                    (Some((l, _)), Some((_, h))) => span.saturating_mul((h - l + 1).max(0)),
                    _ => i64::MAX,
                };
                ends.push((lo, hi));
            }
            if span <= FAMILY_SPAN
                || ends
                    .iter()
                    .all(|(l, h)| matches!((l, h), (V::C(_), V::C(_))))
            {
                return Ok(None);
            }
            let mut xs = Vec::new();
            for (lo, hi) in ends {
                let j = b0.family.len();
                let (Some((lmin, _)), Some((_, hmax))) = (self.irange(&lo), self.irange(&hi))
                else {
                    return Ok(None);
                };
                let (lo, hi) = (int_code(&lo), int_code(&hi));
                let x = self.ti(
                    &mut b0,
                    format!(
                        "if {it}[{j}] == 0 {{ {lo} }} else {{ {lo} + ({it}[{j}] - 1) as i64 }}"
                    ),
                    Some((lmin, hmax.max(lmin))),
                );
                let V::I(cur) = &x else { unreachable!() };
                let has = self.t(&mut b0, "bool", format!("{lo} <= {hi}"));
                let next = format!("if {cur} < {hi} {{ ({cur} - {lo} + 2) as u64 }} else {{ 0 }}");
                b0.family
                    .push(self.loop_level(site, cur.clone(), has, next));
                xs.push(x);
            }
            if xs.len() == 1 {
                xs.pop().unwrap()
            } else {
                V::Tup(xs)
            }
        } else {
            if br.family.len() >= FAMILY_LEVELS {
                return Ok(None);
            }
            let set = self.ev(&mut b0, env, &b.set)?;
            if let V::Set(u, ws) = &set {
                let Some((b1, x)) = self.member_level(br, b0, u, ws, it, site)? else {
                    return Ok(None);
                };
                return Ok(Some(self.family_branch(br, b1, env, name, x)));
            }
            // a set of interned values, or SUBSET of one, which the arena lists: the level
            // walks its members in TLC's order
            let listed = match &set {
                V::H(h) => Some(h.clone()),
                // a large constant domain in a model that has an arena: one slot walks the
                // seeded set instead of one slot per member
                V::C(c)
                    if self.interned() && c.elems().is_ok_and(|xs| xs.len() > FAMILY_CONST_MIN) =>
                {
                    Some(self.h_const(c)?)
                }
                V::X(sx) => match &**sx {
                    SetX::Subset(V::H(h)) => Some(self.h_call(&mut b0, "u32", "powerset", h)),
                    // a runtime set too wide for the bitset cursor below: the arena lists
                    // the subsets of the members it holds
                    SetX::Subset(inner) if self.interned() => {
                        match self.materialize(&mut b0, inner)? {
                            s @ V::Set(..) if matches!(&s, V::Set(u, _) if u.len() > 63) => {
                                let h = self.lift(&mut b0, &s)?;
                                Some(self.h_call(&mut b0, "u32", "powerset", &h))
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some(h) = listed {
                let (cur, level) = self.h_level(&mut b0, &h, site);
                b0.family.push(level);
                cur
            } else {
                let V::X(sx) = set else {
                    return Ok(None);
                };
                let SetX::Subset(inner) = *sx else {
                    return Ok(None);
                };
                let V::Set(u, ws) = self.materialize(&mut b0, &inner)? else {
                    return Ok(None);
                };
                // bit 63 of the cursor marks a walk in progress. The cursor steps through the
                // submasks in TLC's order (`subset_next`) of the members' bits permuted into
                // TLC's order, where the universe lists them otherwise; a witness search, or
                // one whose order is not known, unrolls the powerset instead
                if u.len() > 63 || ws.len() != 1 || ws[0].1.count_ones() <= FAMILY_MIN || br.witness
                {
                    return Ok(None);
                }
                let perm = if self.in_tlc_order(&u.list) {
                    None
                } else {
                    match self.order.members(&u.list.iter().collect::<Vec<_>>()) {
                        Some(p) => Some(p),
                        None => return Ok(None),
                    }
                };
                let j = b0.family.len();
                let (code, may) = ws[0].clone();
                let avail = self.t(&mut b0, "u64", code);
                // bit `from` of `x` moved to bit `to`, for each pair a member may take
                let moved = |x: &str, pairs: &mut dyn Iterator<Item = (usize, usize)>| {
                    let terms: Vec<String> = pairs
                        .map(|(from, to)| format!("((({x}) >> {from}) & 1) << {to}"))
                        .collect();
                    if terms.is_empty() {
                        "0u64".to_string()
                    } else {
                        terms.join(" | ")
                    }
                };
                let held = |i: usize| may >> i & 1 == 1;
                let walked = match &perm {
                    None => avail.clone(),
                    Some(perm) => {
                        let e = moved(
                            &avail,
                            &mut perm
                                .iter()
                                .enumerate()
                                .filter(|&(_, &i)| held(i))
                                .map(|(q, &i)| (i, q)),
                        );
                        self.t(&mut b0, "u64", e)
                    }
                };
                let sub = self.t(&mut b0, "u64", format!("{it}[{j}] & !(1u64 << 63)"));
                self.subset_walk.set(true);
                let next = format!(
                    "if {sub} == {walked} {{ 0 }} else {{ subset_next({sub}, {walked}) | (1u64 << 63) }}"
                );
                let value = match &perm {
                    None => sub.clone(),
                    Some(perm) => {
                        let e = moved(
                            &sub,
                            &mut perm
                                .iter()
                                .enumerate()
                                .filter(|&(_, &i)| held(i))
                                .map(|(q, &i)| (q, i)),
                        );
                        self.t(&mut b0, "u64", e)
                    }
                };
                b0.family
                    .push(self.loop_level(site, sub, "true".into(), next));
                V::Set(u, vec![(value, may)])
            }
        };
        Ok(Some(self.family_branch(br, b0, env, name, value)))
    }

    /// The branch `b0` of `\E name \in D` from `br`, with a new loop level, and its scope
    /// binding `name` to the level's `value`
    fn family_branch(
        &self,
        br: &Cx,
        mut b0: Cx,
        env: &Env<'a>,
        name: &str,
        value: V,
    ) -> (Cx, Env<'a>) {
        b0.used_prime = br.used_prime;
        b0.label.push(format!("{name}=*"));
        // TLC splits Next at an \E only over a constant domain
        b0.act.fixed = true;
        (b0, bind(env, name, Bind::Val(value)))
    }
    /// The branch `b0` of `\E x \in S` over the runtime bitset S (universe `u`, words `ws`) with
    /// a loop level walking S's members in universe order, and the member it is at, an index
    /// into `u`; None where S's universe has at most `Gen::action_unroll` candidates (in a
    /// search with its own cursor, `ENABLED` or a liveness atom, `WITNESS_ELEMS`), which unroll
    /// unless that copies over `FAMILY_COPY_BYTES` of the branch's code, or where a witness
    /// search would walk them in an order other than TLC's. The level's
    /// cursor is 0 before the first member, else one more than the member's index
    fn member_level(
        &self,
        br: &Cx,
        mut b0: Cx,
        u: &Rc<crate::cv::Univ>,
        ws: &[(String, u64)],
        it: &str,
        site: usize,
    ) -> R<Option<(Cx, V)>> {
        let may: u32 = ws.iter().map(|(_, m)| m.count_ones()).sum();
        let unroll = if br.cursor.is_some() {
            WITNESS_ELEMS
        } else {
            self.action_unroll
        };
        let copies = || {
            b0.stmts
                .iter()
                .map(crate::stage::Stmt::rendered_len)
                .sum::<usize>()
                * may as usize
        };
        if (may <= unroll && copies() <= FAMILY_COPY_BYTES) || br.family.len() >= FAMILY_LEVELS {
            if may > WITNESS_ELEMS && br.cursor.is_none() {
                self.unrolled_members.set(true);
            }
            return Ok(None);
        }
        // TLC enumerates a set in its own value order, which a universe need not list, as
        // it lists strings and field names by their text: the level then walks the members'
        // bits permuted into TLC's order, or unrolls where that order is not known
        let perm = if self.in_tlc_order(&u.list) {
            None
        } else {
            match self.order.members(&u.list.iter().collect::<Vec<_>>()) {
                Some(p) => Some(p),
                None => return Ok(None),
            }
        };
        let j = b0.family.len();
        let masked: Vec<(usize, String)> = ws
            .iter()
            .enumerate()
            .filter(|(_, (_, m))| *m != 0)
            .map(|(k, (c, m))| (k, self.t(&mut b0, "u64", format!("({c}) & {m}"))))
            .collect();
        // the words the level walks: the members' bits in universe order, or at TLC position
        // q the bit of member `perm[q]`
        let words: Vec<(usize, String)> = match &perm {
            None => masked,
            Some(perm) => {
                let mut out = Vec::new();
                for (pk, qs) in perm.chunks(64).enumerate() {
                    let terms: Vec<String> = qs
                        .iter()
                        .enumerate()
                        .filter_map(|(b, &i)| {
                            let (k, bit) = (i / 64, i % 64);
                            let (_, w) = masked.iter().find(|(mk, _)| *mk == k)?;
                            (ws[k].1 >> bit & 1 == 1)
                                .then(|| format!("((({w}) >> {bit}) & 1) << {b}"))
                        })
                        .collect();
                    if !terms.is_empty() {
                        out.push((pk, self.t(&mut b0, "u64", terms.join(" | "))));
                    }
                }
                out
            }
        };
        // the first member at or past word `from`'s bits `mask`, as its position plus one
        let first = |mask: &dyn Fn(usize) -> String| {
            let mut e = "0".to_string();
            for (k, w) in words.iter().rev() {
                let m = mask(*k);
                e = format!(
                    "if ({w} & {m}) != 0 {{ {} + ({w} & {m}).trailing_zeros() as u64 }} else {{ {e} }}",
                    k * 64 + 1
                );
            }
            e
        };
        let start = first(&|_| "u64::MAX".to_string());
        let cur = self.t(
            &mut b0,
            "u64",
            format!("(if {it}[{j}] == 0 {{ {start} }} else {{ {it}[{j}] }}).wrapping_sub(1)"),
        );
        let has = if words.is_empty() {
            "false".to_string()
        } else {
            words
                .iter()
                .map(|(_, w)| format!("{w} != 0"))
                .collect::<Vec<_>>()
                .join(" || ")
        };
        // the bits past `cur` in word k: none below its word, those above it in its word
        let next = first(&|k| {
            format!(
                "(if ({cur} >> 6) < {k} {{ u64::MAX }} else if ({cur} >> 6) == {k} {{ (u64::MAX << ({cur} & 63)) << 1 }} else {{ 0 }})"
            )
        });
        // the member at TLC position `cur`, as its index into the universe
        let member = match &perm {
            None => cur.clone(),
            Some(perm) => {
                fn pick(cur: &str, perm: &[usize], lo: usize) -> String {
                    if perm.len() == 1 {
                        return format!("{}u64", perm[0]);
                    }
                    let mid = perm.len() / 2;
                    format!(
                        "if {cur} < {} {{ {} }} else {{ {} }}",
                        lo + mid,
                        pick(cur, &perm[..mid], lo),
                        pick(cur, &perm[mid..], lo + mid)
                    )
                }
                self.t(&mut b0, "u64", pick(&cur, perm, 0))
            }
        };
        b0.family
            .push(self.loop_level(site, cur, format!("({has})"), next));
        Ok(Some((b0, V::E(u.clone(), member))))
    }

    /// `enumerate` for `e`, code a call or an argument enters, with the branch's fresh
    /// variables narrowed to those that still enclose it (`Gen::narrowed`)
    fn enumerate_in(&self, e: &'a Ast, env: &Env<'a>, mut br: Cx) -> R<Vec<Cx>> {
        if br.fresh.is_none() {
            return self.enumerate(e, env, br);
        }
        let was = br.fresh.clone();
        br.fresh = self.narrowed(&was, e);
        let mut out = self.enumerate(e, env, br)?;
        for b in &mut out {
            b.fresh = was.clone();
        }
        Ok(out)
    }

    /// `v' \in s` where `s` is a sparse set, whose members are known only at run time: one
    /// branch per slot, in TLC's value order, each taken where its slot holds a member; None
    /// for any other set. Kept out of `enumerate`, whose frame every nested call of an action
    /// stacks
    #[inline(never)]
    fn pick_sparse(
        &self,
        b0: &mut Cx,
        v: &str,
        env: &Env<'a>,
        rhs: &'a Ast,
        s: &V,
        s_orig: &OriginTree,
    ) -> R<Option<Vec<Cx>>> {
        let Some(members) = self.sparse_members(b0, s)? else {
            return Ok(None);
        };
        // which runtime member holds a cached function is not known
        let cond = s_orig.flatten_conditional();
        self.record_fn_norm(b0, &cond)?;
        self.record_stored(b0, v, &cond)?;
        b0.act.fixed = true;
        let mut out = Vec::new();
        for (i, (x, g)) in members.into_iter().enumerate() {
            let Some(mut b) = self.guard(b0.clone(), g)? else {
                continue;
            };
            b.label.push(format!("{v}'=<member {i}>"));
            let x = self.stored_member(v, env, rhs, x);
            b.assigns.insert(v.to_string(), x);
            out.push(b);
        }
        if out.is_empty() {
            out.extend(self.guard(b0.clone(), V::C(CV::Bool(false)))?);
        }
        Ok(Some(out))
    }

    pub fn enumerate(&self, e: &'a Ast, env: &Env<'a>, br: Cx) -> R<Vec<Cx>> {
        // every arm with locals of its own is a method, so a recursive action's frames stay
        // small even unoptimized, where each local keeps its own stack slot
        //
        // once every variable is assigned TLC evaluates the rest of Next as a Boolean, so a
        // fork there yields one successor and a disjunct after one that holds is never
        // evaluated; under -nowarning it keeps walking (Tool.java getNextStates0). Liveness
        // step atoms pre-assign every variable too, and stage their own witness loops in
        // `liveness.rs`
        if !br.init && !br.witness && !br.live && !self.walk_assigned && self.all_assigned(&br) {
            return self.guard_expr(br, env, e).map(|b| b.into_iter().collect());
        }
        if let Some(folded) = self.enumerate_folded(e, env, &br)? {
            return Ok(folded);
        }
        if matches!(e, Ast::Quant(..))
            && self.interned()
            && let Some(brs) = self.enumerate_h_quant(e, env, &br)?
        {
            return Ok(brs);
        }
        // once Init has assigned every state variable, TLC evaluates remaining disjuncts,
        // existentials, implications and IF/CASE as boolean predicates rather than forking
        // extra initial states
        if br.init
            && self.all_assigned(&br)
            && matches!(
                e,
                Ast::Or(_)
                    | Ast::Quant(false, ..)
                    | Ast::Bin("=>", ..)
                    | Ast::If(..)
                    | Ast::Case(..)
            )
        {
            return self.guard_expr(br, env, e).map(|b| b.into_iter().collect());
        }
        match e {
            Ast::And(xs) => self.enumerate_and(xs, env, br),
            Ast::Bin(op, a, b) if *op == CDOT && self.cdot => self.enumerate_cdot(a, b, env, br),
            Ast::Or(xs) => self.enumerate_or(xs, env, br),
            Ast::Quant(false, bounds, body) => self.enumerate_exists(e, bounds, body, env, br),
            Ast::Quant(true, bounds, body) => self.enumerate_every(bounds, body, env, br),
            Ast::If(c, a, b) => self.enumerate_if(br, env, c, a, Some(b)),
            // TLC walks Q as an action where P holds, so a fork in Q is searched with the
            // conjuncts after it (Tool.java getNextStates and enabled, OPCODE_implies)
            Ast::Bin("=>", p, q) => self.enumerate_if(br, env, p, q, None),
            Ast::Case(arms, other) => self.enumerate_case(arms, other, env, br),
            Ast::Let(defs, body) => {
                let env2 = self.bind_action_let(env, defs);
                self.enumerate(body, &env2, br)
            }
            Ast::Apply(n, args) => self.enumerate_call(e, n, args, env, br),
            Ast::Ident(n) => self.enumerate_ident(e, n, env, br),
            Ast::Bin("=", lhs, rhs) => self.enumerate_eq(e, lhs, rhs, env, br),
            Ast::Bin("\\in", lhs, rhs) => self.enumerate_member(e, lhs, rhs, env, br),
            Ast::Unchanged(x) => self.enumerate_unchanged(x, env, br),
            Ast::Bool(true) => Ok(vec![br]),
            Ast::Bool(false) => Ok(self.guard(br, V::C(CV::Bool(false)))?.into_iter().collect()),
            // ENABLED is a state predicate, so in an action it is a guard
            Ast::Temporal("ENABLED", _) => {
                self.guard_expr(br, env, e).map(|b| b.into_iter().collect())
            }
            // [A]_v in an action is A \/ UNCHANGED v: TLC walks A's successors, then the
            // one leaving v unchanged (Tool.java getNextStates, OPCODE_sa)
            Ast::BoxAction(a, v) => self.enumerate_box(a, v, env, br),
            // <<A>>_v walks A's successors, then keeps the ones that change v before the
            // conjuncts after it (Tool.java getNextStates and enabled, OPCODE_aa)
            Ast::Temporal("<<>>_", xs) if xs.len() == 2 => {
                self.enumerate_angle(&xs[0], &xs[1], env, br)
            }
            Ast::Temporal(..) => Err("temporal operator inside an action".into()),
            _ => self.guard_expr(br, env, e).map(|b| b.into_iter().collect()),
        }
    }

    /// `A1 \/ A2 \/ ...`: each disjunct's successors, in order
    fn enumerate_or(&self, xs: &'a [Ast], env: &Env<'a>, br: Cx) -> R<Vec<Cx>> {
        let mut out = Vec::new();
        for x in xs {
            out.extend(self.enumerate(x, env, br.clone())?);
        }
        Ok(out)
    }

    /// `lhs = rhs`: an assignment where `lhs` is a primed variable not yet assigned, else a
    /// guard
    fn enumerate_eq(
        &self,
        e: &'a Ast,
        lhs: &'a Ast,
        rhs: &'a Ast,
        env: &Env<'a>,
        br: Cx,
    ) -> R<Vec<Cx>> {
        if let Some(v) = self.target(&br, env, lhs)
            && !br.assigns.contains_key(&v)
        {
            let mut b = br;
            let ty = self.var_ty(&v);
            let staged = crate::stage::assigning(ty.as_ref(), || self.ev_branch(&mut b, env, rhs));
            let Some(val) = staged? else {
                return Ok(vec![b]);
            };
            if !b.init && b.read_of.as_deref() == Some(v.as_str()) {
                b.keeps.insert(v.clone());
            }
            let rhs_orig = std::mem::take(&mut b.fn_origins);
            self.record_stored(&mut b, &v, &rhs_orig.flatten())?;
            let val = self.stored_value(&v, env, rhs, val);
            b.assigns.insert(v, val);
            return Ok(vec![b]);
        }
        self.guard_expr(br, env, e).map(|b| b.into_iter().collect())
    }

    /// `[A]_v`
    fn enumerate_box(&self, a: &'a Ast, v: &'a Ast, env: &Env<'a>, br: Cx) -> R<Vec<Cx>> {
        // TLC's split into actions stops at [A]_v, so the action holding it names both, not
        // the operators A reaches
        let mut br = br;
        br.act.fixed = true;
        let mut out = self.enumerate(a, env, br.clone())?;
        let mut b = br;
        let mark = (b.checks.len(), b.err_at.len());
        match self.enumerate_unchanged(v, env, b.clone()) {
            Ok(bs) => out.extend(bs),
            // a search for a witness reaches UNCHANGED v only where A has none
            // (Tool.java enabled, OPCODE_sa), so a v it cannot read there is an
            // error of that state, which TLC never raises while A has a witness
            Err(m) if b.witness && m.ends_with("read before it is assigned") => {
                self.fail_branch(&mut b, mark, format!("{EVAL_ERROR}{m}"))?;
                out.push(b);
            }
            Err(m) => {
                self.fail_branch(&mut b, mark, m)?;
                out.push(b);
            }
        }
        Ok(out)
    }

    /// `<<A>>_v`
    fn enumerate_angle(&self, a: &'a Ast, v: &'a Ast, env: &Env<'a>, br: Cx) -> R<Vec<Cx>> {
        let mut out = Vec::new();
        for mut b in self.enumerate(a, env, br)? {
            if b.dead || b.failed.is_some() {
                out.push(b);
                continue;
            }
            let mark = (b.checks.len(), b.err_at.len());
            let moved = self
                .unchanged(&mut b, env, v)
                .and_then(|same| self.not(&mut b, same));
            match moved {
                Ok(moved) => {
                    b.used_prime = true;
                    out.extend(self.guard(b, moved)?);
                }
                Err(m) => {
                    self.fail_branch(&mut b, mark, m)?;
                    out.push(b);
                }
            }
        }
        Ok(out)
    }

    /// The branches folding the primeless fork `e` leaves, or None to enumerate it instead
    fn enumerate_folded(&self, e: &'a Ast, env: &Env<'a>, br: &Cx) -> R<Option<Vec<Cx>>> {
        let fork = matches!(e, Ast::Or(_) | Ast::Quant(..) | Ast::Bin("=>", ..))
            || self.is_let_fn_app(env, e);
        // once Init has assigned every variable TLC evaluates the rest as a Boolean rather
        // than walking its branches (Tool.java getInitStates, allAssigned), so a fork there
        // gives one state, and a disjunct after one that holds is never evaluated
        if fork && br.init && self.all_assigned(br) {
            return Ok(Some(
                self.guard_expr(br.clone(), env, e)?.into_iter().collect(),
            ));
        }
        // in Init an unprimed `x \in S` assigns, so only Next folds primeless forks; once
        // every variable is assigned a primed one is a value too, which an arena model folds
        // as well, as its runtime sets can be too wide to fork per member
        if fork
            && !br.init
            && (self.is_primeless(e, env) || (self.interned() && self.all_assigned(br)))
        {
            let rt_snap = self.rt.snap();
            let rt_uses = self.rt.uses();
            let folded = self.count_guard(br.clone(), env, e);
            let rt_changed = self.rt.uses() != rt_uses
                || matches!(&folded, Ok(Some(b)) if b.effects.run().len() != br.effects.run().len() || b.effects.start().len() != br.effects.start().len());
            // a search for a witness stops at the first disjunct or instance that holds, so
            // one that can fail is walked in order as a fork instead; before all variables
            // are assigned, TLC also walks an action's \A first-then-reverse, which changes
            // the order of runtime effects and errors
            let fails = match &folded {
                // an error can also merge into one raised before, changing its guard
                Ok(Some(b)) => b.failed.is_some() || b.dead || b.err_at != br.err_at,
                Ok(None) => false,
                Err(m) => m.starts_with(EVAL_ERROR),
            };
            if (br.witness && fails)
                || (!self.all_assigned(br)
                    && !self.folds_forall_walk(br, env, e)
                    && (rt_changed || (fails && matches!(e, Ast::Quant(true, ..)))))
            {
                self.rt.restore(&rt_snap);
                return Ok(None);
            }
            return Ok(Some(folded?.into_iter().collect()));
        }
        Ok(None)
    }

    /// Whether folding `e` walks it as TLC walks an action-level `\A` before every variable is
    /// assigned, first-then-reverse: an `\A` of one bound over a set of interned values, whose
    /// runtime loop takes that order (`stage::dynv::Walk`)
    fn folds_forall_walk(&self, br: &Cx, env: &Env<'a>, e: &'a Ast) -> bool {
        let Ast::Quant(true, bounds, _) = e else {
            return false;
        };
        matches!(bounds.as_slice(), [b] if b.tuple || b.names.len() == 1)
            && self.rt.probe(|| self.h_bounds(br, env, bounds)).0 == Ok(true)
    }

    /// Each conjunct of `xs` in turn on every branch the ones before it leave
    /// Fails, and sets `over_cap`, where a conjunction has forked into more branches than
    /// `branch_cap` allows
    fn within_cap(&self, brs: &[Cx]) -> R<()> {
        if brs.len() > self.branch_cap.get() {
            self.over_cap.set(true);
            return Err(format!(
                "a conjunction forks into over {} branches",
                self.branch_cap.get()
            ));
        }
        Ok(())
    }

    /// Whether enumerating `e` may introduce a family loop level on a branch
    fn may_introduce_family(&self, e: &Ast) -> bool {
        match e {
            Ast::Bool(_)
            | Ast::Unchanged(_)
            | Ast::Temporal("ENABLED", _)
            | Ast::Bin("=", _, _) => false,
            Ast::Bin("\\in", _, _) => self.interned(),
            _ => true,
        }
    }

    /// Runs `f` with `sites` added to `unroll_sites`, restoring the prior set on return
    fn with_unroll_sites<T>(&self, sites: &[usize], f: impl FnOnce() -> T) -> T {
        let mut added = Vec::new();
        {
            let mut set = self.unroll_sites.borrow_mut();
            for &s in sites {
                if set.insert(s) {
                    added.push(s);
                }
            }
        }
        let r = f();
        let mut set = self.unroll_sites.borrow_mut();
        for s in added {
            set.remove(&s);
        }
        r
    }

    /// Snapshot of action-enumeration side state, restored when a speculative family loop
    /// attempt is discarded in favor of unrolling
    fn snap_enum(
        &self,
    ) -> (
        Vec<String>,
        BTreeSet<String>,
        bool,
        bool,
        crate::rt::RuntimeSnap,
    ) {
        (
            self.actions.borrow().clone(),
            self.dead_actions.borrow().clone(),
            self.unrolled_members.get(),
            self.over_cap.get(),
            self.rt.snap(),
        )
    }

    fn restore_enum(
        &self,
        snap: &(
            Vec<String>,
            BTreeSet<String>,
            bool,
            bool,
            crate::rt::RuntimeSnap,
        ),
    ) {
        *self.actions.borrow_mut() = snap.0.clone();
        *self.dead_actions.borrow_mut() = snap.1.clone();
        self.unrolled_members.set(snap.2);
        self.over_cap.set(snap.3);
        self.rt.restore(&snap.4);
    }

    /// Finishes `rest` after a step that introduced new family levels past `outer_len`: if
    /// `rest` splits any new level across multiple branches, collapses or fails a branch holding
    /// one, or hits `branch_cap`, bans those levels' sites for `rerun_first` and retries so
    /// TLC's per-member order holds across the whole conjunction
    fn finish_family_conj(
        &self,
        saved: Cx,
        mut mid: Vec<Cx>,
        outer_len: usize,
        snap: (
            Vec<String>,
            BTreeSet<String>,
            bool,
            bool,
            crate::rt::RuntimeSnap,
        ),
        mut rerun_first: impl FnMut(Cx) -> R<Vec<Cx>>,
        mut run_rest: impl FnMut(Cx) -> R<Vec<Cx>>,
    ) -> R<Vec<Cx>> {
        let mut banned: Vec<usize> = Vec::new();
        loop {
            let mut new_bans: Vec<usize> = Vec::new();
            let mut out = Vec::new();
            let mut failed_err: Option<String> = None;
            for m in mid {
                let added: Vec<(usize, usize)> = m.family[outer_len..]
                    .iter()
                    .map(|l| (l.id, l.site))
                    .collect();
                let prev_cap = self.over_cap.get();
                match run_rest(m) {
                    Ok(ts) => {
                        if !added.is_empty() {
                            let bad_branch = ts.iter().any(|b| b.collapsed || b.failed.is_some());
                            for &(id, site) in &added {
                                let split = ts
                                    .iter()
                                    .filter(|b| b.family.iter().any(|l| l.id == id))
                                    .count()
                                    > 1;
                                if (split || bad_branch)
                                    && !banned.contains(&site)
                                    && !new_bans.contains(&site)
                                {
                                    new_bans.push(site);
                                }
                            }
                        }
                        if new_bans.is_empty() {
                            out.extend(ts);
                            if let Err(err) = self.within_cap(&out) {
                                failed_err = Some(err);
                                break;
                            }
                        }
                    }
                    Err(err) => {
                        if !added.is_empty() && self.over_cap.get() {
                            self.over_cap.set(prev_cap);
                            for &(_, site) in &added {
                                if !banned.contains(&site) && !new_bans.contains(&site) {
                                    new_bans.push(site);
                                }
                            }
                            if !new_bans.is_empty() {
                                break;
                            }
                        }
                        failed_err = Some(err);
                        break;
                    }
                }
            }
            if new_bans.is_empty() {
                return match failed_err {
                    Some(err) => Err(err),
                    None => Ok(out),
                };
            }
            self.restore_enum(&snap);
            banned.extend(new_bans);
            mid = self.with_unroll_sites(&banned, || rerun_first(saved.clone()))?;
        }
    }

    fn enumerate_and(&self, xs: &'a [Ast], env: &Env<'a>, mut br: Cx) -> R<Vec<Cx>> {
        br.act.fixed |= xs.len() > 1;
        self.enumerate_conj(xs, env, br)
    }

    fn enumerate_conj(&self, xs: &'a [Ast], env: &Env<'a>, br: Cx) -> R<Vec<Cx>> {
        let outer = self.cont.get();
        let mut brs = vec![br];
        for (i, x) in xs.iter().enumerate() {
            let rest = &xs[i + 1..];
            let has_rest = !rest.is_empty();
            let may_fam = has_rest && self.may_introduce_family(x);
            let mut next = Vec::new();
            let mut finished_rest = false;
            for b in brs {
                if b.failed.is_some() || b.dead {
                    next.push(b);
                    continue;
                }
                if !may_fam || b.witness || b.no_family {
                    self.cont.set(outer || has_rest);
                    let r = self.enumerate(x, env, b);
                    self.cont.set(outer);
                    let r = r?;
                    if finished_rest {
                        for m in r {
                            next.extend(self.enumerate_conj(rest, env, m)?);
                            self.within_cap(&next)?;
                        }
                    } else {
                        next.extend(r);
                    }
                    continue;
                }
                let outer_len = b.family.len();
                let saved = b.clone();
                let snap = self.snap_enum();
                self.cont.set(true);
                let r = self.enumerate(x, env, b);
                self.cont.set(outer);
                let mid = r?;
                if !mid.iter().any(|m| m.family.len() > outer_len) {
                    if finished_rest {
                        for m in mid {
                            next.extend(self.enumerate_conj(rest, env, m)?);
                            self.within_cap(&next)?;
                        }
                    } else {
                        next.extend(mid);
                    }
                    continue;
                }
                if !finished_rest {
                    let prev = std::mem::take(&mut next);
                    for p in prev {
                        next.extend(self.enumerate_conj(rest, env, p)?);
                        self.within_cap(&next)?;
                    }
                    finished_rest = true;
                }
                let tail = self.finish_family_conj(
                    saved,
                    mid,
                    outer_len,
                    snap,
                    |b0| {
                        self.cont.set(true);
                        let r = self.enumerate(x, env, b0);
                        self.cont.set(outer);
                        r
                    },
                    |m| self.enumerate_conj(rest, env, m),
                )?;
                next.extend(tail);
                self.within_cap(&next)?;
            }
            if finished_rest {
                return Ok(next);
            }
            brs = next;
            self.within_cap(&brs)?;
            if brs.is_empty() {
                break;
            }
        }
        Ok(brs)
    }

    // TLC (with tlc2.tool.impl.Tool.cdot) collects A's successors, counting each as
    // generated, then takes B from each as the current state, starting again from the
    // assignments made before the composition (Tool.java getNextStatesApplSwitch)
    fn enumerate_cdot(&self, a: &'a Ast, b: &'a Ast, env: &Env<'a>, br: Cx) -> R<Vec<Cx>> {
        // TLC walks the conjuncts after the composition once after A and again after
        // B, from the intermediate state
        if self.cont.get() {
            return Err("\\cdot followed by more conjuncts".into());
        }
        if br.cdot_second || br.init {
            return Err("\\cdot inside the second action of \\cdot, or in Init".into());
        }
        let mut br = br;
        br.no_family = true;
        br.act.fixed = true;
        let before = br.assigns.clone();
        let mut out = Vec::new();
        for ab in self.enumerate(a, env, br)? {
            // TLC's count for a composition inside A differs from one per branch
            if ab.ghost {
                return Err("\\cdot inside the first action of \\cdot".into());
            }
            if ab.failed.is_some() || ab.dead {
                out.push(ab);
                continue;
            }
            let mut ghost = ab.clone();
            ghost.ghost = true;
            ghost.label.push("(first of \\cdot)".into());
            out.push(ghost);
            let mut b0 = ab;
            let mid = std::mem::replace(&mut b0.assigns, before.clone());
            b0.over = Some(Rc::new(mid));
            b0.over_keeps = std::mem::take(&mut b0.keeps);
            b0.cdot_second = true;
            b0.src = None;
            b0.memo.clear();
            b0.used_prime = false;
            out.extend(self.enumerate(b, env, b0)?);
        }
        Ok(out)
    }

    /// An action-level \\E: one fork per binding, staged as a loop where it can be
    fn enumerate_exists(
        &self,
        e: &'a Ast,
        bounds: &'a [Bound],
        body: &'a Ast,
        env: &Env<'a>,
        br: Cx,
    ) -> R<Vec<Cx>> {
        let site = e as *const Ast as usize;
        // a body the loop cannot stage, or whose forks it would undercount, or that
        // hits a fatal evaluation error on one iteration, unrolls
        let fam = match self.family(&br, env, bounds, site) {
            // a domain TLC fails to evaluate fails the branch below
            Err(m) if m.starts_with(EVAL_ERROR) => None,
            r => r?,
        };
        let (outer, witness) = (br.family.len(), br.witness);
        if let Some((b, e2)) = fam {
            let snap = self.snap_enum();
            let new: Vec<usize> = b.family[outer..].iter().map(|l| l.id).collect();
            // each branch is a slot that walks the domain on its own, all its members before
            // the next branch's, where TLC tries every branch at a member before the next
            // member; a witness search's loop tries them as TLC does
            let one_slot = |out: &[Cx]| {
                witness
                    || new.iter().all(|&id| {
                        out.iter()
                            .filter(|b| b.family.iter().any(|l| l.id == id))
                            .count()
                            <= 1
                    })
            };
            if let Ok(out) = self.enumerate(body, &e2, b)
                && !out.iter().any(|b| b.collapsed || b.failed.is_some())
                && one_slot(&out)
            {
                return Ok(out);
            }
            self.restore_enum(&snap);
        }
        let mut b0 = br;
        let mark = (b0.checks.len(), b0.err_at.len());
        let combos = match self.search_bindings(&mut b0, env, bounds) {
            Ok(c) => c,
            Err(m) => {
                self.fail_branch(&mut b0, mark, m)?;
                return Ok(vec![b0]);
            }
        };
        // an empty domain makes the \E false, after any error computing it was raised
        if combos.is_empty() {
            return Ok(self.guard(b0, V::C(CV::Bool(false)))?.into_iter().collect());
        }
        let mut out = Vec::new();
        for (e2, g, lab) in combos {
            let constant = matches!(g, V::C(CV::Bool(true)));
            let Some(mut b) = self.guard(b0.clone(), g)? else {
                continue;
            };
            if b.dead {
                out.push(b);
                continue;
            }
            b.label.extend(lab);
            // a domain known only at run time ends TLC's split of Next
            b.act.fixed |= !constant;
            out.extend(self.enumerate(body, &e2, b)?);
        }
        Ok(out)
    }

    // TLC walks an action-level \A as the conjunction of its instances, each one
    // an action, so an \E inside forks once per witness per instance
    // (Tool.java getNextStates, case OPCODE_bf)
    fn enumerate_every(
        &self,
        bounds: &'a [Bound],
        body: &'a Ast,
        env: &Env<'a>,
        br: Cx,
    ) -> R<Vec<Cx>> {
        let mut b0 = br;
        b0.act.fixed = true;
        let mark = (b0.checks.len(), b0.err_at.len());
        let mut combos = match self.search_bindings(&mut b0, env, bounds) {
            Ok(c) => c,
            Err(m) => {
                self.fail_branch(&mut b0, mark, m)?;
                return Ok(vec![b0]);
            }
        };
        // an element never in the domain has no instance
        combos.retain(|(_, g, _)| !matches!(g, V::C(CV::Bool(false))));
        // the instances are conjoined, so each one may have others after it
        let outer = self.cont.replace(true);
        let r = self.enumerate_forall(env, body, combos, b0);
        self.cont.set(outer);
        r
    }

    /// A CASE as TLC takes it: the first arm whose guard holds
    fn enumerate_case(
        &self,
        arms: &'a [(Ast, Ast)],
        other: &'a Option<Box<Ast>>,
        env: &Env<'a>,
        br: Cx,
    ) -> R<Vec<Cx>> {
        // TLC takes the first arm whose guard holds
        let mut out = Vec::new();
        let mut br = br;
        br.act.fixed = true;
        let mut rest = Some(br);
        for (c, x) in arms {
            let Some(mut b0) = rest.take() else { break };
            b0.used_prime = false;
            let Some(cv) = self.ev_branch(&mut b0, env, c)? else {
                out.push(b0);
                return Ok(out);
            };
            let used = b0.used_prime;
            // a constant condition leaves one live side, which keeps the errors raised
            // so far, so the other side is dropped rather than kept as a dead branch
            if let Some(b) = self.guard(b0.clone(), cv.clone())?
                && !b.dead
            {
                out.extend(self.enumerate(x, env, b)?);
            }
            let ncv = self.not(&mut b0, cv)?;
            b0.used_prime = used;
            rest = self.guard(b0, ncv)?.filter(|b| !b.dead);
        }
        match (rest, other) {
            (Some(b), Some(o)) => out.extend(self.enumerate(o, env, b)?),
            // no arm holds and there is no OTHER: TLC's error, a slot that stops the
            // run once the conditions' negations hold
            (Some(mut b), None) => {
                self.check(&mut b, "false".into(), Kind::Error);
                out.push(b);
            }
            (None, _) => {}
        }
        Ok(out)
    }

    /// A call of `n` as an action, which TLC may split Next into
    fn enumerate_call(
        &self,
        e: &'a Ast,
        n: &'a str,
        args: &'a [Ast],
        env: &Env<'a>,
        br: Cx,
    ) -> R<Vec<Cx>> {
        match self.user_call(env, n, args)? {
            Some((body, e2)) => {
                let mut b = br;
                let mut argl = Vec::new();
                for a in args.iter() {
                    let mut probe = b.clone();
                    match self.ev(&mut probe, env, a) {
                        Ok(V::C(c)) => argl.push(c.to_string()),
                        _ => argl.push("_".into()),
                    }
                }
                // recursion on a runtime value never bottoms out as split actions, so a
                // recursive predicate stays one guard; only one with no `\/`, quantifier or
                // `=>`, whose successor walk is its Boolean evaluation, since `mult` takes a
                // recursive call on a runtime value as a Boolean and would skip the branches
                // TLC walks after one that holds, and their errors
                if argl.iter().any(|a| a == "_")
                    && self.is_recursive_name(env, n)
                    && self.is_primeless(e, env)
                    && self.is_forkless(e, env)
                {
                    return Ok(self.count_guard(b, env, e)?.into_iter().collect());
                }
                // TLC splits Next into a call only when its arguments are constants, and
                // the slot is named `Op(a,b)` with their values, which a trace prints as
                // the bare operator, as TLC 1.7 does, and reports as the step's call; a
                // call with any other argument is one action named for the operator
                if argl.iter().any(|a| a == "_") {
                    b.act.enter(n);
                    b.act.fixed = true;
                } else if argl.is_empty() {
                    b.act.enter(n);
                } else {
                    b.act.enter(&format!("{n}({})", argl.join(",")));
                }
                self.note_action(&b);
                b.label.push(format!("{n}({})", argl.join(", ")));
                // a recursive operator's actions unroll only as deep as staging would
                self.nested(n, || self.enumerate_in(body, &e2, b))
            }
            None => self.guard_expr(br, env, e).map(|b| b.into_iter().collect()),
        }
    }

    /// A name as an action: a LET or parameter's action, a definition's body, else a guard
    fn enumerate_ident(&self, e: &'a Ast, n: &'a str, env: &Env<'a>, br: Cx) -> R<Vec<Cx>> {
        if let Some(Bind::Lazy(a, e2, _)) = lookup(env, n) {
            let e2 = e2.clone();
            if !bound_before_enabled(env, n, &br) {
                return self.enumerate(a, &e2, br);
            }
            // TLC substitutes into a LET or argument written outside the ENABLED before the
            // ENABLED sees it, primes included, so `LET d == A IN ENABLED d` and `B(A)` with
            // `B(d) == ENABLED d` in an instance prime the substitutes, while `ENABLED A`
            // stated there, or a LET written inside it, primes the instance's own variables
            let mut br = br;
            let was = br.fresh.take();
            let mut out = self.enumerate(a, &e2, br)?;
            for b in &mut out {
                b.fresh = was.clone();
            }
            return Ok(out);
        }
        if lookup(env, n).is_none() && !self.is_var(n) && !self.consts.contains_key(n) {
            let n2 = self.subst.get(n).map(|s| s.as_str()).unwrap_or(n);
            if let Some(d) = self.defs.get(n2)
                && d.params.is_empty()
                && !self.startup.iter().any(|s| s == n2)
            {
                let mut b = br;
                b.label.push(n.to_string());
                b.act.enter(n);
                self.note_action(&b);
                return self.nested(n, || self.enumerate(&d.body, &None, b));
            }
        }
        self.guard_expr(br, env, e).map(|b| b.into_iter().collect())
    }

    /// Records that branch `b` stores a value holding the cached function bindings
    /// `origins` in state variable `v`, which TLC normalizes when it fingerprints the state,
    /// or under a VIEW only as far as the view fingerprints `v`
    fn record_stored(&self, b: &mut Cx, v: &str, origins: &[(CacheId, bool)]) -> R<()> {
        match self.view_norm(v) {
            ViewNorm::Never => Ok(()),
            ViewNorm::Maybe => {
                let maybe: Vec<(CacheId, bool)> =
                    origins.iter().map(|(id, _)| (id.clone(), true)).collect();
                self.record_store_norm(b, &maybe)
            }
            ViewNorm::Always => self.record_store_norm(b, origins),
        }
    }

    /// `lhs \\in rhs`: one fork per member when it assigns a primed variable, else a guard
    fn enumerate_member(
        &self,
        e: &'a Ast,
        lhs: &'a Ast,
        rhs: &'a Ast,
        env: &Env<'a>,
        br: Cx,
    ) -> R<Vec<Cx>> {
        if let Some(v) = self.target(&br, env, lhs)
            && !br.assigns.contains_key(&v)
        {
            let mut b0 = br;
            let Some(s) = self.ev_branch(&mut b0, env, rhs)? else {
                return Ok(vec![b0]);
            };
            let s_orig = std::mem::take(&mut b0.fn_origins);
            if let V::H(h) = &s {
                // which interned member holds a cached function is not known
                let cond = s_orig.flatten_conditional();
                self.record_fn_norm(&mut b0, &cond)?;
                self.record_stored(&mut b0, &v, &cond)?;
                return self.assign_h_member(e, b0, &v, h);
            }
            let mark = (b0.checks.len(), b0.err_at.len());
            if let Some(out) = self.pick_sparse(&mut b0, &v, env, rhs, &s, &s_orig)? {
                return Ok(out);
            }
            // TLC walks a lazy set an `x' \in` ranges over with no `ValueVec`, so one past
            // -maxSetSize is walked as it would be listed
            let unlisted = |v: &V| match v {
                V::C(CV::Sym(sym)) if let Sym::Unlisted(inner) = &**sym => Some(inner.clone()),
                _ => None,
            };
            let s = match s {
                ref v if let Some(inner) = unlisted(v) => V::C(inner),
                // a lazy filter walks the members it keeps, held past the bound unlisted
                V::X(ref sx)
                    if let SetX::Filter(_, kept) = &**sx
                        && let Some(inner) = unlisted(kept) =>
                {
                    V::C(inner)
                }
                s => s,
            };
            // a listed set's members are taken as they are, not copied, unless TLC lists them
            // in another order
            let s = match s {
                V::C(CV::Set(xs)) if b0.init && !self.cont.get() && xs.len() > 1 => {
                    let keys: Vec<&CV> = xs.iter().collect();
                    let xs = match self.tlc_listing(&b0, env, rhs, false, &keys)? {
                        None => xs,
                        Some(order) => order.into_iter().map(|i| xs[i].clone()).collect(),
                    };
                    self.record_members_stored(&mut b0, &v, env, rhs, &s_orig, &xs)?;
                    return Ok(vec![self.init_members(b0, v, env, rhs, xs)]);
                }
                s => s,
            };
            let mut dom = match self.domain_of(&mut b0, &s) {
                Ok(d) => d,
                Err(m) => {
                    self.fail_branch(&mut b0, mark, m)?;
                    return Ok(vec![b0]);
                }
            };
            // Init takes the set in TLC's order too, as the first initial state of each view
            // is the one a VIEW keeps and the first that fails an invariant is the one reported
            let keys: Vec<&CV> = dom.iter().map(|(x, _)| x).collect();
            if let Some(order) = self.tlc_listing(&b0, env, rhs, matches!(s, V::Set(..)), &keys)? {
                let mut slots: Vec<Option<(CV, V)>> = dom.into_iter().map(Some).collect();
                dom = order.into_iter().filter_map(|i| slots[i].take()).collect();
            }
            // as for an \E, an empty set keeps the errors raised computing it
            if dom.is_empty() {
                return Ok(self.guard(b0, V::C(CV::Bool(false)))?.into_iter().collect());
            }
            let empty = self.empty_member_repr(&s);
            // an empty function with a form of its own is assigned as that form, which a
            // listed member cannot carry
            if empty.is_none()
                && b0.init
                && !self.cont.get()
                && dom.len() > 1
                && dom.iter().all(|(_, g)| matches!(g, V::C(CV::Bool(true))))
            {
                let members: Vec<CV> = dom.into_iter().map(|(x, _)| x).collect();
                self.record_members_stored(&mut b0, &v, env, rhs, &s_orig, &members)?;
                return Ok(vec![self.init_members(b0, v, env, rhs, members)]);
            }
            let members: Vec<Option<CV>> = dom.iter().map(|(x, _)| Some(x.clone())).collect();
            let held = self.member_fn_origins(&b0, env, rhs, &s_orig, &members);
            // TLC sorts the set as it ranges over it, before any member's state exists
            self.record_fn_norm(&mut b0, &held.sorted)?;
            self.record_fn_norm(&mut b0, &held.maybe)?;
            let mut out = Vec::new();
            for ((x, g), origins) in dom.into_iter().zip(held.per) {
                let Some(mut b) = self.guard(b0.clone(), g)? else {
                    continue;
                };
                self.record_stored(&mut b, &v, &origins.flatten())?;
                b.label.push(format!("{v}'={x}"));
                let val = match &empty {
                    Some(r) if matches!(&x, CV::Tup(xs) if xs.is_empty()) => {
                        crate::stage::empty_fcn(r.clone())
                    }
                    _ => self.stored_member(&v, env, rhs, V::C(x)),
                };
                b.assigns.insert(v.clone(), val);
                out.push(b);
            }
            return Ok(out);
        }
        self.guard_expr(br, env, e).map(|b| b.into_iter().collect())
    }

    /// For the one branch `b0` standing for an initial state per member of `members`, the
    /// members of `rhs` that `v \\in rhs` stores: what TLC's sort of the set normalizes, then
    /// what every member's state stores, which only a binding each member holds is
    /// normalized by in every state, and any other only in some
    fn record_members_stored(
        &self,
        b0: &mut Cx,
        v: &str,
        env: &Env<'a>,
        rhs: &'a Ast,
        s_orig: &OriginTree,
        members: &[CV],
    ) -> R<()> {
        if s_orig.is_empty() {
            return Ok(());
        }
        let ms: Vec<Option<CV>> = members.iter().cloned().map(Some).collect();
        let held = self.member_fn_origins(b0, env, rhs, s_orig, &ms);
        self.record_fn_norm(b0, &held.sorted)?;
        self.record_fn_norm(b0, &held.maybe)?;
        let per_flat: Vec<Vec<(CacheId, bool)>> =
            held.per.iter().map(OriginTree::flatten).collect();
        let mut all: Vec<(CacheId, bool)> = Vec::new();
        for per in &per_flat {
            for (id, cond) in per {
                let everywhere = !cond
                    && per_flat
                        .iter()
                        .all(|p| p.iter().any(|(pid, pc)| pid == id && !pc));
                if !all.iter().any(|(a, _)| a == id) {
                    all.push((id.clone(), !everywhere));
                }
            }
        }
        self.record_stored(b0, v, &all)
    }

    /// The one branch Init's last conjunct `v \\in S` over a constant set S with `members`
    /// leaves: every member's branch would be `b0` with `v` assigned, so it stays one branch
    /// listing them rather than a copy per member, which millions of initial states could not
    /// hold (`Cx::init_states`). How TLC holds the sets among the members, which no member's
    /// value carries, is kept beside them for `Gen::branch_set_reps`
    fn init_members(
        &self,
        mut b0: Cx,
        v: String,
        env: &Env<'a>,
        rhs: &'a Ast,
        members: Vec<CV>,
    ) -> Cx {
        b0.label.push(format!("{v}'=<{} members>", members.len()));
        let rep = self.members_set_rep(&v, env, rhs, &members);
        let nested = self.members_nested_reps(&v, &members);
        b0.init_members = Some(crate::stage::InitMembers {
            var: v,
            members: Rc::new(members),
            rep,
            nested,
        });
        b0
    }

    /// UNCHANGED `x`: assigns each variable not yet assigned and guards the others
    fn enumerate_unchanged(&self, x: &'a Ast, env: &Env<'a>, br: Cx) -> R<Vec<Cx>> {
        let mut b = br;
        // TLC's Init has no next state, so it stops where it reaches the `UNCHANGED`
        if b.init {
            self.check(&mut b, "false".into(), Kind::Error);
        }
        let mut guards = Vec::new();
        let (mut vars, mut exprs) = (Vec::new(), Vec::new());
        self.unchanged_parts(env, x, &b.fresh, &mut vars, &mut exprs);
        for v in vars {
            let old = self.read_old(&mut b, &v)?;
            match b.assigns.get(&v).cloned() {
                None => {
                    if !b.init && (b.over.is_none() || b.over_keeps.contains(&v)) {
                        b.keeps.insert(v.clone());
                    }
                    b.assigns.insert(v, old);
                }
                Some(new) => guards.push(self.eq(&mut b, &new, &old)?),
            }
        }
        // a state function that is no variable is compared once the variables are set
        for (e2, env2) in exprs {
            guards.push(self.same_after(&mut b, &env2, e2)?);
        }
        let mut out = Some(b);
        for g in guards {
            let Some(mut b) = out.take() else { break };
            b.used_prime = true;
            out = self.guard(b, g)?;
        }
        Ok(out.into_iter().collect())
    }

    /// IF `c` THEN `a` ELSE `b` as an action, where a missing `b` holds without assigning
    fn enumerate_if(
        &self,
        br: Cx,
        env: &Env<'a>,
        c: &'a Ast,
        a: &'a Ast,
        b: Option<&'a Ast>,
    ) -> R<Vec<Cx>> {
        let mut b0 = br;
        b0.act.fixed = true;
        b0.used_prime = false;
        let (cv, seen) = self.ev_watching(&mut b0, env, c)?;
        let Some(cv) = cv else {
            return Ok(vec![b0]);
        };
        if let V::C(CV::Bool(_)) = cv {
            self.raise_folded_cuts(&mut b0, &seen);
        }
        let other = |b1: Cx| match b {
            Some(b) => self.enumerate(b, env, b1),
            None => Ok(vec![b1]),
        };
        match cv {
            V::C(CV::Bool(true)) => self.enumerate(a, env, b0),
            V::C(CV::Bool(false)) => other(b0),
            _ => {
                let mut out = Vec::new();
                if let Some(x) = self.guard(b0.clone(), cv.clone())? {
                    out.extend(self.enumerate(a, env, x)?);
                }
                let used = b0.used_prime;
                let mut b1 = b0;
                let ncv = self.not(&mut b1, cv)?;
                b1.used_prime = used;
                if let Some(y) = self.guard(b1, ncv)? {
                    out.extend(other(y)?);
                }
                Ok(out)
            }
        }
    }

    /// `v' \\in S` for an interned set `S`: a family level walks its members in TLC's
    /// order. Apart from `enumerate` so its frame stays small for deep recursion
    fn assign_h_member(&self, e: &'a Ast, mut b0: Cx, v: &str, h: &str) -> R<Vec<Cx>> {
        let site = e as *const Ast as usize;
        if b0.no_family || self.unroll_sites.borrow().contains(&site) {
            return Err(format!(
                "{v}' \\in S over a set of interned values cannot be kept as a loop here without reordering successors"
            ));
        }
        if b0.family.len() >= FAMILY_LEVELS {
            return Err(format!(
                "{v}' \\in S over a set of interned values needs a loop level, \
                 past the {FAMILY_LEVELS} levels of an action"
            ));
        }
        let (cur, level) = self.h_level(&mut b0, h, site);
        b0.family.push(level);
        b0.act.fixed = true;
        b0.label.push(format!("{v}'=*"));
        b0.assigns.insert(v.to_string(), cur);
        Ok(vec![b0])
    }

    /// `enumerate` for a quantifier over a set of interned values that becomes a guard: in a
    /// search for a witness, or once every variable is assigned (a liveness step atom). None
    /// when the quantifier is enumerated as usual. Apart from `enumerate` so the latter's
    /// frame stays small for deep recursion
    fn enumerate_h_quant(&self, e: &'a Ast, env: &Env<'a>, br: &Cx) -> R<Option<Vec<Cx>>> {
        let Ast::Quant(all, bounds, body) = e else {
            return Ok(None);
        };
        let assigned = self.all_assigned(br);
        if *all {
            // a primeless \A searched for a witness, or one whose successor is known, is a
            // guard the loop evaluates, as for \E below
            if !((br.witness && self.is_primeless(e, env)) || assigned)
                || !self.h_bounds(br, env, bounds)?
            {
                return Ok(None);
            }
            return Ok(Some(
                self.guard_expr(br.clone(), env, e)?.into_iter().collect(),
            ));
        }
        if !(br.witness || assigned) || !self.h_bounds(br, env, bounds)? {
            return Ok(None);
        }
        // a search for a witness over a set of interned values: a primeless body, or one
        // whose successor is already known (a liveness step atom), is a guard whose bound no
        // later conjunct sees, so the loop that evaluates it stops where TLC's walk of the
        // witnesses would; the last step of the action is searched member by member
        if self.is_primeless(e, env) || assigned {
            return Ok(Some(
                self.guard_expr(br.clone(), env, e)?.into_iter().collect(),
            ));
        }
        if self.cont.get() {
            return Err(
                "ENABLED of an action whose \\E over a set of interned values assigns before more conjuncts"
                    .into(),
            );
        }
        let Some((b, g)) = self.h_witness(br, env, bounds, body)? else {
            unreachable!("h_bounds found an interned set")
        };
        Ok(Some(self.guard(b, g)?.into_iter().collect()))
    }

    /// An action-level \\A over the instances `combos`. TLC walks the first instance, then
    /// pushes the rest onto its list of conjuncts to come, which takes them last first
    /// (Tool.java getInitStates, getNextStates and enabled, OPCODE_bf). That order decides
    /// which instance's error TLC reaches and, where instances fork, the order of the
    /// successors, so the state a VIEW keeps and the first trace TLC reports. Where the
    /// domain is known only at run time, so is its first member: the walk forks on it, or, in
    /// a search for a witness whose instances are plain tests, tests them in that order
    /// without forking. Value order is kept only where no instance raises an error and, for
    /// successors, at most one instance may fork, as a fork per first member multiplies the
    /// slots
    fn enumerate_forall(
        &self,
        env: &Env<'a>,
        body: &'a Ast,
        mut combos: Vec<(Env<'a>, V, Vec<String>)>,
        b0: Cx,
    ) -> R<Vec<Cx>> {
        let runtime = combos.iter().any(|(_, g, _)| !matches!(g, V::C(_)));
        if combos.len() < 2 {
            return self.enumerate_all(body, combos, b0);
        }
        if !runtime {
            combos[1..].reverse();
            return self.enumerate_all(body, combos, b0);
        }
        if b0.witness && self.is_primeless(body, env) && !self.action_forks(body, env) {
            return Ok(self.forall_tests(body, &combos, b0)?.into_iter().collect());
        }
        if !self.forall_order_matters(body, &combos, &b0) {
            return self.enumerate_all(body, combos, b0);
        }
        let mut out = Vec::new();
        let mut b0 = b0;
        let mut none_before = V::C(CV::Bool(true));
        for f in 0..combos.len() {
            let g = combos[f].1.clone();
            let first = self.and(&mut b0, none_before.clone(), g.clone())?;
            let ng = self.not(&mut b0, g)?;
            none_before = self.and(&mut b0, none_before, ng)?;
            let Some(b) = self.guard(b0.clone(), first)? else {
                continue;
            };
            if b.dead {
                out.push(b);
                continue;
            }
            let mut order = vec![(
                combos[f].0.clone(),
                V::C(CV::Bool(true)),
                combos[f].2.clone(),
            )];
            order.extend(combos[f + 1..].iter().rev().cloned());
            out.extend(self.enumerate_all(body, order, b)?);
            self.within_cap(&out)?;
        }
        // an empty domain makes the \\A true
        out.extend(self.guard(b0, none_before)?);
        Ok(out)
    }

    /// Whether the order TLC walks the instances `combos` of an \\A in can change what it
    /// finds, as far as each instance's own branches on `b0` tell: one raises an error, stages
    /// a runtime effect or register read, or, outside a search for a witness, two may each
    /// take more than one successor, so their nesting orders the successors. An instance that
    /// cannot be walked alone counts as order-sensitive
    fn forall_order_matters(
        &self,
        body: &'a Ast,
        combos: &[(Env<'a>, V, Vec<String>)],
        b0: &Cx,
    ) -> bool {
        // the probes only look at the branches, so whatever they note is dropped
        let snap = self.snap_enum();
        let (matters, used_rt) = self.rt.probe(|| {
            let mut forking = 0;
            for (e2, _, _) in combos {
                let Ok(brs) = self.enumerate(body, e2, b0.clone()) else {
                    return true;
                };
                if brs.iter().any(|b| {
                    b.failed.is_some()
                        || b.err_at != b0.err_at
                        || b.effects.run().len() != b0.effects.run().len()
                        || b.effects.start().len() != b0.effects.start().len()
                }) {
                    return true;
                }
                let live = brs.iter().filter(|b| !b.dead).count();
                let looped = brs.iter().any(|b| b.family.len() > b0.family.len());
                if !b0.witness && (live > 1 || looped) {
                    forking += 1;
                    if forking > 1 {
                        return true;
                    }
                }
            }
            false
        });
        self.restore_enum(&snap);
        matters || used_rt
    }

    /// A search's \\A over the instances `combos`, of a domain known only at run time, whose
    /// body neither primes nor forks: the instances are tests TLC evaluates in turn, the
    /// first member's, then the others last first, and each one's errors are raised where
    /// the instances before it held. Each instance is staged twice, as the first or not, so
    /// the size stays linear where a fork per member present or absent would double it
    fn forall_tests(
        &self,
        body: &'a Ast,
        combos: &[(Env<'a>, V, Vec<String>)],
        b0: Cx,
    ) -> R<Option<Cx>> {
        let mut b = b0;
        b.used_prime = false;
        let mark = (b.checks.len(), b.err_at.len());
        let tru = || V::C(CV::Bool(true));
        let mut none_before = tru();
        let mut firsts = Vec::new();
        let mut first_held = tru();
        let mut rest_held = tru();
        let r = (|| -> R<()> {
            for (e2, g, _) in combos {
                let first = self.and(&mut b, none_before.clone(), g.clone())?;
                let ng = self.not(&mut b, g.clone())?;
                none_before = self.and(&mut b, none_before.clone(), ng)?;
                firsts.push(first.clone());
                if matches!(first, V::C(CV::Bool(false))) {
                    continue;
                }
                // an instance whose error is raised has no value that matters
                if let Some(v) = self.member_ev(&mut b, e2, &first, body)? {
                    let nf = self.not(&mut b, first)?;
                    let ok = self.or(&mut b, nf, v)?;
                    first_held = self.and(&mut b, first_held.clone(), ok)?;
                }
            }
            for ((e2, g, _), first) in combos.iter().zip(&firsts).rev() {
                let nf = self.not(&mut b, first.clone())?;
                let rest = self.and(&mut b, g.clone(), nf)?;
                let held = self.and(&mut b, first_held.clone(), rest_held.clone())?;
                let reach = self.and(&mut b, rest.clone(), held)?;
                if matches!(reach, V::C(CV::Bool(false))) {
                    continue;
                }
                if let Some(v) = self.member_ev(&mut b, e2, &reach, body)? {
                    let nr = self.not(&mut b, rest)?;
                    let ok = self.or(&mut b, nr, v)?;
                    rest_held = self.and(&mut b, rest_held.clone(), ok)?;
                }
            }
            Ok(())
        })();
        if let Err(m) = r {
            self.fail_branch(&mut b, mark, m)?;
            return Ok(Some(b));
        }
        let all = self.and(&mut b, first_held, rest_held)?;
        self.guard(b, all)
    }

    /// Whether walking `e` as an action may fork, at a disjunction or a quantifier, so
    /// which part of it TLC reaches depends on what follows it
    fn action_forks(&self, e: &'a Ast, env: &Env<'a>) -> bool {
        fn walk<'a>(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>, seen: &mut Vec<usize>) -> bool {
            match a {
                Ast::Or(_) | Ast::Quant(..) => true,
                Ast::And(xs) => xs.iter().any(|x| walk(g, x, env, seen)),
                Ast::If(_, x, y) => walk(g, x, env, seen) || walk(g, y, env, seen),
                Ast::Case(arms, other) => {
                    arms.iter().any(|(_, x)| walk(g, x, env, seen))
                        || other.as_ref().is_some_and(|o| walk(g, o, env, seen))
                }
                Ast::Bin("=>", _, q) => walk(g, q, env, seen),
                Ast::Let(defs, body) => {
                    let env2 = g.bind_let(env, defs);
                    walk(g, body, &env2, seen)
                }
                Ast::Ident(n) | Ast::Apply(n, _) => {
                    // an argument may be walked as an action inside the operator
                    if let Ast::Apply(_, args) = a
                        && args.iter().any(|x| walk(g, x, env, seen))
                    {
                        return true;
                    }
                    let (body, e2): (&'a Ast, Env<'a>) = match lookup(env, n) {
                        Some(Bind::Lazy(b, e2, _)) | Some(Bind::Op(_, _, b, e2)) => {
                            (*b, e2.clone())
                        }
                        Some(Bind::Val(_) | Bind::AtBranches(_)) => return false,
                        None => {
                            let n2 = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
                            match g.defs.get(n2) {
                                Some(d) => (&d.body, None),
                                // a variable, a constant or a built-in operator
                                None => return false,
                            }
                        }
                    };
                    let k = body as *const Ast as usize;
                    if seen.contains(&k) {
                        return false;
                    }
                    seen.push(k);
                    walk(g, body, &e2, seen)
                }
                _ => false,
            }
        }
        walk(self, e, env, &mut Vec::new())
    }

    /// The order TLC enumerates the lazy union `s` in: its left operand's elements, then the
    /// right's not among them (SetCupValue's enumerator). Each operand is listed in value
    /// order unless it is itself a lazy union; none where `s` is no lazy union or an operand
    /// cannot be listed
    /// The order TLC enumerates the set `s` in, whose members are `keys`: a permutation of
    /// `keys`, or None where they are listed in it already. A lazy union lists its left
    /// operand first (`lazy_order`); every other set, built as a value (`runtime` for one
    /// staged at run time) or enumerated from its parts, as a set of functions, records,
    /// tuples or subsets is, comes in TLC's value order (`TlcOrder`), which orders strings
    /// and model values by when TLC interned each. Refused where that order is not known
    fn tlc_listing(
        &self,
        br: &Cx,
        env: &Env<'a>,
        s: &'a Ast,
        runtime: bool,
        keys: &[&CV],
    ) -> R<Option<Vec<usize>>> {
        if !runtime
            && !self.normalized_set(env, s)
            && let Some(order) = self.rt.probe(|| self.lazy_order(br, env, s)).0
        {
            let at: std::collections::HashMap<&CV, usize> = order
                .iter()
                .enumerate()
                .map(|(i, x)| (x, i))
                .rev()
                .collect();
            let mut ix: Vec<usize> = (0..keys.len()).collect();
            ix.sort_by_key(|&i| at.get(keys[i]).copied().unwrap_or(usize::MAX));
            return Ok(Some(ix));
        }
        if self.in_tlc_order(keys.iter().copied()) {
            return Ok(None);
        }
        self.order.members(keys).map(Some).ok_or_else(|| {
            "ranging over a set holding strings or model values in an order that depends on when TLC interned them, which is not known".to_string()
        })
    }

    fn lazy_order(&self, br: &Cx, env: &Env<'a>, s: &'a Ast) -> Option<Vec<CV>> {
        match s {
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(a, e2, _)) => self.lazy_order(br, &e2.clone(), a),
                Some(_) => None,
                None => self
                    .spec_def(n)
                    .and_then(|d| self.lazy_order(br, &None, &d.body)),
            },
            Ast::Bin("\\cup", a, b) if !self.normalized_set(env, s) => {
                let mut xs = self.listed(br, env, a)?;
                for x in self.listed(br, env, b)? {
                    if !xs.contains(&x) {
                        xs.push(x);
                    }
                }
                Some(xs)
            }
            _ => None,
        }
    }

    /// The elements of the set `s` in the order TLC enumerates it, as `lazy_order` lists an
    /// operand; staged on a copy of `br`, as the whole set already raised their checks
    fn listed(&self, br: &Cx, env: &Env<'a>, s: &'a Ast) -> Option<Vec<CV>> {
        if let Some(xs) = self.lazy_order(br, env, s) {
            return Some(xs);
        }
        let mut probe = br.clone();
        let v = self.ev(&mut probe, env, s).ok()?;
        let dom = self.domain_of(&mut probe, &v).ok()?;
        // a set that is no lazy union lists in TLC's value order (see `tlc_listing`)
        let dom = self.tlc_sorted(dom).ok()?;
        Some(dom.into_iter().map(|(x, _)| x).collect())
    }

    /// Whether TLC enumerates the set `s` in sorted order, as it does a set it builds as a
    /// value: one written out or mapped, a range, and their union, intersection or
    /// difference (Tool.java eval, OPCODE_cup, OPCODE_cap and OPCODE_setdiff, which reduce
    /// a SetEnumValue or IntervalValue; SetEnumValue's enumerator normalizes it)
    fn normalized_set(&self, env: &Env<'a>, s: &'a Ast) -> bool {
        match s {
            Ast::SetEnum(_) | Ast::SetMap(..) | Ast::Bin("..", ..) => true,
            Ast::Bin("\\cup", a, b) => self.normalized_set(env, a) && self.normalized_set(env, b),
            Ast::Bin("\\cap", a, b) => self.normalized_set(env, a) || self.normalized_set(env, b),
            Ast::Bin("\\", a, _) => self.normalized_set(env, a),
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(a, e2, _)) => self.normalized_set(&e2.clone(), a),
                Some(_) => false,
                None => self
                    .spec_def(n)
                    .is_some_and(|d| self.normalized_set(&None, &d.body)),
            },
            _ => false,
        }
    }

    /// The instances of an action-level \\A, conjoined
    fn enumerate_all(
        &self,
        body: &'a Ast,
        combos: Vec<(Env<'a>, V, Vec<String>)>,
        b0: Cx,
    ) -> R<Vec<Cx>> {
        self.enumerate_all_slice(body, &combos, b0)
    }

    fn enumerate_all_one(&self, body: &'a Ast, e2: &Env<'a>, g: &V, b: Cx) -> R<Vec<Cx>> {
        let mut out = Vec::new();
        match g {
            V::C(CV::Bool(true)) => out.extend(self.enumerate(body, e2, b)?),
            V::C(CV::Bool(false)) => out.push(b),
            _ => {
                // an element outside a runtime domain has no instance
                if let Some(x) = self.guard(b.clone(), g.clone())? {
                    out.extend(self.enumerate(body, e2, x)?);
                }
                let mut b1 = b;
                let used = b1.used_prime;
                let ng = self.not(&mut b1, g.clone())?;
                b1.used_prime = used;
                out.extend(self.guard(b1, ng)?);
            }
        }
        Ok(out)
    }

    fn enumerate_all_slice(
        &self,
        body: &'a Ast,
        combos: &[(Env<'a>, V, Vec<String>)],
        b0: Cx,
    ) -> R<Vec<Cx>> {
        let mut brs = vec![b0];
        let may_fam = self.may_introduce_family(body);
        for (i, (e2, g, _)) in combos.iter().enumerate() {
            let rest = &combos[i + 1..];
            let has_rest = !rest.is_empty();
            let mut next = Vec::new();
            let mut finished_rest = false;
            for b in brs {
                if b.failed.is_some() || b.dead {
                    next.push(b);
                    continue;
                }
                if !has_rest || !may_fam || b.witness || b.no_family {
                    let r = self.enumerate_all_one(body, e2, g, b)?;
                    if finished_rest {
                        for m in r {
                            next.extend(self.enumerate_all_slice(body, rest, m)?);
                            self.within_cap(&next)?;
                        }
                    } else {
                        next.extend(r);
                    }
                    continue;
                }
                let outer_len = b.family.len();
                let saved = b.clone();
                let snap = self.snap_enum();
                let mid = self.enumerate_all_one(body, e2, g, b)?;
                if !mid.iter().any(|m| m.family.len() > outer_len) {
                    if finished_rest {
                        for m in mid {
                            next.extend(self.enumerate_all_slice(body, rest, m)?);
                            self.within_cap(&next)?;
                        }
                    } else {
                        next.extend(mid);
                    }
                    continue;
                }
                if !finished_rest {
                    let prev = std::mem::take(&mut next);
                    for p in prev {
                        next.extend(self.enumerate_all_slice(body, rest, p)?);
                        self.within_cap(&next)?;
                    }
                    finished_rest = true;
                }
                let tail = self.finish_family_conj(
                    saved,
                    mid,
                    outer_len,
                    snap,
                    |b0| self.enumerate_all_one(body, e2, g, b0),
                    |m| self.enumerate_all_slice(body, rest, m),
                )?;
                next.extend(tail);
                self.within_cap(&next)?;
            }
            if finished_rest {
                return Ok(next);
            }
            brs = next;
            self.within_cap(&brs)?;
            if brs.is_empty() {
                break;
            }
        }
        Ok(brs)
    }

    /// The definition without parameters a name in SPECIFICATION means, after the cfg's
    /// `x <- y` substitutions, as TLC reads it; none for a cfg constant
    fn spec_def(&self, n: &str) -> Option<&'a Def> {
        if self.consts.contains_key(n) {
            return None;
        }
        let n = self.subst.get(n).map_or(n, String::as_str);
        self.defs.get(n).copied().filter(|d| d.params.is_empty())
    }

    /// What TLC's top-level `defns` table holds for a name in the cfg file: a standard Java
    /// method (even when the cfg gives it an expression-level value, or via `x <- StdOp`), a
    /// spec/substituted definition, a skipped non-Java module definition, or nothing
    pub fn cfg_binding<'s>(&'s self, n: &str) -> CfgBinding<'s, 'a> {
        // another module's LOCAL definition is no definition the cfg sees
        if self.cfg_hidden.contains(n) {
            return CfgBinding::Undefined;
        }
        if let Some(op) = self.java_methods.get(n) {
            return CfgBinding::JavaMethod(op.as_str());
        }
        if let Some(r) = self.subst.get(n) {
            if let Some(d) = self.defs.get(r.as_str()).copied() {
                return CfgBinding::Def(d);
            }
            if let Some(m) = self.skipped_defs.get(r.as_str()) {
                return CfgBinding::Skipped(m.as_str());
            }
        }
        if let Some(d) = self.defs.get(n).copied() {
            return CfgBinding::Def(d);
        }
        if let Some(m) = self.skipped_defs.get(n) {
            return CfgBinding::Skipped(m.as_str());
        }
        CfgBinding::Undefined
    }

    /// The definition an INVARIANT, PROPERTY or constraint of the cfg names: the one a `<-`
    /// puts in place of that name, constant or definition, which TLC checks under the name,
    /// else the definition of that name; none for a standard Java method or skipped module def
    pub fn cfg_def(&self, n: &str) -> Option<&'a Def> {
        match self.cfg_binding(n) {
            CfgBinding::Def(d) => Some(d),
            CfgBinding::JavaMethod(_) | CfgBinding::Skipped(_) | CfgBinding::Undefined => None,
        }
    }

    /// The cfg's SPECIFICATION `Init /\ [][Next]_v /\ ...` split as TLC splits it
    /// (`SpecProcessor.processConfigSpec`): its state predicates conjoined into one Init, its
    /// `[][Next]_v`, and its temporal conjuncts in order. Fails only where TLC fails while it
    /// splits the formula; a part TLC leaves for later, a missing Init or Next or a temporal
    /// conjunct the generator cannot check, is left for the caller to refuse in TLC's order
    pub fn spec_parts(&self, spec: &str) -> R<SpecParts<'a>> {
        let d = self
            .cfg_def(spec)
            .filter(|d| !self.consts.contains_key(spec) && d.params.is_empty())
            .ok_or_else(|| format!("no definition {spec} without parameters"))?;
        let mut parts = SpecParts::default();
        let mut inits = Vec::new();
        // how many definitions deep the walks follow names: TLC overflows its stack on a
        // recursive definition here
        const DEPTH: u32 = 64;
        // fairness matters only for liveness, which liveness.rs lowers when a property needs it
        fn fairness<'b>(g: &Gen<'b>, a: &'b Ast, depth: u32) -> bool {
            if depth > DEPTH {
                return false;
            }
            match a {
                Ast::Temporal("WF" | "SF", _) => true,
                // <>[][A]_v constrains only infinite behaviors' suffixes, as fairness does
                Ast::Temporal("<>", xs) => matches!(
                    xs.as_slice(),
                    [Ast::Temporal("[]", ys)] if matches!(ys.as_slice(), [Ast::BoxAction(..)])
                ),
                Ast::And(xs) => xs.iter().all(|x| fairness(g, x, depth + 1)),
                Ast::Quant(_, _, body) => fairness(g, body, depth + 1),
                // `c => WF_v(A)`, fairness under a condition on the quantifier's bound names
                Ast::Bin("=>", _, q) => fairness(g, q, depth + 1),
                Ast::Ident(n) => g
                    .spec_def(n)
                    .is_some_and(|d| fairness(g, &d.body, depth + 1)),
                _ => false,
            }
        }
        fn walk<'b>(
            g: &Gen<'b>,
            a: &'b Ast,
            inits: &mut Vec<&'b Ast>,
            parts: &mut SpecParts<'b>,
            depth: u32,
        ) -> R<()> {
            if depth > DEPTH {
                return Err(format!(
                    "a SPECIFICATION whose definitions name each other more than {DEPTH} deep"
                ));
            }
            if fairness(g, a, 0) {
                parts.temporal.push(SpecTemporal::Fair(a));
                return Ok(());
            }
            match a {
                Ast::And(xs) => xs
                    .iter()
                    .try_for_each(|x| walk(g, x, inits, parts, depth + 1)),
                Ast::Temporal("[]", xs) => match &xs[0] {
                    Ast::BoxAction(n, _) => {
                        if parts.next.is_some() {
                            return Err("SPECIFICATION has two [][Next]_vars parts".into());
                        }
                        parts.next = Some(&**n);
                        Ok(())
                    }
                    // TLC takes `[]F` for a temporal F as a temporal conjunct and refuses one
                    // over a state predicate as it splits the formula
                    x if has_temporal(g, x, 0) => {
                        parts.temporal.push(SpecTemporal::Unsupported(
                            a,
                            "a [] of a temporal formula in SPECIFICATION".into(),
                        ));
                        Ok(())
                    }
                    _ => Err("[] of something other than [Next]_vars".into()),
                },
                Ast::Temporal(op, _) => {
                    parts.temporal.push(SpecTemporal::Unsupported(
                        a,
                        format!("unsupported temporal operator {op} in SPECIFICATION"),
                    ));
                    Ok(())
                }
                // a named conjunction of Init, [][Next]_v and fairness, such as Spec == Init /\\ Live
                Ast::Ident(n) if g.spec_def(n).is_some_and(|d| has_temporal(g, &d.body, 0)) => {
                    walk(g, &g.spec_def(n).unwrap().body, inits, parts, depth + 1)
                }
                // anything else is a state predicate, which TLC conjoins into Init
                _ => {
                    inits.push(a);
                    Ok(())
                }
            }
        }
        // through names, so `LiveSpec == Spec /\ Liveness` with `Spec == Init /\ [][Next]_v`
        // is a conjunction of temporal parts too
        fn has_temporal(g: &Gen, a: &Ast, depth: u32) -> bool {
            if depth > DEPTH {
                return false;
            }
            match a {
                Ast::Temporal(..) => true,
                Ast::And(xs) => xs.iter().any(|x| has_temporal(g, x, depth + 1)),
                Ast::Ident(n) => g
                    .spec_def(n)
                    .is_some_and(|d| has_temporal(g, &d.body, depth + 1)),
                _ => false,
            }
        }
        walk(self, &d.body, &mut inits, &mut parts, 0)?;
        parts.inits = inits.clone();
        parts.init = match inits.len() {
            0 => None,
            1 => Some(inits[0]),
            // the generator runs once per model, so leaking the joined Init is free
            _ => Some(Box::leak(Box::new(Ast::And(
                inits.into_iter().cloned().collect(),
            )))),
        };
        Ok(parts)
    }

    /// Whether every argument evaluates to a constant outside any state
    fn const_args(&self, env: &Env<'a>, args: &'a [Ast]) -> bool {
        args.iter()
            .all(|a| matches!(self.ev(&mut Cx::default(), env, a), Ok(V::C(_))))
    }

    /// Flattens a predicate into conjuncts, unrolling `\A` over constant domains and
    /// expanding operators; each conjunct comes with the scope it evaluates in
    pub fn conjuncts(&self, e: &'a Ast, env: &Env<'a>, out: &mut Vec<(&'a Ast, Env<'a>)>) -> R<()> {
        match e {
            Ast::And(xs) => xs.iter().try_for_each(|x| self.conjuncts(x, env, out)),
            Ast::Quant(true, bounds, body) => {
                let mut cx = Cx::default();
                match self.bindings(&mut cx, env, bounds) {
                    Ok(combos)
                        if combos
                            .iter()
                            .all(|(_, g, _)| matches!(g, V::C(CV::Bool(true)))) =>
                    {
                        for (e2, _, _) in combos {
                            self.conjuncts(body, &e2, out)?;
                        }
                        Ok(())
                    }
                    _ => {
                        out.push((e, env.clone()));
                        Ok(())
                    }
                }
            }
            Ast::Ident(n)
                if lookup(env, n).is_none() && !self.is_var(n) && !self.consts.contains_key(n) =>
            {
                match self.defs.get(n.as_str()) {
                    Some(d) if d.params.is_empty() && !self.startup.contains(n) => {
                        self.nested(n, || self.conjuncts(&d.body, &None, out))
                    }
                    _ => {
                        out.push((e, env.clone()));
                        Ok(())
                    }
                }
            }
            // a recursive call on a runtime value stages as one conjunct, since its own
            // conjuncts would unroll without end
            Ast::Apply(n, args)
                if self.is_recursive_name(env, n) && !self.const_args(env, args) =>
            {
                out.push((e, env.clone()));
                Ok(())
            }
            Ast::Apply(n, args) => match self.user_call(env, n, args)? {
                // a recursive operator's conjuncts unroll only as deep as staging would
                Some((body, e2)) => self.nested(n, || self.conjuncts(body, &e2, out)),
                None => {
                    out.push((e, env.clone()));
                    Ok(())
                }
            },
            Ast::Let(defs, body) => {
                let env2 = self.bind_action_let(env, defs);
                self.conjuncts(body, &env2, out)
            }
            _ => {
                out.push((e, env.clone()));
                Ok(())
            }
        }
    }
}

/// A SPECIFICATION as TLC splits it (`Gen::spec_parts`)
#[derive(Default)]
pub struct SpecParts<'a> {
    /// Its state predicates in the order written, which TLC reads one by one: a constant
    /// among them by its value, the rest as its initial predicate
    pub inits: Vec<&'a Ast>,
    /// Its state predicates, conjoined; none when it has none
    pub init: Option<&'a Ast>,
    /// The action of its `[][Next]_v`; none when it has none
    pub next: Option<&'a Ast>,
    /// Its temporal conjuncts, in the order TLC builds its tableau from them
    pub temporal: Vec<SpecTemporal<'a>>,
}

/// A temporal conjunct of the SPECIFICATION
pub enum SpecTemporal<'a> {
    /// Fairness, which liveness.rs lowers
    Fair(&'a Ast),
    /// A conjunct TLC takes as a liveness assumption and the generator cannot check, with
    /// why; refused once TLC would have stopped on an earlier error
    Unsupported(&'a Ast, String),
}

impl SpecTemporal<'_> {
    /// The conjunct
    pub fn ast(&self) -> &Ast {
        match self {
            Self::Fair(a) | Self::Unsupported(a, _) => a,
        }
    }
}
