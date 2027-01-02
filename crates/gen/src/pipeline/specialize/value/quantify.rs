//! Quantifiers, CHOOSE and set filters as values: unrolled over a few known members, or a loop

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind};
use warpspec_value::canon::{CanonValue, Node};

use super::super::env::Env;
use super::super::sets::{RowBody, Rows, TupleWidth};
use super::super::{MAX_UNROLL, R, Spec, St, members, sorts, static_bool, unsupported};
use super::build::{all_static, static_domain, static_domains};
use crate::pipeline::core_ir::{
    ArenaOp, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Domain, FoldSource, Sort, Stmt,
};

/// Most members a set of functions, records or tuples may list
pub(in crate::pipeline::specialize) const LISTED: usize = 1 << 20;

pub(super) const CHOOSE_NONE: &str = "Attempted to compute the value of an expression of form CHOOSE x \\in S: P, \
                           but no element of S satisfied P";

impl<'a> Spec<'a> {
    // binders

    pub(super) fn quant(
        &mut self,
        forall: bool,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let domains = self.bind_domains(binds, env, st, id)?;
        let statics = self.unrolled(&domains);
        let known = domains.iter().filter_map(static_domain);
        // every domain is evaluated by now, and an empty one leaves no member to test, whatever
        // the others hold
        if known
            .into_iter()
            .any(|s| matches!(s.node(), Node::Set(xs) if xs.is_empty()))
        {
            return Ok(self.bool(forall));
        }
        let Some(statics) = statics else {
            if let ([bind], [Domain::Set(base)]) = (binds, domains.as_slice())
                && let Some(v) = self.static_quantifier(forall, (base, bind, body), env, st, id)?
            {
                return Ok(v);
            }
            return self.quant_loop(forall, (binds, domains), body, env, st, id);
        };
        let mut acc = self.bool(forall);
        for ctx in self.contexts(&statics)? {
            // a tuple bound is taken apart only when its context is reached
            acc = self.short(forall, acc, |s| {
                let benv = s.bind_context(binds, &ctx, env, id)?;
                s.truth(body, &benv, st, "a quantifier's body")
            })?;
            if static_bool(&acc) == Some(!forall) {
                break;
            }
        }
        Ok(acc)
    }

    /// The sets of `domains` where the members of every one are known at compile time and the
    /// quantifier over them is unrolled rather than a loop
    pub(in crate::pipeline::specialize) fn unrolled(
        &mut self,
        domains: &[Domain],
    ) -> Option<Vec<CanonValue>> {
        let sets = static_domains(domains)?;
        let contexts = (sets.iter())
            .map(|s| {
                if let Node::Set(xs) = s.node() {
                    xs.len()
                } else {
                    0
                }
            })
            .fold(1, usize::saturating_mul);
        // a loop holds each member in one form
        let varied = |s: &CanonValue| {
            matches!(
                sorts::elem(&sorts::of_value(s)),
                Sort::Bottom | Sort::Dynamic
            )
        };
        if contexts > self.unroll && !sets.iter().any(varied) {
            return None;
        }
        self.unrolled = self.unrolled.max(contexts);
        Some(sets)
    }

    /// A quantifier over sets known only at run time: a [`Stmt::Fold`] whose body runs per
    /// context until one decides it
    fn quant_loop(
        &mut self,
        forall: bool,
        (binds, domains): (&'a [Bind], Vec<Domain>),
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let (plan, members) = self.plan(domains);
        let acc = self.b.fresh_temp(Sort::Bool);
        let body = self.looped(|s| {
            s.block(|s| {
                let benv = s.bind_members(binds, members, env, id)?;
                s.truth(body, &benv, st, "a quantifier's body")
            })
        })?;
        self.b.push(Stmt::quantifier(acc, forall, plan, body));
        Ok(CoreVal::Dynamic(acc, Sort::Bool))
    }

    /// `CHOOSE x \in S : P`: the first member in TLC's order whose predicate holds, each
    /// predicate evaluated only while none before it held
    pub(super) fn choose(
        &mut self,
        b: &'a Bind,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let binds = std::slice::from_ref(b);
        if let Some(chosen) = self.uniform_choice(b, body, env, st)? {
            return Ok(CoreVal::Static(chosen));
        }
        // CHOOSE requests normalized enumeration. Unlike direct assignment it
        // forces a lazy product (or its filtered output) before the first test.
        let domain = if let ExprKind::SetFilter(bind, pred) = &b.set.kind
            && !self.facts.effects.at(b.set.id()).any()
            && let Some(rows) = self.product_filter(bind, pred, env, st)?
        {
            self.check_listed(rows.len() as u64, id)?;
            CoreVal::Static(self.op(self.tree.set(rows), id)?)
        } else if let ExprKind::FuncSet(d, r) = &b.set.kind {
            self.func_set(d, r, Some(b.set.id()), env, st, true)?
        } else {
            self.value(&b.set, env, st)?
        };
        let sets = [self.enumerable(domain, id)?];
        let Some(statics) = all_static(&sets) else {
            let [domain] = sets;
            let chosen = if crate::pipeline::analysis::first_member(b, body) {
                domain
            } else {
                // TLC tests the members only up to the first that holds, so a test of the
                // others must do nothing it could show
                self.order_free(false, id, |s| {
                    let filter = (Collect::Filter, TupleWidth::Exact);
                    s.collect_set(filter, (binds, vec![domain]), body, env, st, id)
                })?
            };
            if let CoreVal::Static(c) = &chosen {
                return match members(c).and_then(|xs| xs.into_iter().next()) {
                    Some(x) => Ok(CoreVal::Static(x)),
                    None => self.fail(FaultCause::EvalError, CHOOSE_NONE.into(), id),
                };
            }
            let elem = sorts::elem(&sorts::of(&chosen));
            if elem == Sort::Dynamic {
                let site = self.site(ArenaOp::First.fault_cause(), CHOOSE_NONE.into(), id);
                let first = CoreExpr::Arena {
                    op: ArenaOp::First,
                    args: vec![chosen],
                    site,
                };
                return Ok(self.bind(first, elem));
            }
            let card = self.bind(CoreExpr::Unary(CoreUnOp::Card, chosen.clone()), Sort::Int);
            let zero = CoreVal::Static(self.tree.int(0));
            let found = self.bind(CoreExpr::Binary(CoreBinOp::Gt, card, zero), Sort::Bool);
            self.check(found, FaultCause::EvalError, CHOOSE_NONE.into(), id)?;
            return Ok(self.bind(CoreExpr::First(chosen), elem));
        };
        if let [set] = statics.as_slice()
            && self.set_members(set, id)?.len() > MAX_UNROLL
        {
            return self.choose_row(binds, body, set, env, st, id);
        }
        let mut found = self.bool(false);
        let mut res: Option<CoreVal> = None;
        for ctx in self.contexts(&statics)? {
            let x = CoreVal::Static(ctx[0].clone());
            let before = found.clone();
            found = self.short(false, before.clone(), |s| {
                let benv = s.bind_context(binds, &ctx, env, id)?;
                s.truth(body, &benv, st, "a CHOOSE predicate")
            })?;
            // the value matters only once found; until then this member is as good as any
            res = Some(match res {
                None => x,
                Some(r) => self.select(before, r, x)?,
            });
            if static_bool(&found) == Some(true) {
                break;
            }
        }
        self.check(found, FaultCause::EvalError, CHOOSE_NONE.into(), id)?;
        match res {
            Some(r) => Ok(r),
            None => unsupported("a CHOOSE over no member that a check did not stop"),
        }
    }

    /// The member `CHOOSE` takes of the known `set`, more than code is written for
    fn choose_row(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        set: &CanonValue,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let holds = |s: &mut Self, row| {
            let inner = s.bind_loop(binds, row, TupleWidth::Exact, env, id)?;
            s.truth(body, &inner, st, "a CHOOSE predicate")
        };
        let of = RowBody {
            kind: Collect::Filter,
            value: &holds,
        };
        if let Rows::Known { kept, failing } =
            self.known_rows(&of, std::slice::from_ref(set), 1, id)?
        {
            return match (kept.into_iter().next(), failing) {
                (Some(x), _) => Ok(CoreVal::Static(x)),
                (None, Some(row)) => self.raise_row(&of, row),
                (None, None) => self.fail(FaultCause::EvalError, CHOOSE_NONE.into(), id),
            };
        }
        // the run tests the members up to the first that holds, and keeps it
        let first = self.set_members(set, id)?.first().cloned();
        let Some(first) = first else {
            return self.fail(FaultCause::EvalError, CHOOSE_NONE.into(), id);
        };
        let (plan, members) = self.plan(vec![Domain::Set(CoreVal::Static(set.clone()))]);
        let none = self.bool(false);
        let seed = self.make_seq(vec![none, CoreVal::Static(first)], id)?;
        let (at_found, at_value) = (self.int(1)?, self.int(2)?);
        let chosen = self.fold_loop(seed, FoldSource::Members(plan), id, |s, acc| {
            let found = s.apply(acc.clone(), at_found.clone(), id)?;
            let before = s.apply(acc, at_value.clone(), id)?;
            let holds = s.short(false, found.clone(), |s| holds(s, members.clone()))?;
            let [x] = members.as_slice() else {
                return unsupported("a CHOOSE of several parts");
            };
            let value = s.select(found, before, x.clone())?;
            s.make_seq(vec![holds, value], id)
        })?;
        let found = self.apply(chosen.clone(), at_found, id)?;
        self.check(found, FaultCause::EvalError, CHOOSE_NONE.into(), id)?;
        self.apply(chosen, at_value, id)
    }

    /// `{x \in S : P}` as a value: computed whole over a set TLC reduces; over another set
    /// TLC keeps the filter lazily, so it is computed here only where its predicate can
    /// neither fail nor perform an effect, when when TLC tests it cannot matter
    pub(super) fn filter_value(
        &mut self,
        b: &'a Bind,
        p: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let computed = self.form(st, &b.set, env).reduces() == Some(true);
        self.order_free(computed, Some(e.id()), |s| s.filter(b, p, env, st, e))
    }
}
