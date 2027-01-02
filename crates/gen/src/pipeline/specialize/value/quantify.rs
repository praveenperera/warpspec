//! Quantifiers, CHOOSE and set filters as values: unrolled over a few known members, or a loop

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind};
use warpspec_value::canon::{CanonValue, Node};

use super::super::env::{Bound, Env, LazyArgument};
use super::super::sets::{Asked, BoundWalk, Choice, Masked, RowBody, Rows, TupleWidth};
use super::super::{
    Halt, MAX_UNROLL, R, Spec, St, Trial, members, sorts, static_bool, unsupported,
};
use super::Demand;
use super::build::{all_static, static_domain, static_domains};
use crate::pipeline::core_ir::{
    ArenaOp, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Domain, FoldSource, Sort, Stmt,
};

pub(super) const CHOOSE_NONE: &str = "Attempted to compute the value of an expression of form CHOOSE x \\in S: P, \
                           but no element of S satisfied P";

/// How many contexts bounds over the static `sets` have
fn context_count(sets: &[CanonValue]) -> usize {
    let len = |s: &CanonValue| match s.node() {
        Node::Set(xs) => xs.len(),
        Node::Bool(_)
        | Node::Int(_)
        | Node::Str(_)
        | Node::Model(_)
        | Node::Unsorted(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => 0,
    };
    sets.iter().map(len).fold(1, usize::saturating_mul)
}

/// The sets `vs` where each is known at compile time and they have few enough contexts to write
/// code for each. A loop walks any other
pub(in crate::pipeline::specialize) fn unrolled_sets(vs: &[CoreVal]) -> Option<Vec<CanonValue>> {
    all_static(vs).filter(|sets| context_count(sets) <= MAX_UNROLL)
}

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
        let mut domains = match self.or_declined(|s| s.bind_domains(binds, env, st, id))? {
            Some(domains) => domains,
            None => {
                self.binds_tuples(st, binds, env)?;
                if let Some((_, at)) = self.lone_member(binds, env, st)? {
                    return self.truth(body, &at, st, "a quantifier's body");
                }
                let loose = match binds {
                    [bind] => self.loose_members(&bind.set, env, st)?,
                    _ => None,
                };
                let loose = match loose {
                    Some(set) => self.listed_loosely(set, Asked::Each, id)?,
                    None => None,
                };
                if let Some(xs) = loose {
                    self.sorted_together(&xs, id)?;
                    return self.scanned(xs.len(), !forall, id, |s, i| {
                        let member = [xs[i].clone()];
                        let benv = s.bind_context(binds, &member, env, id)?;
                        s.truth(body, &benv, st, "a quantifier's body")
                    });
                }
                self.bind_domains(binds, env, st, id)?
            }
        };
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
            if let ([bind], [BoundWalk::Each(Domain::Set(base))]) = (binds, domains.as_slice())
                && let Some(Masked { set, decided }) =
                    self.quantifier_by_masks(forall, (base, bind, body), env, st, id)?
            {
                if decided {
                    return Ok(set);
                }
                domains = vec![BoundWalk::Each(Domain::Set(set))];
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

    /// The member of `{x}` and the frames that name it, where `binds` bind one name to it and it
    /// has no value of its own, such as a function TLC keeps unbuilt. Nothing compares a lone
    /// member, so the name stands for it as written
    fn lone_member(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<(&'a Expr, Env<'a>)>> {
        let [bind] = binds else {
            return Ok(None);
        };
        let ExprKind::SetEnum(xs) = &bind.set.kind else {
            return Ok(None);
        };
        let [x] = xs.as_slice() else {
            return Ok(None);
        };
        if bind.tuple
            || (self.constructor(x, env).is_none() && !self.unlistable(x, env, st)?)
            || self.facts.effects.at(x.id()).any()
            || self.or_declined(|s| s.value(x, env, st))?.is_some()
        {
            return Ok(None);
        }
        self.value_by(x, env, st, Demand::Evaluated)?;
        let named = Bound::Lazy(LazyArgument::new(x, env, self.loops));
        Ok(Some((x, self.push_env(env, vec![named]))))
    }

    /// The sets of `domains` where the members of every one are known at compile time and the
    /// quantifier over them is unrolled rather than a loop
    pub(in crate::pipeline::specialize) fn unrolled(
        &mut self,
        domains: &[BoundWalk],
    ) -> Option<Vec<CanonValue>> {
        let sets = static_domains(domains)?;
        let contexts = context_count(&sets);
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
        (binds, domains): (&'a [Bind], Vec<BoundWalk>),
        body: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let (plan, members) = self.walk_plan(domains);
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
        (d, e): (Demand, &'a Expr),
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let binds = std::slice::from_ref(b);
        if let Some((member, at)) = self.lone_member(binds, env, st)? {
            let holds = self.truth(body, &at, st, "a CHOOSE predicate")?;
            return self.cond(
                holds,
                |s| s.value_by(member, env, st, d),
                |s| s.fail(FaultCause::EvalError, CHOOSE_NONE.into(), id),
            );
        }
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
            self.func_set([d, r], Some(b.set.id()), env, st, (Demand::Listed, true))?
        } else {
            self.domain_set(&b.set, env, st, Demand::Sorted, id)?
        };
        let sets = [self.enumerable(domain, id)?];
        let Some(statics) = unrolled_sets(&sets) else {
            let [domain] = sets;
            if let CoreVal::Static(listed) = &domain {
                return self.choose_row(binds, body, listed, env, st, id);
            }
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
            return self.least(chosen, id);
        };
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
            None => unsupported(
                DeclineRule::CertainFailure,
                "a CHOOSE over no member that a check did not stop",
            ),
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
                return unsupported(DeclineRule::OperandSort, "a CHOOSE of several parts");
            };
            let value = s.select(found, before, x.clone())?;
            s.make_seq(vec![holds, value], id)
        })?;
        let found = self.apply(chosen.clone(), at_found, id)?;
        self.check(found, FaultCause::EvalError, CHOOSE_NONE.into(), id)?;
        self.apply(chosen, at_value, id)
    }

    /// The first member of `set` in TLC's order, or the error of a `CHOOSE` that finds none
    pub(in crate::pipeline::specialize) fn least(
        &mut self,
        set: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let CoreVal::Static(c) = &set {
            return match members(c).and_then(|xs| xs.into_iter().next()) {
                Some(x) => Ok(CoreVal::Static(x)),
                None => self.fail(FaultCause::EvalError, CHOOSE_NONE.into(), id),
            };
        }
        let elem = sorts::elem(&sorts::of(&set));
        if elem == Sort::Dynamic {
            let site = self.site(ArenaOp::First.fault_cause(), CHOOSE_NONE.into(), id);
            let first = CoreExpr::Arena {
                op: ArenaOp::First,
                held: self.functions,
                args: vec![set],
                site,
            };
            return Ok(self.bind(first, elem));
        }
        let card = self.bind(CoreExpr::Unary(CoreUnOp::Card, set.clone()), Sort::Int);
        let zero = CoreVal::Static(self.tree.int(0));
        let found = self.bind(CoreExpr::Binary(CoreBinOp::Gt, card, zero), Sort::Bool);
        self.check(found, FaultCause::EvalError, CHOOSE_NONE.into(), id)?;
        Ok(self.bind(CoreExpr::First(set), elem))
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
        d: Demand,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let class = self.value_class(st, &b.set, env);
        if d.is_evaluated() && self.never_at_once(&b.set, env, st)? {
            self.value_by(&b.set, env, st, Demand::Evaluated)?;
            return self.discarded_set(id);
        }
        if d.is_evaluated()
            && let Some(choice) = self.evaluated_choice(&b.set, env, st)?
        {
            self.binds_tuples(st, std::slice::from_ref(b), env)?;
            return self.filter_of_choice((b, p), env, &choice, st, e);
        }
        if !d.is_evaluated()
            && let Some(subsets) = self.narrowed_power((b, p), env, st)?
        {
            return Ok(CoreVal::Static(subsets));
        }
        self.binds_tuples(st, std::slice::from_ref(b), env)?;
        let d = self.opened((&b.set, env), st, d, id)?;
        let base = |s: &mut Self| s.domain_set(&b.set, env, st, d.of_walked(), id);
        let set = match self.or_declined(base)? {
            Some(set) => set,
            None => match self.loose_filter(b, p, env, st, d, id)? {
                Some(kept) => return Ok(kept),
                None => base(self)?,
            },
        };
        let computed = class.class.reduces() == Some(true)
            || (d.tests_empty()
                && matches!(&set, CoreVal::Static(c) if members(c).is_some_and(|xs| xs.len() <= 1)));
        self.order_free(computed, id, |s| s.filter_with(b, set, p, env, st, e))
    }

    /// `{b : p}` over the set `choice` gives, which TLC tests where it lists that set at once and
    /// keeps where it does not
    fn filter_of_choice(
        &mut self,
        (b, p): (&'a Bind, &'a Expr),
        env: &Env<'a>,
        choice: &Choice<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        self.chosen(choice, st, &|s, (set, at)| {
            if s.never_at_once(set, at, st)? {
                s.value_by(set, at, st, Demand::Evaluated)?;
                return s.discarded_set(id);
            }
            let listed = s.value_class(st, set, at).class.reduces() == Some(true);
            let set = s.domain_set(set, at, st, Demand::Evaluated, id)?;
            s.order_free(listed, id, |s| s.filter_with(b, set, p, env, st, e))
        })
    }

    /// `{b : p}` where no one value holds the members of its base together and the model tells
    /// which of them `p` keeps. TLC tests every member, so one whose test fails is its error in
    /// any order
    fn loose_filter(
        &mut self,
        b: &'a Bind,
        p: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        // TLC keeps a filter over a set it keeps, and then tests no member before it is listed
        let whole =
            d.lists_whole() || self.value_class(st, &b.set, env).class.reduces() == Some(true);
        if !whole && !d.tests_empty() {
            return Ok(None);
        }
        let Some(base) = self.loose_members(&b.set, env, st)? else {
            return Ok(None);
        };
        let asked = match whole && !self.may_raise_non_eval(p, st, 16) {
            true => Asked::Each,
            false => Asked::First,
        };
        let Some(xs) = self.listed_loosely(base, asked, id)? else {
            return Ok(None);
        };
        self.binds_tuples(st, std::slice::from_ref(b), env)?;
        let keeps = |s: &mut Self, x: &CanonValue| -> R<CoreVal> {
            let env = s.bind_context(std::slice::from_ref(b), std::slice::from_ref(x), env, id)?;
            s.truth(p, &env, st, "a set filter's predicate")
        };
        let kept = self.probe(|s| {
            let mut kept = Vec::with_capacity(xs.len());
            for x in &xs {
                let Some(keep) = static_bool(&keeps(s, x)?) else {
                    return Ok(Trial::Proof(None));
                };
                if keep {
                    kept.push(x.clone());
                }
            }
            Ok(Trial::Proof(Some(kept)))
        });
        match kept {
            Ok(Some(kept)) => {
                if d.sorts() {
                    self.sorted_together(&kept, id)?;
                }
                self.op(self.tree.set(kept), id)
                    .map(|set| Some(CoreVal::Static(set)))
            }
            Ok(None) | Err(Halt::Decline(_)) => Ok(None),
            Err(Halt::Fails(_)) => {
                // only the first member TLC keeps is sure to be asked for
                self.scanned(xs.len(), !whole, id, |s, i| {
                    let keep = keeps(s, &xs[i])?;
                    Ok(if whole { s.bool(true) } else { keep })
                })?;
                Ok(None)
            }
            Err(h @ Halt::Halted(_)) => Err(h),
        }
    }
}
