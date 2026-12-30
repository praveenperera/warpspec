//! Set filters, listed or kept lazy as TLC keeps them

use std::cell::Cell;

use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, LocalSlot, PathEl};
use warpspec_value::error::TlcException;

use crate::diagnostic::ValueSource;
use crate::error::{Fault, R, TlcError, WalkFault};
use crate::eval::Machine;
use crate::eval::context::{Ctx, SnapCtx};
use crate::eval::effects::Deferral;
use crate::eval::env::{Binding, Env, bind_slots, enumeration_slots, push};
use crate::eval::members::{Members, Walked};
use crate::eval::op_cache::Fold;
use crate::eval::startup::Folding;
use crate::eval::state_memo::{MemoScope, StateResult};
use crate::formats;
use crate::value::{self, FilterFailure, Lazy, LazyFilterId, LazySet, Listed, Origin, Value};

/// Closure state of a lazy set filter (`SetPredValue`) addressed by [`value::LazyFilterId`]
#[derive(Clone)]
pub(crate) struct LazyFilterEntry<'p> {
    pub bind: &'p Bind,
    pub set: Value,
    pub body: &'p Expr,
    pub env: Env<'p>,
    pub ctx: SnapCtx,
    /// Whether an operation listed the filter. TLC may hold the listing in its place from then
    /// on, so the predicate can have no more effects
    pub listed: Cell<bool>,
}

impl<'p> LazyFilterEntry<'p> {
    /// Both membership and enumeration use the predicate's captured control
    pub(super) fn test(&self, m: &Machine<'p>, x: &Value) -> R<bool> {
        let env = push(&self.env, m.converted_slots(self.bind, x)?);
        let _deferred = (self.listed.get()).then(|| m.defer(Deferral::FilterPredicate));
        m.bool(self.body, &env, &self.ctx.as_ctx())
    }

    /// Whether the filter's set is one `SetPredValue$Enumerator` opens, which raises otherwise
    pub(super) fn enumerable(&self) -> R<()> {
        if value::walkable(&self.set) {
            return Ok(());
        }
        Err(Fault::eval(format!(
            "Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable",
            self.set
        )))
    }

    /// `SetPredValue.member`, which tests `x \in S` and then `P(x)`
    pub(super) fn member(&self, m: &Machine<'p>, x: &Value) -> R<bool> {
        m.member_in(x, &self.set, ValueSource::Unknown)
            .and_then(|inside| Ok(inside && self.test(m, x)?))
            .map_err(|fault| match undecided(&fault) {
                true => m.undecided_member(x, &self.set, self.body),
                false => fault,
            })
    }
}

/// Whether `SetPredValue.member` catches `fault`. It catches an `EvalException` from either of
/// its tests, unlike enumeration, and no other exception
fn undecided(fault: &Fault) -> bool {
    fault.class().tlc_exception() == Some(TlcException::Eval)
}

/// `{x \in S : P}` where it is evaluated: its bound, its predicate, and the scope and states
/// the predicate reads
pub(super) struct FilterSite<'a, 'p> {
    pub(super) bind: &'p Bind,
    pub(super) body: &'p Expr,
    pub(super) env: &'a Env<'p>,
    pub(super) cx: &'a Ctx<'a>,
}

impl<'p> FilterSite<'_, 'p> {
    /// The filter as TLC's lazy `SetPredValue` over the set `set` that `S` evaluated to, which
    /// tests a member only when a later use reaches it
    fn keep_lazy(&self, m: &Machine<'p>, set: Value) -> R<Value> {
        let id = self.keep(m, set)?;
        Ok(Value::Lazy(LazySet::new(Lazy::Filter(id))))
    }

    fn keep(&self, m: &Machine<'p>, set: Value) -> R<LazyFilterId> {
        m.alloc_lazy_filter(LazyFilterEntry {
            bind: self.bind,
            set,
            body: self.body,
            env: self.env.clone(),
            ctx: SnapCtx::from_ctx(self.cx),
            listed: Cell::new(false),
        })
    }

    /// The filter over the set `set` that `S` evaluated to
    pub(super) fn eval(
        &self,
        m: &Machine<'p>,
        set: Value,
        memo: Option<MemoScope<'_>>,
    ) -> R<Value> {
        let budget = m.budget();
        // Exact set-theoretic equivalence for filters of a powerset by a pointwise universal
        // predicate: `{E \in SUBSET S : \A e \in E : P(e)} == SUBSET {e \in S : P(e)}` when
        // `P` is pure, independent of `E`, and Boolean on every member of `S`. This preserves
        // exact membership, cardinality, and TLC's SubsetValue enumeration order without
        // walking 2^|S| subsets (e.g. SpanTreeTest5Nodes's 2^32 powerset).
        if let Some(reduced) = self.subset_forall(m, &set)? {
            return Ok(reduced);
        }
        // TLC lists the members of a set enumeration or interval that pass into a
        // ValueVec, which -maxSetSize bounds, and keeps a filter of any other set as
        // a lazy SetPredValue
        let reducible = value::is_reducible(&set);
        // TLC keeps these predicates unevaluated until a later operation needs
        // their members. In particular, a discarded successor does not run them.
        if !reducible
            && (matches!(&set, Value::Lazy(l) if value::is_unlisted(l))
                || expr_has_effects(self.body))
        {
            return self.keep_lazy(m, set);
        }
        // the interpreter lists a filter TLC keeps lazy, and a base it cannot list
        // (SUBSET of a set whose members do not compare) TLC may never list: TLC
        // tests a member against the base and P alone, a rule the interpreter lacks.
        // A fresh `UNION` (built right here or by a non-memoized operator) has never been
        // converted in place in TLC, so TLC's `UnionValue.elements()` always walks `xs` as built.
        let gave_up = || m.expired() || m.limits.memory.stopped().is_some();
        let union = match &set {
            Value::Lazy(l) => match &**l {
                Lazy::Union(s) => Some(s),
                _ => None,
            },
            _ => None,
        };
        let members = match union {
            Some(s) if m.fresh_unions(&self.bind.set, 32) => {
                match Members::of_union_in(&set, s, budget, true, Some(m)) {
                    Err(WalkFault::UnionOrder(f)) => return Err(f),
                    Err(WalkFault::Other(Fault::Unsupported(_))) if !gave_up() => {
                        return self.keep_lazy(m, set);
                    }
                    r => r.map_err(WalkFault::into_fault)?,
                }
            }
            _ => match Members::walk_in(&set, budget, false, Some(m)) {
                Err(WalkFault::UnionOrder(f)) if union.is_some() => return Err(f),
                r => match r.map_err(WalkFault::into_fault) {
                    Err(
                        Fault::Unsupported(_)
                        | Fault::Eval(_)
                        | Fault::Method(_)
                        | Fault::Sourced(_)
                        | Fault::Undefined(_),
                    ) if !reducible && !gave_up() && set.is_set() => {
                        return self.keep_lazy(m, set);
                    }
                    Err(
                        Fault::MaybeEval(why)
                        | Fault::Eval(why)
                        | Fault::Method(why)
                        | Fault::Sourced(why)
                        | Fault::Undefined(why)
                        | Fault::Module(why)
                        | Fault::Arithmetic(_, why)
                        | Fault::EmptySequence(why)
                        | Fault::Overflow(why)
                        | Fault::Assert(why),
                    ) if !reducible && set.is_set() => {
                        return Err(Fault::unsupported(format!(
                            "a filter TLC keeps lazy over a set it lists only where it must: {why}"
                        )));
                    }
                    r => r?,
                },
            },
        };
        // open the fresh domain before using a prior walk. Only immutable
        // elements and passing subsets survive across evaluations
        let powerset = match (&members, memo) {
            (Members::Subset(domain, _), Some(memo)) if domain.iter().all(value::can_reuse) => {
                Some((memo, domain))
            }
            _ => None,
        };
        if let Some((memo, domain)) = powerset
            && let Some(StateResult::Powerset {
                domain: old,
                passed,
            }) = memo.lookup()
            && domain.len() == old.len()
            && domain.iter().zip(old.iter()).all(|(a, b)| a.identical(b))
        {
            return Ok(Value::unreduced_walk(
                passed,
                members.sorted(),
                Origin::Filter(set, Listed::default()),
            ));
        }
        let mut out = Vec::new();
        let walked = {
            let _deferred = (!reducible).then(|| m.defer(Deferral::FilterPredicate));
            self.pick(m, &members, reducible, &mut out)
        };
        match walked {
            Ok(()) => {}
            // a predicate that reads the state fails on whichever member a later operation of
            // the fold asks about, so the filter keeps it rather than the failure alone
            Err(f)
                if !reducible
                    && m.startup.folding.get() == Some(Folding::ReadsState)
                    && f.is_tlc_error() =>
            {
                return self.keep_lazy(m, set);
            }
            Err(f) if !reducible => match TlcError::of(&f) {
                Some(err) => {
                    // TLC's call stack holds the predicate's frames under those of the
                    // operation that lists the filter, which only running it there gives
                    let failure = match m.in_diagnostic() {
                        true => FilterFailure::met_again(err, self.keep(m, set.clone())?),
                        false => FilterFailure::new(err),
                    };
                    return Ok(Value::Lazy(LazySet::new(Lazy::FailedFilter(
                        set,
                        budget.items(out)?,
                        failure,
                    ))));
                }
                None => return Err(f),
            },
            Err(f) => return Err(f),
        }
        if reducible {
            return members.subset(out, budget);
        }
        let result = members.unreduced(out, Origin::Filter(set, Listed::default()), budget)?;
        if let Some(memo) = memo
            && let Value::Lazy(l) = &result
            && let Lazy::Unreduced(xs, walk, Origin::Filter(base, _)) = &**l
        {
            if let Some((_, domain)) = powerset {
                if xs.iter().all(value::can_reuse) {
                    memo.store(StateResult::Powerset {
                        domain: domain.clone(),
                        passed: xs.clone(),
                    });
                }
            } else if value::can_reuse_filter(base, xs) {
                memo.store(StateResult::Filter(xs.clone(), *walk));
            }
        }
        Ok(result)
    }

    /// The members of `members` that pass, onto `out`, under -maxSetSize where TLC lists the
    /// filter (`reducible`)
    fn pick(
        &self,
        m: &Machine<'p>,
        members: &Members,
        reducible: bool,
        out: &mut Vec<Value>,
    ) -> R<()> {
        let budget = m.budget();
        for i in 0..members.len() {
            budget.tick()?;
            let x = members.get(i, budget)?;
            // TLC binds a tuple bound to the member as it evaluates P on it; for non-reducible
            // sets `eval` captures any TlcError into `Lazy::FailedFilter`
            let slots = if reducible {
                enumeration_slots(self.bind, &x)?
            } else {
                m.converted_slots(self.bind, &x)?
            };
            let env2 = push(self.env, slots);
            if m.bool(self.body, &env2, self.cx)? {
                budget.push(out, x)?;
                if reducible {
                    budget.check_set_size(out.len() as u64)?;
                }
            }
        }
        Ok(())
    }

    /// Reduces `{E \in SUBSET S : \A e \in E : P(e)}` (and pure conjunctions of such
    /// universal quantifiers over `E`) to `SUBSET {e \in S : P(e)}` when `P` is pure,
    /// independent of `E`, and evaluates to a Boolean on every member of `S`. Returns `None`
    /// to fall back to general filtering whenever any precondition does not hold.
    fn subset_forall(&self, m: &Machine<'p>, set: &Value) -> R<Option<Value>> {
        if self.bind.tuple {
            return Ok(None);
        }
        let Value::Lazy(l) = set else {
            return Ok(None);
        };
        let Lazy::Subset(inner_s) = &**l else {
            return Ok(None);
        };
        let mut preds: Vec<(&'p Bind, &'p Expr)> = Vec::new();
        if !collect_subset_forall_preds(self.body, &mut preds) || preds.is_empty() {
            return Ok(None);
        }
        if preds
            .iter()
            .any(|(_, p)| references_slot(p, 1, 0) || expr_has_effects(p))
        {
            return Ok(None);
        }
        let budget = m.budget();
        let Ok(base_members) = Members::of(inner_s, budget) else {
            return Ok(None);
        };
        // Only run the reduction when the inner base `S` itself is small enough to scan cleanly.
        if base_members.len() > value::LIST_LIMIT as u128 {
            return Ok(None);
        }
        let Some(good) = self.pointwise(m, &preds, &base_members)? else {
            return Ok(None);
        };
        let good_set = base_members.subset(good, budget)?;
        let good_items = good_set.members_for_enum(budget)?;
        if good_items.len() < 63
            && (1u64 << good_items.len()) <= value::LIST_LIMIT
            && budget.check_set_size(1u64 << good_items.len()).is_ok()
        {
            let n = 1usize << good_items.len();
            let mut out = budget.vec(n)?;
            for i in 0..n {
                budget.tick()?;
                out.push(value::subset_at(&good_items, i as u64));
            }
            return Ok(Some(Value::unreduced_walk(
                budget.items(out)?,
                true,
                Origin::Filter(set.clone(), Listed::default()),
            )));
        }
        // TLC still holds a SetPredValue. Listing it grows a ValueVec even though
        // an equivalent SubsetValue can answer size without listing any subsets.
        self.keep_lazy(m, set.clone()).map(Some)
    }

    /// The members of `base` that pass every one of `preds`, or `None` where one fails or is
    /// no Boolean on any of them
    fn pointwise(
        &self,
        m: &Machine<'p>,
        preds: &[(&'p Bind, &'p Expr)],
        base: &Members,
    ) -> R<Option<Vec<Value>>> {
        let budget = m.budget();
        // Dummy frame for `E` (unreferenced by `P`), so `P`'s local slots resolve directly.
        let e_env = push(self.env, vec![Binding::Val(Value::FALSE)]);
        let _deferred = m.defer(Deferral::FilterPredicate);
        let mut good = Vec::new();
        for i in 0..base.len() {
            budget.tick()?;
            let elem = base.get(i, budget)?;
            let mut keep = true;
            for &(qb, qp) in preds {
                let Ok(slots) = bind_slots(qb, &elem) else {
                    return Ok(None);
                };
                match m.eval(qp, &push(&e_env, slots), self.cx) {
                    Ok(Value::Bool(true)) => {}
                    Ok(Value::Bool(false)) => {
                        keep = false;
                        break;
                    }
                    // If `P` fails or is non-Boolean on any `e \in S`, fall back so we never
                    // raise an error on an element TLC's enumeration order would not reach.
                    Ok(_) => return Ok(None),
                    Err(f) if f.is_tlc_error() => return Ok(None),
                    Err(refusal) => return Err(refusal),
                }
            }
            if keep {
                budget.push(&mut good, elem)?;
            }
        }
        Ok(Some(good))
    }

    /// `x \in {y \in S : P}` for a filter TLC keeps as a SetPredValue, whose `member` tests
    /// `x \in S`, which came to `in_base`, and then `P(x)` and lists nothing. `base` gives `S`
    /// for the message of a test that cannot decide
    pub(super) fn member(
        &self,
        m: &Machine<'p>,
        x: &Value,
        in_base: R<bool>,
        base: impl FnOnce() -> R<Value>,
    ) -> R<bool> {
        let holds = in_base.and_then(|inside| {
            if !inside {
                return Ok(false);
            }
            let env = push(self.env, m.converted_slots(self.bind, x)?);
            let _deferred = m.defer(Deferral::FilterPredicate);
            m.bool(self.body, &env, self.cx)
        });
        holds.map_err(|fault| {
            if !undecided(&fault) {
                return fault;
            }
            match base() {
                Ok(set) => m.undecided_member(x, &set, self.body),
                Err(refusal) if refusal.is_refusal() => refusal,
                Err(_) => fault.demote_eval(),
            }
        })
    }
}

impl<'p> Machine<'p> {
    /// The error `SetPredValue.member` raises in place of the `EvalException` it caught testing
    /// `x`. The filter holds no source, as `CallStackTool` copies it without one, so whether TLC
    /// wraps this error in turn is for the operation that asked the filter to say
    fn undecided_member(&self, x: &Value, set: &Value, body: &Expr) -> Fault {
        let shown = |v: &Value| {
            formats::ppr(
                &v.to_tla_string(self.budget())
                    .unwrap_or_else(|_| v.to_string()),
            )
        };
        let mut message = format!(
            "Cannot decide if element:\n{}\n is element of:\n{}\nand satisfies the predicate",
            shown(x),
            shown(set)
        );
        if let Some(at) = self.prog.locations.get(&body.id()) {
            message.push(' ');
            message.push_str(&at.location());
        }
        self.replaces_caught(&[x, set], message)
    }

    /// Whether every UNION reached through binary unions is built for this walk
    pub(super) fn fresh_unions(&self, expr: &Expr, depth: usize) -> bool {
        let Some(next) = depth.checked_sub(1) else {
            return false;
        };
        match &expr.kind {
            ExprKind::Builtin(BuiltinId::BigUnion | BuiltinId::Range, _) | ExprKind::SetEnum(_) => {
                true
            }
            ExprKind::Builtin(BuiltinId::Union, args) => {
                args.iter().all(|arg| self.fresh_unions(arg, next))
            }
            ExprKind::Call(id, _) if !self.may_keep(*id) => {
                self.fresh_unions(&self.prog.hir.ops[*id].body, next)
            }
            ExprKind::If(_, yes, no) => self.fresh_unions(yes, next) && self.fresh_unions(no, next),
            ExprKind::Case(arms, other) => {
                arms.iter().all(|(_, value)| self.fresh_unions(value, next))
                    && other
                        .as_ref()
                        .is_none_or(|value| self.fresh_unions(value, next))
            }
            ExprKind::Label(inner) => self.fresh_unions(inner, next),
            _ => false,
        }
    }

    /// A function can test an argument against its domain before it ever lists
    /// the domain. Keep a fresh filter's predicate for that membership test.
    pub(super) fn function_domain(&self, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let Some(site) = self.fresh_filter(set, env, cx) else {
            return self.eval(set, env, cx);
        };
        if let ExprKind::Call(id, _) = set.kind
            && self.kept(id)?
        {
            return self.eval(set, env, cx);
        }
        self.frame(set, || {
            let _depth = self.enter()?;
            let base = self.function_domain(&site.bind.set, site.env, site.cx)?;
            if value::is_reducible(&base) {
                site.eval(self, base, None)
            } else {
                site.keep_lazy(self, base)
            }
        })
    }

    /// The filter `{x \in S : P}` that `set` builds afresh at this use, written there or as
    /// the body of a definition of no arguments TLC does not keep (or has not yet listed),
    /// with the scope its predicate reads
    pub(super) fn fresh_filter<'e>(
        &self,
        set: &'p Expr,
        env: &'e Env<'p>,
        cx: &'e Ctx<'e>,
    ) -> Option<FilterSite<'e, 'p>> {
        match &set.kind {
            ExprKind::SetFilter(bind, body) => Some(FilterSite {
                bind,
                body,
                env,
                cx,
            }),
            ExprKind::Call(id, args) if args.is_empty() => {
                let op = &self.prog.hir.ops[*id];
                let cache = self.prog.cache(*id);
                match &op.body.kind {
                    ExprKind::SetFilter(bind, body)
                        if op.params.is_empty()
                            && matches!(*cache.memo.borrow(), Fold::Pending | Fold::Unfolded) =>
                    {
                        Some(FilterSite {
                            bind,
                            body,
                            env: &None,
                            cx,
                        })
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Walks a lazy filter's set as TLC's enumerator does and keeps each entry whose
    /// predicate holds, repeats included, preserving [`WalkFault::UnionOrder`] across nested
    /// filters; `into_vector` grows the `ValueVec` of `SetPredValue.toSetEnum`, which
    /// `-maxSetSize` bounds
    pub(super) fn walk_filter(
        &self,
        id: value::LazyFilterId,
        into_vector: bool,
    ) -> Walked<Vec<Value>> {
        self.walk_entry(id, into_vector).map_err(|failure| {
            failure.map(|fault| {
                self.leaves_filter(id, &self.filter_set(id), &fault);
                fault
            })
        })
    }

    /// The lazy filter `id` as it is now
    pub(super) fn lazy_filter(&self, id: value::LazyFilterId) -> LazyFilterEntry<'p> {
        self.lazy.filters.borrow()[id.0 as usize].clone()
    }

    /// Whether evaluating a predicate of the lazy filters `set` holds may do or read more than
    /// the states it is evaluated in
    pub(crate) fn holds_filter_effect(&self, set: &Value) -> bool {
        value::any_lazy_filter(set, &mut |id| {
            let entry = self.lazy_filter(id);
            let uses = (self.prog.uses.expr(entry.body)).with(self.prog.uses.env(&entry.env));
            !uses.is_pure() || self.holds_filter_effect(&entry.set)
        })
    }

    /// Records that TLC may hold a listing of `set`, so no filter in it runs its predicate again
    pub(super) fn keeps_listing(&self, set: &Value) {
        value::any_lazy_filter(set, &mut |id| {
            let entry = self.lazy_filter(id);
            self.lazy.filters.borrow()[id.0 as usize].listed.set(true);
            self.keeps_listing(&entry.set);
            false
        });
    }

    /// The set the lazy filter `id` filters
    pub(super) fn filter_set(&self, id: value::LazyFilterId) -> Value {
        self.lazy.filters.borrow()[id.0 as usize].set.clone()
    }

    fn walk_entry(&self, id: value::LazyFilterId, into_vector: bool) -> Walked<Vec<Value>> {
        let _g = self.enter()?;
        let entry = self.lazy_filter(id);
        let budget = self.budget();
        entry.enumerable()?;
        let members = Members::walk_in(&entry.set, budget, false, Some(self))?;
        let mut out = Vec::new();
        for i in 0..members.len() {
            budget.tick()?;
            let x = members.get(i, budget)?;
            if entry.test(self, &x)? {
                budget.push(&mut out, x)?;
                if into_vector {
                    budget.check_set_size(out.len() as u64)?;
                }
            }
        }
        Ok(out)
    }

    /// Walks a lazy filter's set as TLC's enumerator does and keeps each entry whose
    /// predicate holds, repeats included; `into_vector` grows the `ValueVec` of
    /// `SetPredValue.toSetEnum`, which `-maxSetSize` bounds
    pub(super) fn filter_walk(&self, id: value::LazyFilterId, into_vector: bool) -> R<Vec<Value>> {
        self.walk_filter(id, into_vector)
            .map_err(WalkFault::into_fault)
    }
}

/// Collects pointwise universal predicates `\A e \in E : P(e)` from a filter body over `E`
/// (which is at `LocalSlot { depth: 0, idx: 0 }`). Returns `false` if any conjunct has another form.
fn collect_subset_forall_preds<'p>(e: &'p Expr, out: &mut Vec<(&'p Bind, &'p Expr)>) -> bool {
    match &e.kind {
        ExprKind::And(xs) => xs.iter().all(|x| collect_subset_forall_preds(x, out)),
        ExprKind::Quant(true, binds, body)
            if binds.len() == 1
                && matches!(
                    binds[0].set.kind,
                    ExprKind::Local(LocalSlot { depth: 0, idx: 0 })
                ) =>
        {
            out.push((&binds[0], body));
            true
        }
        _ => false,
    }
}

/// Whether `e` references the local slot at `(target_depth, target_idx)`.
fn references_slot(e: &Expr, target_depth: u32, target_idx: u32) -> bool {
    match &e.kind {
        ExprKind::Local(s) => s.depth == target_depth && s.idx == target_idx,
        ExprKind::CallLocal(s, args) => {
            (s.depth == target_depth && s.idx == target_idx)
                || args
                    .iter()
                    .any(|a| references_slot(a, target_depth, target_idx))
        }
        ExprKind::Let(g, body) => {
            g.defs.iter().any(|d| {
                let extra = 1 + u32::from(!d.params.is_empty());
                references_slot(&d.body, target_depth + extra, target_idx)
            }) || references_slot(body, target_depth + 1, target_idx)
        }
        ExprKind::Lambda(l) => references_slot(&l.body, target_depth + 1, target_idx),
        ExprKind::Quant(_, bs, body)
        | ExprKind::FuncCons(bs, body)
        | ExprKind::SetMap(body, bs) => {
            bs.iter()
                .any(|b| references_slot(&b.set, target_depth, target_idx))
                || references_slot(body, target_depth + bs.len() as u32, target_idx)
        }
        ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
            references_slot(&b.set, target_depth, target_idx)
                || references_slot(body, target_depth + 1, target_idx)
        }
        ExprKind::Except(g, ups) => {
            references_slot(g, target_depth, target_idx)
                || ups.iter().any(|(path, x)| {
                    path.iter().any(|el| match el {
                        PathEl::Idx(ix) => ix
                            .iter()
                            .any(|i| references_slot(i, target_depth, target_idx)),
                        PathEl::Field(_) => false,
                    }) || references_slot(x, target_depth + 1, target_idx)
                })
        }
        _ => {
            let mut found = false;
            e.each_child(&mut |c| {
                if !found && references_slot(c, target_depth, target_idx) {
                    found = true;
                }
            });
            found
        }
    }
}

/// Whether `e` directly invokes an effectful or non-deterministic builtin (does not follow
/// global calls; `Machine::effects` stays `Deferred(FilterPredicate)` so any effect
/// inside a called operator still refuses cleanly).
fn expr_has_effects(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Builtin(
            BuiltinId::Print
            | BuiltinId::PrintT
            | BuiltinId::TlcSet
            | BuiltinId::TlcGet
            | BuiltinId::RandomElement
            | BuiltinId::JavaTime,
            _,
        ) => true,
        ExprKind::Builtin(BuiltinId::Java(j), _) if j.reach() != crate::java::Reach::Pure => true,
        _ => {
            let mut found = false;
            e.each_child(&mut |c| {
                if !found && expr_has_effects(c) {
                    found = true;
                }
            });
            found
        }
    }
}
