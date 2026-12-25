//! Set filters, listed or kept lazy as TLC keeps them

use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, LocalSlot, PathEl};

use crate::error::{Fault, R, TlcError, WalkFault};
use crate::eval::Machine;
use crate::eval::context::{Ctx, SnapCtx};
use crate::eval::effects::Deferral;
use crate::eval::env::{Binding, Env, bind_slots, destructure_slots, push};
use crate::eval::members::{Members, Walked};
use crate::eval::startup::Folding;
use crate::eval::state_memo::{MemoScope, StateResult};
use crate::value::{self, Lazy, LazySet, Listed, Origin, Value};

/// Closure state of a lazy set filter (`SetPredValue`) addressed by [`value::LazyFilterId`]
#[derive(Clone)]
pub(crate) struct LazyFilterEntry<'p> {
    pub bind: &'p Bind,
    pub set: Value,
    pub body: &'p Expr,
    pub env: Env<'p>,
    pub ctx: SnapCtx,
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
        m.alloc_lazy_filter(LazyFilterEntry {
            bind: self.bind,
            set,
            body: self.body,
            env: self.env.clone(),
            ctx: SnapCtx::from_ctx(self.cx),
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
        // TLC keeps a filter over any non-reducible set as a lazy `SetPredValue`; when the
        // base is infinite/unlisted, hold it as an opaque lazy filter closure without listing
        if !reducible && matches!(&set, Value::Lazy(l) if value::is_unlisted(l)) {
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
                    return Ok(Value::Lazy(LazySet::new(Lazy::FailedFilter(
                        set,
                        budget.items(out)?,
                        err,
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
            let env2 = push(self.env, destructure_slots(self.bind, &x)?);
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
        if good_items.len() < 63 && (1u64 << good_items.len()) <= value::LIST_LIMIT {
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
        Ok(Some(Value::Lazy(LazySet::new(Lazy::Subset(good_set)))))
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

    /// `x \in {y \in S : P}` for a filter built at this use. TLC keeps a filter of a set
    /// other than an enumeration or interval as a SetPredValue, whose `member` tests `x \in S`
    /// and then `P(x)` and lists nothing, so the interpreter does not list it either; an error
    /// in `P(x)` is one TLC wraps as the listing would not, which tier 0 declines
    pub(super) fn member(&self, m: &Machine<'p>, x: &Value) -> R<bool> {
        let base = &self.bind.set;
        // Nested filter or lazy set operation (e.g. `{B \in Break : IsSolution(B)}`): test
        // membership in the base recursively without eagerly materializing it.
        let in_base = if m.fresh_filter(base, self.env, self.cx).is_some()
            || matches!(
                &base.kind,
                ExprKind::Builtin(
                    BuiltinId::SetMinus | BuiltinId::Intersect | BuiltinId::BigUnion,
                    _
                )
            ) {
            m.member_of(x, base, self.env, self.cx)
        } else {
            let set = m.eval(base, self.env, self.cx)?;
            if value::is_reducible(&set) {
                let built = self.eval(m, set, None)?;
                return value::member(x, &built, m.budget());
            }
            value::member(x, &set, m.budget())
        };
        // TLC's lazy sets wrap an error a member test raises in a FingerprintException
        if !in_base.map_err(Fault::demote_module)? {
            return Ok(false);
        }
        let env2 = push(self.env, destructure_slots(self.bind, x)?);
        let holds = {
            let _deferred = m.defer(Deferral::FilterPredicate);
            m.bool(self.body, &env2, self.cx)
        };
        m.lazily(holds, "{x \\in S : P}'s P")
    }
}

impl<'p> Machine<'p> {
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
                        if op.params.is_empty() && cache.memo.borrow().value().is_none() =>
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
        let _g = self.enter()?;
        let entry = self.lazy.filters.borrow()[id.0 as usize].clone();
        let budget = self.budget();
        let non_enum = match &entry.set {
            Value::Set(_) => false,
            Value::Lazy(l) => matches!(&**l, Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_)),
            _ => true,
        };
        if non_enum {
            return Err(Fault::eval(format!(
                "Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable",
                entry.set
            ))
            .into());
        }
        let members = Members::walk_in(&entry.set, budget, false, Some(self))?;
        let cx = entry.ctx.as_ctx();
        let mut out = Vec::new();
        for i in 0..members.len() {
            budget.tick()?;
            let x = members.get(i, budget)?;
            let env2 = push(&entry.env, destructure_slots(entry.bind, &x)?);
            if self
                .bool(entry.body, &env2, &cx)
                .map_err(Fault::demote_module)?
            {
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

    /// Walks a lazy filter's set in TLC's `elements()` order, preserving any prefix before a
    /// TLC error as [`Members::PrefixFault`]
    pub(super) fn filter_members(&self, id: value::LazyFilterId) -> Walked<Members> {
        let _g = self.enter()?;
        let entry = self.lazy.filters.borrow()[id.0 as usize].clone();
        let budget = self.budget();
        let non_enum = match &entry.set {
            Value::Set(_) => false,
            Value::Lazy(l) => matches!(&**l, Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_)),
            _ => true,
        };
        if non_enum {
            return Err(Fault::eval(format!(
                "Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable",
                entry.set
            ))
            .into());
        }
        let members = Members::walk_in(&entry.set, budget, false, Some(self))?;
        let cx = entry.ctx.as_ctx();
        let mut out = Vec::new();
        for i in 0..members.len() {
            budget.tick()?;
            let x = match members.get(i, budget) {
                Ok(x) => x,
                Err(f) => match TlcError::of(&f) {
                    Some(err) => {
                        return Ok(Members::PrefixFault(value::FilterPrefix::new(
                            budget.items(out)?,
                            err,
                        )));
                    }
                    None => return Err(f.into()),
                },
            };
            let env2 = match destructure_slots(entry.bind, &x) {
                Ok(slots) => push(&entry.env, slots),
                Err(f) => match TlcError::of(&f) {
                    Some(err) => {
                        return Ok(Members::PrefixFault(value::FilterPrefix::new(
                            budget.items(out)?,
                            err,
                        )));
                    }
                    None => return Err(f.into()),
                },
            };
            match self
                .bool(entry.body, &env2, &cx)
                .map_err(Fault::demote_module)
            {
                Ok(true) => budget.push(&mut out, x)?,
                Ok(false) => {}
                Err(f) => match TlcError::of(&f) {
                    Some(err) => {
                        return Ok(Members::PrefixFault(value::FilterPrefix::new(
                            budget.items(out)?,
                            err,
                        )));
                    }
                    None => return Err(f.into()),
                },
            }
        }
        let items = budget.items(out)?;
        Ok(if members.sorted() {
            Members::Listed(items)
        } else {
            Members::Walk(items)
        })
    }

    /// Whether a lazy filter yields no member, stopping at the first passing member as TLC's
    /// `SetPredValue.isEmpty()` does while preserving [`WalkFault::UnionOrder`]
    pub(super) fn filter_is_empty_walked(&self, id: value::LazyFilterId) -> Walked<bool> {
        let _g = self.enter()?;
        let entry = self.lazy.filters.borrow()[id.0 as usize].clone();
        let budget = self.budget();
        let non_enum = match &entry.set {
            Value::Set(_) => false,
            Value::Lazy(l) => matches!(&**l, Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_)),
            _ => true,
        };
        if non_enum {
            return Err(Fault::eval(format!(
                "Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable",
                entry.set
            ))
            .into());
        }
        let members = Members::walk_in(&entry.set, budget, false, Some(self))?;
        let cx = entry.ctx.as_ctx();
        for i in 0..members.len() {
            budget.tick()?;
            let x = members.get(i, budget)?;
            let env2 = push(&entry.env, destructure_slots(entry.bind, &x)?);
            if self
                .bool(entry.body, &env2, &cx)
                .map_err(Fault::demote_module)?
            {
                return Ok(false);
            }
        }
        Ok(true)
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
