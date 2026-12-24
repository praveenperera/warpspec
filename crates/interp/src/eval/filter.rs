//! Set filters, listed or kept lazy as TLC keeps them

use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, LocalSlot, PathEl};

use crate::error::{Fault, R, TlcError};
use crate::eval::Machine;
use crate::eval::context::{Ctx, SnapCtx};
use crate::eval::effects::{Deferral, Effects};
use crate::eval::env::{Binding, Env, bind_slots, destructure_slots, push};
use crate::eval::members::Members;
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

    /// `{x \in S : P}` over the set `set` that `S` evaluated to
    pub(super) fn filter(
        &self,
        (b, body): (&'p Bind, &'p Expr),
        set: Value,
        env: &Env<'p>,
        cx: &Ctx,
        memo: Option<MemoScope<'_>>,
    ) -> R<Value> {
        let budget = self.budget();
        // Exact set-theoretic equivalence for filters of a powerset by a pointwise universal
        // predicate: `{E \in SUBSET S : \A e \in E : P(e)} == SUBSET {e \in S : P(e)}` when
        // `P` is pure, independent of `E`, and Boolean on every member of `S`. This preserves
        // exact membership, cardinality, and TLC's SubsetValue enumeration order without
        // walking 2^|S| subsets (e.g. SpanTreeTest5Nodes's 2^32 powerset).
        if let Some(reduced) = self.subset_forall_filter((b, body), &set, env, cx)? {
            return Ok(reduced);
        }
        // TLC lists the members of a set enumeration or interval that pass into a
        // ValueVec, which -maxSetSize bounds, and keeps a filter of any other set as
        // a lazy SetPredValue
        let reducible = value::is_reducible(&set);
        // TLC keeps a filter over any non-reducible set as a lazy `SetPredValue`; when the
        // base is infinite/unlisted, hold it as an opaque lazy filter closure without listing
        if !reducible && matches!(&set, Value::Lazy(l) if value::is_unlisted(l)) {
            return self.alloc_lazy_filter(LazyFilterEntry {
                bind: b,
                set,
                body,
                env: env.clone(),
                ctx: SnapCtx::from_ctx(cx),
            });
        }
        // the interpreter lists a filter TLC keeps lazy, and a base it cannot list
        // (SUBSET of a set whose members do not compare) TLC may never list: TLC
        // tests a member against the base and P alone, a rule the interpreter lacks.
        // A fresh `UNION` (built right here or by a non-memoized operator) has never been
        // converted in place in TLC, so TLC's `UnionValue.elements()` always walks `xs` as built.
        let fresh_union = self.fresh_unions(&b.set, 32);
        let members = match (&set, fresh_union) {
            (Value::Lazy(l), true) if let Lazy::Union(s) = &**l => {
                match Members::of_union(&set, s, budget, true) {
                    Err(Fault::Unsupported(_))
                        if !self.expired() && self.memory.stopped().is_none() =>
                    {
                        return self.alloc_lazy_filter(LazyFilterEntry {
                            bind: b,
                            set,
                            body,
                            env: env.clone(),
                            ctx: SnapCtx::from_ctx(cx),
                        });
                    }
                    r => r?,
                }
            }
            _ => match Members::of(&set, budget) {
                Err(Fault::Unsupported(why))
                    if !reducible
                        && matches!(&set, Value::Lazy(l) if matches!(&**l, Lazy::Union(_)))
                        && why.starts_with("walking ") =>
                {
                    return Err(Fault::Unsupported(why));
                }
                Err(
                    Fault::Unsupported(_)
                    | Fault::Eval(_)
                    | Fault::Method(_)
                    | Fault::Sourced(_)
                    | Fault::Undefined(_),
                ) if !reducible
                    && !self.expired()
                    && self.memory.stopped().is_none()
                    && set.is_set() =>
                {
                    return self.alloc_lazy_filter(LazyFilterEntry {
                        bind: b,
                        set,
                        body,
                        env: env.clone(),
                        ctx: SnapCtx::from_ctx(cx),
                    });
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
        // an outer label or build keeps its own, stricter mode
        let was = self.effects.get();
        if !reducible && was == Effects::Run {
            self.effects
                .set(Effects::Deferred(Deferral::FilterPredicate));
        }
        let walked = self.filter_members((b, body), &members, reducible, env, cx, &mut out);
        self.effects.set(was);
        match walked {
            Ok(_) => {}
            // a predicate that reads the state fails on whichever member a later operation of
            // the fold asks about, so the filter keeps it rather than the failure alone
            Err(f)
                if !reducible
                    && self.folding.get() == Some(Folding::ReadsState)
                    && f.is_tlc_error() =>
            {
                return self.alloc_lazy_filter(LazyFilterEntry {
                    bind: b,
                    set,
                    body,
                    env: env.clone(),
                    ctx: SnapCtx::from_ctx(cx),
                });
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

    /// Reduces `{E \in SUBSET S : \A e \in E : P(e)}` (and pure conjunctions of such
    /// universal quantifiers over `E`) to `SUBSET {e \in S : P(e)}` when `P` is pure,
    /// independent of `E`, and evaluates to a Boolean on every member of `S`. Returns `None`
    /// to fall back to general filtering whenever any precondition does not hold.
    fn subset_forall_filter(
        &self,
        (b, body): (&'p Bind, &'p Expr),
        set: &Value,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Option<Value>> {
        if b.tuple {
            return Ok(None);
        }
        let Value::Lazy(l) = set else {
            return Ok(None);
        };
        let Lazy::Subset(inner_s) = &**l else {
            return Ok(None);
        };
        let mut preds: Vec<(&'p Bind, &'p Expr)> = Vec::new();
        if !collect_subset_forall_preds(body, &mut preds) || preds.is_empty() {
            return Ok(None);
        }
        if preds
            .iter()
            .any(|(_, p)| references_slot(p, 1, 0) || expr_has_effects(p))
        {
            return Ok(None);
        }
        let budget = self.budget();
        let Ok(base_members) = Members::of(inner_s, budget) else {
            return Ok(None);
        };
        // Only run the reduction when the inner base `S` itself is small enough to scan cleanly.
        if base_members.len() > value::LIST_LIMIT as u128 {
            return Ok(None);
        }
        // Dummy frame for `E` (unreferenced by `P`), so `P`'s local slots resolve directly.
        let e_env = push(env, vec![Binding::Val(Value::FALSE)]);
        let was = self.effects.get();
        if was == Effects::Run {
            self.effects
                .set(Effects::Deferred(Deferral::FilterPredicate));
        }
        let mut good = Vec::new();
        let mut aborted = false;
        for i in 0..base_members.len() {
            budget.tick()?;
            let elem = base_members.get(i, budget)?;
            let mut keep = true;
            for &(qb, qp) in &preds {
                let Ok(slots) = bind_slots(qb, &elem) else {
                    aborted = true;
                    break;
                };
                let qenv = push(&e_env, slots);
                match self.eval(qp, &qenv, cx) {
                    Ok(Value::Bool(true)) => {}
                    Ok(Value::Bool(false)) => {
                        keep = false;
                        break;
                    }
                    // If `P` fails or is non-Boolean on any `e \in S`, fall back so we never
                    // raise an error on an element TLC's enumeration order would not reach.
                    Ok(_)
                    | Err(
                        Fault::Eval(_)
                        | Fault::Method(_)
                        | Fault::Sourced(_)
                        | Fault::Undefined(_)
                        | Fault::Module(_)
                        | Fault::Arithmetic(_, _)
                        | Fault::EmptySequence(_)
                        | Fault::Overflow(_)
                        | Fault::Assert(_),
                    ) => {
                        aborted = true;
                        break;
                    }
                    Err(u) => {
                        self.effects.set(was);
                        return Err(u);
                    }
                }
            }
            if aborted {
                break;
            }
            if keep {
                budget.push(&mut good, elem)?;
            }
        }
        self.effects.set(was);
        if aborted {
            return Ok(None);
        }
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

    /// The filter `{x \in S : P}` that `set` builds afresh at this use, written there or as
    /// the body of a definition of no arguments TLC does not keep (or has not yet listed),
    /// with the environment and context its body evaluates in
    pub(super) fn fresh_filter<'e>(
        &self,
        set: &'p Expr,
        env: &'e Env<'p>,
    ) -> Option<((&'p Bind, &'p Expr), Option<&'e Env<'p>>)> {
        match &set.kind {
            ExprKind::SetFilter(b, body) => Some(((b, body), Some(env))),
            ExprKind::Call(id, args) if args.is_empty() => {
                let op = &self.prog.hir.ops[*id];
                let cache = self.prog.cache(*id);
                match &op.body.kind {
                    ExprKind::SetFilter(b, body)
                        if op.params.is_empty() && cache.memo.borrow().value().is_none() =>
                    {
                        Some(((b, body), None))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// `x \in {y \in S : P}` for a filter built at this use. TLC keeps a filter of a set
    /// other than an enumeration or interval as a SetPredValue, whose `member` tests `x \in S`
    /// and then `P(x)` and lists nothing, so the interpreter does not list it either; an error
    /// in `P(x)` is one TLC wraps as the listing would not, which tier 0 declines
    pub(super) fn filter_member(
        &self,
        x: &Value,
        (b, body): (&'p Bind, &'p Expr),
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<bool> {
        // Nested filter or lazy set operation (e.g. `{B \in Break : IsSolution(B)}`): test
        // membership in the base recursively without eagerly materializing it.
        if self.fresh_filter(&b.set, env).is_some()
            || matches!(
                &b.set.kind,
                ExprKind::Builtin(
                    BuiltinId::SetMinus | BuiltinId::Intersect | BuiltinId::BigUnion,
                    _
                )
            )
        {
            if !self
                .member_of(x, &b.set, env, cx)
                .map_err(Fault::demote_module)?
            {
                return Ok(false);
            }
            let env2 = push(env, destructure_slots(b, x)?);
            let was = self.effects.get();
            if was == Effects::Run {
                self.effects
                    .set(Effects::Deferred(Deferral::FilterPredicate));
            }
            let holds = self.bool(body, &env2, cx);
            self.effects.set(was);
            return self.lazily(holds, "{x \\in S : P}'s P");
        }
        let set = self.eval(&b.set, env, cx)?;
        if value::is_reducible(&set) {
            let built = self.filter((b, body), set, env, cx, None)?;
            return value::member(x, &built, self.budget());
        }
        let budget = self.budget();
        // TLC's lazy sets wrap an error a member test raises in a FingerprintException
        if !value::member(x, &set, budget).map_err(Fault::demote_module)? {
            return Ok(false);
        }
        let env2 = push(env, destructure_slots(b, x)?);
        let was = self.effects.get();
        if was == Effects::Run {
            self.effects
                .set(Effects::Deferred(Deferral::FilterPredicate));
        }
        let holds = self.bool(body, &env2, cx);
        self.effects.set(was);
        self.lazily(holds, "{x \\in S : P}'s P")
    }

    /// Walks a lazy filter's set as TLC's enumerator does and keeps each entry whose
    /// predicate holds, repeats included; `into_vector` grows the `ValueVec` of
    /// `SetPredValue.toSetEnum`, which `-maxSetSize` bounds
    pub(super) fn filter_walk(&self, id: value::LazyFilterId, into_vector: bool) -> R<Vec<Value>> {
        let _g = self.enter()?;
        let entry = self.lazy_filters.borrow()[id.0 as usize].clone();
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
            )));
        }
        let members = Members::of(&entry.set, budget)?;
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

    /// The members of `members` that pass the filter `{b : body}`, onto `out`, under
    /// -maxSetSize where TLC lists the filter (`reducible`)
    fn filter_members(
        &self,
        (b, body): (&'p Bind, &'p Expr),
        members: &Members,
        reducible: bool,
        env: &Env<'p>,
        cx: &Ctx,
        out: &mut Vec<Value>,
    ) -> R<()> {
        let budget = self.budget();
        for i in 0..members.len() {
            budget.tick()?;
            let x = members.get(i, budget)?;
            // TLC binds a tuple bound to the member as it evaluates P on it; for non-reducible
            // sets `filter` captures any TlcError into `Lazy::FailedFilter`
            let env2 = push(env, destructure_slots(b, &x)?);
            if self.bool(body, &env2, cx)? {
                budget.push(out, x)?;
                if reducible {
                    budget.check_set_size(out.len() as u64)?;
                }
            }
        }
        Ok(())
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
/// global calls; `Machine::effects` stays set to `Deferred(FilterPredicate)` so any effect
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
