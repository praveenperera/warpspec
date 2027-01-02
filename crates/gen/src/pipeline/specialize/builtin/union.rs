//! UNION, `\cup`, `\cap` and `\`, and `@@`

use crate::pipeline::DeclineRule;
use std::cmp::Ordering;

use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::Entry;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, LocalSlot};
use warpspec_value::canon::{self, CanonValue, CheckError, Held, Node, OpError, ops};

use super::super::entries::Evaluated;
use super::super::env::{Bound, Env};
use super::super::sets::TupleWidth;
use super::super::value::{Demand, all_static, comparable};
use super::super::{R, Spec, St, is_set, members, sorts, unsupported};
use super::Listing;
use crate::pipeline::analysis::{Application, application};
use crate::pipeline::core_ir::{
    ArenaOp, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, SetOp, SetSource, Sort,
};
use crate::pipeline::types::DeclineReason;

/// What TLC does sorting members no one value holds together
enum Sorting {
    Passes,
    Fails,
    /// It compares a pair it fails on, or does not, as the sort goes
    Depends,
}

/// The most members whose every pair is compared to tell whether TLC can sort them
const SORTED_PAIRWISE: usize = 64;

/// The members of `v` where it is a set, in no order where TLC fails to sort them
fn listed(v: &CanonValue) -> Option<&[CanonValue]> {
    match v.node() {
        Node::Set(xs) | Node::Unsorted(xs) => Some(xs),
        Node::Bool(_)
        | Node::Int(_)
        | Node::Str(_)
        | Node::Model(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => None,
    }
}

impl<'a> Spec<'a> {
    /// In UNION `{f[x] : x \in S}`, a local `f == [x \in S |-> body]` needs no
    /// membership test against S. The two references must name the very same
    /// binding in the defining frame, even when its lazy set form is unknown.
    pub(super) fn union_operand(
        &mut self,
        a: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<CoreVal> {
        if let ExprKind::SetMap(map, binds) = &a.kind
            && let [bind] = binds.as_slice()
            && !bind.tuple
            && let ExprKind::Local(domain) = bind.set.kind
            && let ExprKind::App(f, keys) = &map.kind
            && let [key] = keys.as_slice()
            && matches!(key.kind, ExprKind::Local(LocalSlot { depth: 0, idx: 0 }))
            && let ExprKind::Local(LocalSlot { depth: 1, idx }) = f.kind
            && let Some(Bound::Let(def)) =
                env.as_ref().and_then(|frame| frame.slots.get(idx as usize))
            && def.params.is_empty()
            && !def.recursive
            && let ExprKind::FuncCons(params, body) = &def.body.kind
            && let [param] = params.as_slice()
            && !param.tuple
            && matches!(param.set.kind, ExprKind::Local(slot) if slot == domain)
            && !self.facts.effects.at(def.body.id()).any()
            && self.form(st, &bind.set, env).reduces().is_none()
        {
            let id = Some(a.id());
            let sets = self.bind_sets(binds, env, st, Demand::Sorted, id)?;
            let charge = self.contexts_charge(st, binds, &sets, env, id)?;
            self.materialization(charge, false, id)?;
            return self.collect_set(
                (Collect::Map, TupleWidth::Exact),
                (params, sets),
                body,
                env,
                st,
                id,
            );
        }
        self.value_by(a, env, st, d)
    }

    /// `UNION sets`, which lists every member of each set in `sets`
    pub(in crate::pipeline::specialize) fn union_of(
        &mut self,
        sets: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let inner = super::unlabeled(sets);
        let parts = if let ExprKind::SetEnum(xs) = &inner.kind {
            xs.as_slice()
        } else {
            std::slice::from_ref(sets)
        };
        // a union made at once tests each member against those before it
        let mut kept = d.is_evaluated() && !self.union_walk(sets, env, st).reducible();
        if d.is_evaluated() && matches!(inner.kind, ExprKind::SetEnum(_)) {
            for x in parts {
                kept = kept || self.never_at_once(x, env, st)?;
            }
        }
        if kept {
            // TLC puts the sets of a literal together as they are, sorting them only later
            for x in parts {
                self.value_by(x, env, st, Demand::Evaluated)?;
            }
            return self.discarded_set(id).map(Evaluated::from);
        }
        let v = if d.tests_empty()
            && let ExprKind::SetEnum(xs) = &inner.kind
        {
            let vs = self.listed_sets(xs, env, st)?;
            if let Some(all) = self.union_in_order(&vs, (sets, env, st), d, id)? {
                return Ok(all);
            }
            self.set_of_sets(xs, vs, env, st, Some(inner.id()))?
        } else {
            self.union_operand(sets, env, st, d.of_operand())?
        };
        self.big_union(v, sets, env, st, d, id)
    }

    /// The union of `vs`, where the model tells the order TLC sorts them in. TLC sorts sets of
    /// different sizes whatever their members, which no one set of them can show
    fn union_in_order(
        &mut self,
        vs: &[CoreVal],
        (sets, env, st): (&'a Expr, &Env<'a>, &St),
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Option<Evaluated>> {
        let Some(vs) = all_static(vs) else {
            return Ok(None);
        };
        if vs.iter().any(|v| members(v).is_none()) {
            return Ok(None);
        }
        let Some(order) = self.set_order(&vs, id)? else {
            return Ok(None);
        };
        let parts: Vec<CanonValue> = order.iter().map(|same| vs[same[0]].clone()).collect();
        let walk = self.union_walk(sets, env, st);
        let sizes: Vec<u64> = (parts.iter())
            .filter_map(|part| members(part).map(|xs| xs.len() as u64))
            .collect();
        let charge = walk.charge_each(&sizes);
        let listed = self.charge_union(walk, charge, id)?;
        let mut all = Vec::new();
        for part in &parts {
            all.extend_from_slice(self.set_members(part, id)?);
        }
        if d.sorts() {
            self.sorted_together(&all, id)?;
        }
        let all = self.op(self.tree.set(all), id).map(CoreVal::Static)?;
        let reducible = walk.reducible();
        let listed = listed.filter(|_| reducible);
        Ok(Some(Evaluated::bounded(all, listed).reducible(reducible)))
    }

    /// TLC's error for members it cannot sort. Sorting compares each two that end up next to each
    /// other, so it fails in whatever order it goes where no order has TLC compare every such
    /// pair. Members it may or may not sort, as it goes, are declined
    pub(in crate::pipeline::specialize) fn sorted_together(
        &mut self,
        members: &[CanonValue],
        id: Option<ExprId>,
    ) -> R<()> {
        let fails = |s: &mut Self| {
            s.fail(
                FaultCause::EvalError,
                "Attempted to sort a set of values of different kinds".into(),
                id,
            )
        };
        // only model values compare with every kind, and they all come first
        let mut kinds = members.iter().filter_map(sorts::kind_of_value);
        let first = kinds.next();
        if kinds.any(|kind| Some(kind) != first) {
            return fails(self);
        }
        match self.tree.set(members.to_vec()) {
            Ok(set) if !matches!(set.node(), Node::Unsorted(_)) => return Ok(()),
            Ok(_) | Err(OpError::Decline(_) | OpError::Tlc(_)) => {}
            Err(e @ OpError::Stop(_)) => return self.op(Err(e), id),
        }
        match self.sorting(members) {
            Sorting::Passes => Ok(()),
            Sorting::Fails => fails(self),
            Sorting::Depends => unsupported(
                DeclineRule::IncomparableOperands,
                "sorting members of which TLC compares some pairs only",
            ),
        }
    }

    /// What sorting `members` does. An order in which TLC compares every two neighbours is the
    /// only one the pairs it compares allow
    fn sorting(&self, members: &[CanonValue]) -> Sorting {
        if members.len() > SORTED_PAIRWISE {
            return Sorting::Depends;
        }
        let told = self.told();
        let mut each = true;
        let mut before = vec![vec![]; members.len()];
        for (i, x) in members.iter().enumerate() {
            for (j, y) in members.iter().enumerate().skip(i + 1) {
                match (canon::cmp(&told, x, y), canon::cmp(&told, y, x)) {
                    (Ok(Ordering::Less), Ok(Ordering::Greater)) => before[j].push(i),
                    (Ok(Ordering::Greater), Ok(Ordering::Less)) => before[i].push(j),
                    (Err(CheckError::Tlc(_)), Err(CheckError::Tlc(_))) => each = false,
                    // a pair told apart by which of the two TLC asks, or not at all
                    (Ok(_) | Err(_), Ok(_) | Err(_)) => return Sorting::Depends,
                }
            }
        }
        if each {
            return Sorting::Passes;
        }
        let mut left: Vec<usize> = (0..members.len()).collect();
        while !left.is_empty() {
            let free = |i: &usize| before[*i].iter().all(|j| !left.contains(j));
            let mut next = left.iter().copied().filter(free);
            match (next.next(), next.next()) {
                (Some(_), Some(_)) => return Sorting::Fails,
                (Some(only), None) => left.retain(|i| *i != only),
                (None, _) => return Sorting::Depends,
            }
        }
        Sorting::Depends
    }

    /// The values of `xs`, sets TLC lists whole once it has evaluated them all
    pub(in crate::pipeline::specialize) fn listed_sets(
        &mut self,
        xs: &'a [Expr],
        env: &Env<'a>,
        st: &St,
    ) -> R<Vec<CoreVal>> {
        let mut vs = Vec::with_capacity(xs.len());
        for (i, x) in xs.iter().enumerate() {
            let later_can_preempt = xs[i + 1..]
                .iter()
                .any(|y| self.facts.effects.at(y.id()).any() || self.may_raise_non_eval(y, st, 16));
            let elem_d = match later_can_preempt {
                true => Demand::Value,
                false => Demand::Normalized,
            };
            vs.push(self.value_by(x, env, st, elem_d)?);
        }
        Ok(vs)
    }

    /// The set of `vs`, the values of `xs`, as TLC makes it where it compares them
    pub(in crate::pipeline::specialize) fn set_of_sets(
        &mut self,
        xs: &'a [Expr],
        vs: Vec<CoreVal>,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.members_compared(st, xs, &vs, env, id)?;
        self.make_set(vs, id)
    }

    /// A lazy UNION can repeat both entire component sets and members within each one.
    pub(super) fn big_union(
        &mut self,
        v: CoreVal,
        sets: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let member = sorts::elem(&sorts::elem(&sorts::of(&v)));
        if comparable(&member, &member, self.types) {
            return self.flattened(v, sets, env, st, d, id);
        }
        // TLC lists a union at once only where it lists each of the sets
        let held = Held {
            intervals: !self.union_walk(sets, env, st).reducible(),
            ..self.held(st, sets, env)
        };
        self.holding_all([held], |s| s.flattened(v, sets, env, st, d, id))
    }

    fn flattened(
        &mut self,
        v: CoreVal,
        sets: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let walk = self.union_walk(sets, env, st);
        let (value, listed) = match v {
            CoreVal::Static(s) => {
                // a part that is no set is listed by nothing, so it has no members to charge
                let parts = listed(&s).unwrap_or_default();
                let sizes: Vec<u64> = (parts.iter())
                    .filter_map(|part| listed(part).map(|xs| xs.len() as u64))
                    .collect();
                // TLC keeps a UNION lazily where a member is no set
                let all_sets = is_set(&s) && sizes.len() == parts.len();
                let raising = match all_sets || d.tests_empty() {
                    true => self.raising,
                    false => self.raising.entry(),
                };
                let charge = walk.charge_each(&sizes);
                let listed = self.charge_union(walk, charge, id)?;
                let r = ops::big_union::<_, OpError>(&self.told(), &s);
                let all = self.raising(raising, |s| s.op(r, id))?;
                (CoreVal::Static(all), listed)
            }
            v @ CoreVal::Dynamic(_, Sort::Set(_))
                if matches!(sorts::elem(&sorts::of(&v)), Sort::Set(_)) =>
            {
                let shape = self.shape(&v);
                let member = self.shapes.elem(shape);
                let charge = (self.capacity(shape))
                    .zip(self.capacity(member))
                    .and_then(|(n, m)| walk.charge(u64::from(n), u64::from(m)));
                let listed = self.charge_union(walk, charge, id)?;
                let sort = sorts::elem(&sorts::of(&v));
                (self.produce(SetSource::Flatten(v), sort, id)?, listed)
            }
            v @ CoreVal::Dynamic(_, Sort::Dynamic) => {
                let outer = self.listed_most(&v, id)?;
                let shape = self.shape(&v);
                let member = self.shapes.elem(shape);
                let fails = d.tests_empty()
                    || (self.holds_sets(shape) == Some(true)
                        && self.holds_sets(member) == Some(true));
                let all = match fails {
                    true => self.on_arena(ArenaOp::Flatten, [v], id)?,
                    false => self.on_arena_or_trap(ArenaOp::Flatten, [v], id)?,
                };
                let each = self.listed_most(&all, id)?;
                let charge = outer.zip(each).and_then(|(n, m)| walk.charge(n, m));
                let listed = self.charge_union(walk, charge, id)?;
                (all, listed)
            }
            CoreVal::Dynamic(
                _,
                Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. },
            ) if d.tests_empty() => {
                return self.fail(
                    FaultCause::EvalError,
                    "Attempted to enumerate UNION of a non-set".into(),
                    id,
                );
            }
            CoreVal::Dynamic(..) => {
                return unsupported(
                    DeclineRule::OperandSort,
                    "UNION of a value other than a set of sets",
                );
            }
        };
        let reducible = walk.reducible();
        Ok(Evaluated::bounded(value, listed.filter(|_| reducible)).reducible(reducible))
    }

    /// `f @@ g`, whose keys TLC lists into a growing vector: each of `f`, then each `f` lacks.
    /// Where the two together may pass `-maxSetSize`, TLC may reach that before it compares
    /// keys that fail
    pub(super) fn merge(
        &mut self,
        args: &'a [Expr],
        [f, g]: [CoreVal; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.holding(args, env, st, |s| s.merge_values(args, [f, g], id))
    }

    fn merge_values(
        &mut self,
        args: &'a [Expr],
        [f, g]: [CoreVal; 2],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        for v in [&f, &g] {
            self.refuse_set(v, "Expected two functions to merge".into(), id)?;
        }
        let limit = self.vector_limit();
        if let (CoreVal::Static(left), CoreVal::Static(right)) = (&f, &g) {
            let size = |v: &CanonValue| {
                let keys = ops::domain::<_, OpError>(self.tree, v).ok()?;
                members(&keys).map(|xs| xs.len() as u64)
            };
            let most = size(left).zip(size(right)).map(|(n, m)| n + m);
            if most.is_some_and(|n| n > limit) {
                let merged = ops::merge_fcn::<_, OpError>(&self.told(), left, right).ok();
                let entries = merged.as_ref().and_then(size);
                if entries.is_none_or(|n| n > limit) {
                    return Err(DeclineReason::UnboundedSet {
                        expr: id,
                        entries,
                        limit,
                    }
                    .into());
                }
            }
            return self.folded(&[f, g], "a merge of functions", id, |s, v| {
                ops::merge_fcn::<_, OpError>(&s.told(), &v[0], &v[1])
            });
        }
        let Some(entries) = self.merged_most(args, [&f, &g], id)? else {
            return match self.packed_merge([&f, &g], id)? {
                Some(merged) => Ok(merged),
                None => self.on_arena(ArenaOp::Merge, [f, g], id),
            };
        };
        let max = self.int(usize::try_from(limit).unwrap_or(usize::MAX))?;
        let fits = self.compare(CoreBinOp::Le, entries, max, id)?;
        self.cond(
            fits,
            |s| s.on_arena(ArenaOp::Merge, [f.clone(), g.clone()], id),
            |s| {
                let merged = s.on_arena_or_trap(ArenaOp::Merge, [f.clone(), g.clone()], id)?;
                let keys = s.domain(merged.clone(), id)?;
                s.check_keys(&keys, id)?;
                Ok(merged)
            },
        )
    }

    /// The keys of `f` and of `g` counted together, none where that is certainly within
    /// `-maxSetSize`
    fn merged_most(
        &mut self,
        args: &'a [Expr],
        operands: [&CoreVal; 2],
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let limit = self.vector_limit();
        let written: Vec<_> = args.iter().map(|e| self.written_keys(e)).collect();
        if limit > i32::MAX as u64
            || written
                .iter()
                .copied()
                .sum::<Option<u64>>()
                .is_some_and(|n| n <= limit)
        {
            return Ok(None);
        }
        let mut most = Some(0u64);
        let mut entries = self.int(0)?;
        for (written, v) in written.into_iter().zip(operands) {
            let (n, count) = match written {
                Some(n) => (Some(n), self.int(usize::try_from(n).unwrap_or(usize::MAX))?),
                None => {
                    let keys = match sorts::of(v) {
                        Sort::Dynamic => self.on_arena(ArenaOp::ModuleDomain, [v.clone()], id)?,
                        sort if sort.is_function() => self.domain(v.clone(), id)?,
                        // the merge itself raises TLC's error
                        Sort::Bottom
                        | Sort::Bool
                        | Sort::Int
                        | Sort::Str
                        | Sort::Model
                        | Sort::Symbol
                        | Sort::Set(_)
                        | Sort::Seq(_)
                        | Sort::Tuple(_)
                        | Sort::Record(_)
                        | Sort::Variants(_)
                        | Sort::Function { .. } => return Ok(None),
                    };
                    (self.most(&keys).map(u64::from), self.set_count(&keys, id)?)
                }
            };
            most = most.zip(n).and_then(|(m, n)| m.checked_add(n));
            entries = self.arith(CoreBinOp::Add, entries, count, id)?;
        }
        Ok(most.is_none_or(|n| n > limit).then_some(entries))
    }

    /// The most keys `e` has as a chain of `:>` and `@@`
    fn written_keys(&self, e: &'a Expr) -> Option<u64> {
        match application(self.input, e, Entry::Value) {
            Ok(Application::Builtin(BuiltinId::ColonGt, [_, _])) => Some(1),
            Ok(Application::Builtin(BuiltinId::AtAt, [l, r])) => {
                self.written_keys(l)?.checked_add(self.written_keys(r)?)
            }
            _ => None,
        }
    }

    pub(in crate::pipeline::specialize) fn is_empty_set(
        &mut self,
        v: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match v {
            CoreVal::Static(c) => Ok(self.bool(matches!(c.node(), Node::Set(xs) if xs.is_empty()))),
            CoreVal::Dynamic(_, Sort::Set(_)) => {
                let n = self.bind(CoreExpr::Unary(CoreUnOp::Card, v.clone()), Sort::Int);
                let zero = CoreVal::Static(self.tree.int(0));
                self.eq(n, zero, id)
            }
            CoreVal::Dynamic(_, Sort::Dynamic) if self.has_arena() => {
                let empty = CoreVal::Static(self.op(self.tree.set(Vec::new()), id)?);
                self.on_arena(ArenaOp::IsEmptySet, [v.clone(), empty], id)
            }
            CoreVal::Dynamic(..) => Ok(self.bool(false)),
        }
    }

    pub(in crate::pipeline::specialize) fn set_op(
        &mut self,
        op: SetOp,
        a: CoreVal,
        b: CoreVal,
        reduces: [bool; 2],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.combined(op, [a, b], reduces, Listing::Counted, id)
    }

    pub(in crate::pipeline::specialize) fn canonical_set_op(
        &mut self,
        op: SetOp,
        a: CoreVal,
        b: CoreVal,
        reduces: [bool; 2],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.combined(op, [a, b], reduces, Listing::Settled, id)
    }

    /// Stops a run whose operands have more members than TLC may list
    fn count_operands(
        &mut self,
        op: SetOp,
        [a, b]: [&CoreVal; 2],
        reduces: [bool; 2],
        listing: Listing,
        id: Option<ExprId>,
    ) -> R<()> {
        match listing {
            Listing::Settled => return Ok(()),
            Listing::Counted => {}
        }
        let (n, m) = (self.listed_most(a, id)?, self.listed_most(b, id)?);
        self.charge_operands(op, [(n, reduces[0]), (m, reduces[1])], id)
    }

    pub(super) fn combined(
        &mut self,
        op: SetOp,
        [a, b]: [CoreVal; 2],
        reduces: [bool; 2],
        listing: Listing,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        // TLC's Reducible (SetEnumValue / IntervalValue) cup/cap/diff short-circuit on empty
        // sets without inspecting the other operand (`{} \cup 3 = 3`, `3 \cup {} = 3`,
        // `{} \cap 3 = {}`, `3 \cap {} = {}`, `{} \ 3 = {}`; `3 \ {}` still fails with TLC's
        // core error). Lazy empty sets (`[{1} -> {}]`, `{} \X {1}`, `[a : {}]`, ...) do not
        // short-circuit, so only take the empty-set shortcut when the empty side is proven
        // Reducible (`SetClass::reduces() == Some(true)`).
        let is_static_empty = |v: &CoreVal| matches!(v, CoreVal::Static(c) if matches!(c.node(), Node::Set(xs) if xs.is_empty()));
        let static_a_empty = reduces[0] && is_static_empty(&a);
        let static_b_empty = reduces[1] && is_static_empty(&b);
        match op {
            SetOp::Union if static_a_empty => return Ok(b),
            SetOp::Union if static_b_empty => return Ok(a),
            SetOp::Intersect if static_a_empty => return Ok(a),
            SetOp::Intersect if static_b_empty => return Ok(b),
            SetOp::Difference if static_a_empty => return Ok(a),
            SetOp::Union | SetOp::Intersect | SetOp::Difference => {}
        }
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            self.count_operands(op, [&a, &b], reduces, listing, id)?;
            let r = match op {
                SetOp::Union => ops::union::<_, OpError>(&self.told(), x, y),
                SetOp::Intersect => ops::intersect::<_, OpError>(&self.told(), x, y),
                SetOp::Difference => ops::diff::<_, OpError>(&self.told(), x, y),
            };
            return self.op(r, id).map(CoreVal::Static);
        }
        let (sa, sb) = (sorts::of(&a), sorts::of(&b));
        let sort = sorts::join(&sa, &sb);
        let sets = [&sa, &sb].map(|s| matches!(s, Sort::Set(_) | Sort::Dynamic));
        if self.has_arena()
            && (sets != [true, true]
                || !comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types))
        {
            let empty = CoreVal::Static(self.op(self.tree.set(Vec::new()), id)?);
            let combine = |s: &mut Self| {
                s.count_operands(op, [&a, &b], reduces, listing, id)?;
                s.on_arena(ArenaOp::Combine(op), [a.clone(), b.clone()], id)
            };
            let a_empty = match reduces[0] {
                true => self.is_empty_set(&a, id)?,
                false => self.bool(false),
            };
            return match op {
                SetOp::Union => self.cond(
                    a_empty,
                    |_| Ok(b.clone()),
                    |s| {
                        let b_empty = match reduces[1] {
                            true => s.is_empty_set(&b, id)?,
                            false => s.bool(false),
                        };
                        s.cond(b_empty, |_| Ok(a.clone()), combine)
                    },
                ),
                SetOp::Intersect => self.cond(
                    a_empty,
                    |_| Ok(empty.clone()),
                    |s| {
                        let b_empty = match reduces[1] {
                            true => s.is_empty_set(&b, id)?,
                            false => s.bool(false),
                        };
                        s.cond(b_empty, |_| Ok(empty.clone()), combine)
                    },
                ),
                SetOp::Difference => self.cond(a_empty, |_| Ok(empty.clone()), combine),
            };
        }
        if !matches!(sa, Sort::Set(_))
            || !matches!(sb, Sort::Set(_))
            || !super::super::value::comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types)
        {
            return super::super::value::mixed(
                id,
                format!(
                    "a set operation on {sa:?} and {sb:?} whose members TLC may compare by receiver"
                ),
            );
        }
        self.count_operands(op, [&a, &b], reduces, listing, id)?;
        self.produce(SetSource::Combine(op, a, b), sort, id)
    }
}
