//! UNION, `\cup`, `\cap` and `\`, and `@@`

use warpspec_sema::evaluation::Entry;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, LocalSlot};
use warpspec_value::canon::{CanonValue, Held, Node, OpError, OpFault, ops};

use super::super::entries::Evaluated;
use super::super::env::{Bound, Env};
use super::super::sets::TupleWidth;
use super::super::value::comparable;
use super::super::{R, Spec, St, members, sorts, unsupported};
use super::Listing;
use crate::pipeline::analysis::{Application, application};
use crate::pipeline::core_ir::{
    ArenaOp, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, SetOp, SetSource, Sort,
};
use crate::pipeline::types::DeclineReason;

impl<'a> Spec<'a> {
    /// In UNION `{f[x] : x \in S}`, a local `f == [x \in S |-> body]` needs no
    /// membership test against S. The two references must name the very same
    /// binding in the defining frame, even when its lazy set form is unknown.
    pub(super) fn union_operand(&mut self, a: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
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
            let sets = self.bind_sets(binds, env, st, id)?;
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
        self.value(a, env, st)
    }

    /// `UNION sets`, which lists every member of each set in `sets`
    pub(in crate::pipeline::specialize) fn union_of(
        &mut self,
        sets: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let v = self.union_operand(sets, env, st)?;
        self.big_union(v, sets, env, st, id)
    }

    /// A lazy UNION can repeat both entire component sets and members within each one.
    pub(super) fn big_union(
        &mut self,
        v: CoreVal,
        sets: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let member = sorts::elem(&sorts::elem(&sorts::of(&v)));
        if comparable(&member, &member, self.types) {
            return self.flattened(v, sets, env, st, id);
        }
        // TLC lists a union at once only where it lists each of the sets, and keeps any other as
        // written, whatever its sets hold
        let listed = self.union_walk(sets, env, st).reducible();
        let held = Held {
            intervals: !listed,
            ..self.held(st, sets, env)
        };
        let raising = match listed || self.always_sorted(&v) {
            true => self.raising,
            false => self.described_raising(),
        };
        self.raising(raising, |s| {
            s.holding_all([held], |s| s.flattened(v, sets, env, st, id))
        })
    }

    fn flattened(
        &mut self,
        v: CoreVal,
        sets: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let walk = self.union_walk(sets, env, st);
        let (value, listed) = match v {
            CoreVal::Static(s) => {
                let sizes = match s.node() {
                    Node::Set(parts) | Node::Unsorted(parts) => parts
                        .iter()
                        .map(|part| match part.node() {
                            Node::Set(xs) | Node::Unsorted(xs) => Some(xs.len() as u64),
                            Node::Unlisted(_)
                            | Node::Bool(_)
                            | Node::Int(_)
                            | Node::Str(_)
                            | Node::Model(_)
                            | Node::Seq(_)
                            | Node::Rec(_)
                            | Node::Fun(_) => None,
                        })
                        .collect::<Option<Vec<_>>>(),
                    Node::Unlisted(_)
                    | Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Model(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => None,
                };
                let charge = sizes.and_then(|sizes| walk.charge_each(&sizes));
                let listed = self.charge_union(walk, charge, id)?;
                let r = ops::big_union::<_, OpError>(&self.told(), &s);
                (CoreVal::Static(self.op(r, id)?), listed)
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
                let all = self.on_arena(ArenaOp::Flatten, [v], id)?;
                let each = self.listed_most(&all, id)?;
                let charge = outer.zip(each).and_then(|(n, m)| walk.charge(n, m));
                let listed = self.charge_union(walk, charge, id)?;
                (all, listed)
            }
            CoreVal::Dynamic(..) => {
                return unsupported("UNION of a value other than a set of sets");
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
            return self.merge_whole([f, g], id);
        };
        let max = self.int(usize::try_from(limit).unwrap_or(usize::MAX))?;
        let fits = self.compare(CoreBinOp::Le, entries, max, id)?;
        self.cond(
            fits,
            |s| s.merge_whole([f.clone(), g.clone()], id),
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
        // TLC keeps an operation on a set it has not listed as written, and may never list it
        let raising = match reduces {
            [true, true] => self.raising,
            [false, _] | [_, false] => self.raising.entry(),
        };
        self.raising(raising, |s| {
            s.combined(op, [a, b], reduces, Listing::Counted, id)
        })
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
            if op == SetOp::Union
                && reduces != [true, true]
                && matches!(r, Err(OpError::Tlc(OpFault::KindClash { .. })))
                && let (Some(xs), Some(ys)) = (members(x), members(y))
                && let Ok(set) = self.tree.set(xs.iter().chain(&ys).cloned().collect())
            {
                self.written_union = true;
                return Ok(CoreVal::Static(set));
            }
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
