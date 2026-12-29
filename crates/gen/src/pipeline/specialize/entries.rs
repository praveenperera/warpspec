//! TLC's growing vectors see a receiver's entries, not its normalized cardinality.
//! Keep those facts with the evaluated value, including through local caches and joins.

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId};
use warpspec_value::canon::{Node, OpError, ops};
use warpspec_value::entries::{self, Allocation};

use super::env::Env;
use super::sets::SetVal;
use super::value::{Demand, all_static, comparable};
use super::{R, Spec, St, sorts, static_bool, static_int};
use crate::pipeline::core_ir::{CoreBinOp, CoreVal, SetOp, Sort};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// The canonical value and what a Reducible operation can copy before normalization.
#[derive(Clone)]
pub(super) struct Evaluated {
    pub value: CoreVal,
    pub raw: RawEntries,
}

#[derive(Clone)]
pub(super) enum RawEntries {
    Distinct,
    /// Membership may retain only some of these copies.
    Listed(std::rc::Rc<[CoreVal]>),
    Exact(CoreVal),
    /// An upper bound, not evidence that any particular entry survives.
    Bounded(u64),
    Unknown,
}

impl From<CoreVal> for Evaluated {
    fn from(value: CoreVal) -> Self {
        Self {
            value,
            raw: RawEntries::Unknown,
        }
    }
}

impl Evaluated {
    pub(super) fn bounded(value: CoreVal, bound: Option<u64>) -> Self {
        Self {
            value,
            raw: bound.map_or(RawEntries::Unknown, RawEntries::Bounded),
        }
    }

    fn exact(&self, spec: &mut Spec, id: Option<ExprId>) -> R<Option<CoreVal>> {
        match &self.raw {
            RawEntries::Distinct => spec.set_count(&self.value, id).map(Some),
            RawEntries::Listed(items) => spec.int(items.len()).map(Some),
            RawEntries::Exact(n) => Ok(Some(n.clone())),
            RawEntries::Bounded(_) | RawEntries::Unknown => Ok(None),
        }
    }

    fn upper(&self, spec: &mut Spec) -> Option<u64> {
        match &self.raw {
            RawEntries::Distinct => spec.most(&self.value).map(u64::from),
            RawEntries::Listed(items) => Some(items.len() as u64),
            RawEntries::Exact(v) => static_int(v).and_then(|n| u64::try_from(n).ok()),
            RawEntries::Bounded(n) => Some(*n),
            RawEntries::Unknown => None,
        }
    }
}

fn empty_set(v: &CoreVal) -> bool {
    matches!(v, CoreVal::Static(c) if matches!(c.node(), Node::Set(xs) if xs.is_empty()))
}

#[derive(Debug, PartialEq, Eq)]
enum CopyError<E> {
    Membership(E),
    Growth,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Target {
    Receiver,
    Other,
}

#[derive(Debug, PartialEq, Eq)]
enum Copies {
    Other,
    Built,
}

/// The receiver still has its original order. Only the other side of a
/// nonempty union is enumerated in normalized order.
fn copy_entries<T, E>(
    op: SetOp,
    receiver: &[T],
    other_members: &[T],
    bound: u64,
    mut member: impl FnMut(&T, Target) -> Result<bool, E>,
    mut emit: impl FnMut(&T),
) -> Result<Copies, CopyError<E>> {
    let mut vector = Allocation::Growing.start();
    let mut append = |item: &T| {
        vector = vector.append(bound).ok_or(CopyError::Growth)?;
        emit(item);
        Ok(())
    };
    let (inputs, target, keep_members) = match op {
        SetOp::Union if receiver.is_empty() => return Ok(Copies::Other),
        SetOp::Union => {
            entries::map(receiver, Ok, &mut append)?;
            (other_members, Target::Receiver, false)
        }
        SetOp::Intersect => (receiver, Target::Other, true),
        SetOp::Difference => (receiver, Target::Other, false),
    };
    entries::filter(
        inputs,
        |x| {
            let present = member(x, target).map_err(CopyError::Membership)?;
            Ok(present == keep_members)
        },
        append,
    )?;
    Ok(Copies::Built)
}

impl<'a> Spec<'a> {
    pub(super) fn check_listed(&mut self, n: u64, id: Option<ExprId>) -> R<()> {
        if n <= self.vector_limit() {
            return Ok(());
        }
        self.check_set_size(self.bool(false), id)
    }

    fn set_size_error(&self) -> String {
        format!(
            "Attempted to construct a set with too many elements (>{}).",
            self.input.config.max_set_size
        )
    }

    pub(super) fn check_set_size(&mut self, fits: CoreVal, id: Option<ExprId>) -> R<()> {
        self.check(fits, FaultCause::EvalError, self.set_size_error(), id)
    }

    pub(super) fn conditional_value(
        &mut self,
        cond: CoreVal,
        yes: impl FnOnce(&mut Self) -> R<Evaluated>,
        no: impl FnOnce(&mut Self) -> R<Evaluated>,
    ) -> R<Evaluated> {
        match static_bool(&cond) {
            Some(true) => return yes(self),
            Some(false) => return no(self),
            None => {}
        }
        // Only constants can leave an arm without their own join temporary.
        let outside = |s: &Self, v: Evaluated| -> R<_> {
            let raw = match v.raw {
                RawEntries::Listed(items) => RawEntries::Exact(s.int(items.len())?),
                RawEntries::Exact(CoreVal::Dynamic(..)) => RawEntries::Unknown,
                other => other,
            };
            Ok((v.value, raw))
        };
        let (mut a, mut b) = (RawEntries::Unknown, RawEntries::Unknown);
        let value = self.cond(
            cond.clone(),
            |s| {
                let x = yes(s)?;
                let (v, raw) = outside(s, x)?;
                a = raw;
                Ok(v)
            },
            |s| {
                let x = no(s)?;
                let (v, raw) = outside(s, x)?;
                b = raw;
                Ok(v)
            },
        )?;
        let raw = match (a, b) {
            (RawEntries::Distinct, RawEntries::Distinct) => RawEntries::Distinct,
            (RawEntries::Exact(x), RawEntries::Exact(y)) => {
                RawEntries::Exact(self.select(cond, x, y)?)
            }
            (RawEntries::Bounded(x), RawEntries::Bounded(y)) => RawEntries::Bounded(x.max(y)),
            _ => RawEntries::Unknown,
        };
        Ok(Evaluated { value, raw })
    }

    pub(super) fn bound_key(
        &mut self,
        key: Evaluated,
        expr: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> Evaluated {
        if !matches!(sorts::of(&key.value), Sort::Set(_)) {
            return key;
        }
        // Domain membership can normalize a set key before its body runs.
        let key = self.with_entry_facts(key, expr, env, st);
        let bound = key.upper(self);
        Evaluated::bounded(key.value, bound)
    }

    fn operand(&mut self, expr: &'a Expr, env: &Env<'a>, st: &St) -> R<Evaluated> {
        let v = self.evaluated(expr, env, st, Demand::Value)?;
        Ok(self.with_entry_facts(v, expr, env, st))
    }

    fn with_entry_facts(
        &self,
        mut v: Evaluated,
        expr: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> Evaluated {
        if matches!(v.raw, RawEntries::Unknown)
            && self.form_scope(st).unique_entries(self.input, expr, env)
        {
            v.raw = RawEntries::Distinct;
        }
        v
    }

    pub(super) fn combine_sets(
        &mut self,
        op: BuiltinId,
        [left, right]: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let op = match op {
            BuiltinId::Union => SetOp::Union,
            BuiltinId::Intersect => SetOp::Intersect,
            BuiltinId::SetMinus => SetOp::Difference,
            _ => unreachable!("not a set combination"),
        };
        let ca = self.form(st, left, env).reduces();
        let cb = self.form(st, right, env).reduces();
        let reduces = [ca, cb].map(|c| c == Some(true));
        if op != SetOp::Union && reduces[0] && !reduces[1] {
            let a = self.operand(left, env, st)?;
            let target = self.set_val(right, env, st)?;
            return self.narrow_receiver(a, target, (left, env, st), op, id);
        }
        if op == SetOp::Intersect && !reduces[0] && reduces[1] {
            let target = self.set_val(left, env, st)?;
            let b = self.operand(right, env, st)?;
            if ca.is_none() {
                // Either operand may supply the surviving copies.
                self.require_distinct(left, env, st, id)?;
                self.require_distinct(right, env, st, id)?;
            }
            return self.narrow_receiver(b, target, (right, env, st), op, id);
        }
        let a = self.operand(left, env, st)?;
        let b = self.operand(right, env, st)?;
        let known = self.computed_val(st, left, env, &a.value)
            && self.computed_val(st, right, env, &b.value);
        let (sa, sb) = (sorts::of(&a.value), sorts::of(&b.value));
        self.compared(&sa, &sb, id, |_| !known)?;
        if op == SetOp::Union && reduces[0] && empty_set(&a.value) {
            return Ok(b);
        }
        if op == SetOp::Intersect && ca != Some(true) && cb.is_none() {
            self.require_distinct(right, env, st, id)?;
            let bound = self.most(&b.value).map(u64::from);
            if bound.is_none_or(|n| n > self.vector_limit()) {
                self.lists(bound, id)?;
            }
        }
        let possible = ca != Some(false) && (op != SetOp::Union || cb != Some(false));
        if !possible || !matches!(sa, Sort::Set(_) | Sort::Dynamic) {
            return self
                .order_free(known, id, |s| s.set_op(op, a.value, b.value, reduces, id))
                .map(Evaluated::from);
        }

        let most = match op {
            SetOp::Union => a
                .upper(self)
                .zip(self.most(&b.value))
                .and_then(|(n, m)| n.checked_add(u64::from(m))),
            SetOp::Intersect | SetOp::Difference => a.upper(self),
        };
        let needs_count = most.is_none_or(|n| n > self.vector_limit());
        let eager = reduces == [true, true];
        if !eager
            && needs_count
            && op == SetOp::Union
            && reduces[0]
            && self.form_scope(st).empty_reduces(self.input, right, env)
        {
            let empty = self.is_empty_set(&b.value, id)?;
            self.trap_unless(
                empty,
                TrapReason::SetCharge,
                "a union whose right operand may be lazy",
                id,
            )?;
            self.check_receiver(&a, id)?;
            return Ok(a);
        }
        let countable = eager
            && !matches!(a.raw, RawEntries::Bounded(_) | RawEntries::Unknown)
            && !matches!(b.raw, RawEntries::Bounded(_))
            && matches!((&sa, &sb), (Sort::Set(_), Sort::Set(_)))
            && (empty_set(&b.value)
                || comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types));
        if !countable {
            let bound = if op == SetOp::Union && !matches!(a.value, CoreVal::Static(_)) {
                most.zip(b.upper(self)).map(|(n, m)| n.max(m))
            } else {
                most
            };
            let value =
                self.order_free(known, id, |s| s.set_op(op, a.value, b.value, reduces, id))?;
            if needs_count {
                self.lists(most, id)?;
            }
            return Ok(Evaluated::bounded(value, bound));
        }

        if needs_count
            && let (RawEntries::Listed(items), RawEntries::Listed(_)) = (&a.raw, &b.raw)
            && let (CoreVal::Static(left), CoreVal::Static(right)) = (&a.value, &b.value)
            && let Node::Set(members) = right.node()
            && let Some(receiver) = all_static(items)
        {
            let mut out = Vec::with_capacity(receiver.len());
            match copy_entries(
                op,
                &receiver,
                members,
                self.input.config.max_set_size,
                |x, target| {
                    ops::mem::<_, OpError>(
                        self.tree,
                        x,
                        match target {
                            Target::Receiver => left,
                            Target::Other => right,
                        },
                    )
                },
                |x| out.push(x.clone()),
            ) {
                Ok(Copies::Other) => return Ok(b),
                Ok(Copies::Built) => {
                    let raw = if out.is_empty() {
                        RawEntries::Distinct
                    } else {
                        RawEntries::Exact(self.int(out.len())?)
                    };
                    let value = self.op(self.tree.set(out), id)?;
                    return Ok(Evaluated {
                        value: CoreVal::Static(value),
                        raw,
                    });
                }
                Err(CopyError::Membership(e)) => return self.op(Err(e), id),
                Err(CopyError::Growth) => {
                    return self.fail(FaultCause::EvalError, self.set_size_error(), id);
                }
            }
        }
        if op == SetOp::Union {
            self.check_receiver(&a, id)?;
            if empty_set(&b.value) {
                return Ok(a);
            }
        }
        let result = if !needs_count && matches!(a.raw, RawEntries::Listed(_)) {
            self.set_op(op, a.value.clone(), b.value.clone(), reduces, id)?
        } else {
            self.canonical_set_op(op, a.value.clone(), b.value.clone(), reduces, id)?
        };
        match op {
            SetOp::Union => self.union_entries(a, b, result, needs_count, id),
            SetOp::Intersect | SetOp::Difference => self.survivors(a, result, id),
        }
    }

    fn require_distinct(
        &mut self,
        expr: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<()> {
        if !self.form_scope(st).unique_entries(self.input, expr, env) {
            self.lists(None, id)?;
        }
        Ok(())
    }

    fn narrow_receiver(
        &mut self,
        base: Evaluated,
        target: SetVal<'a>,
        (expr, env, st): (&'a Expr, &Env<'a>, &St),
        op: SetOp,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let known = self.computed_val(st, expr, env, &base.value);
        let kind = self.member_func_kind(st, expr, env);
        let outer = std::mem::replace(&mut self.unlisted, !known);
        let result = self.order_free(known, id, |s| {
            s.filter_by_set_val(
                base.value.clone(),
                &target,
                op == SetOp::Intersect,
                kind,
                st,
                id,
            )
        });
        self.unlisted = outer;
        self.survivors(base, result?, id)
    }

    fn survivors(&mut self, base: Evaluated, value: CoreVal, id: Option<ExprId>) -> R<Evaluated> {
        if empty_set(&value) || matches!(base.raw, RawEntries::Distinct) {
            self.check_materialized(&value, id)?;
            return Ok(Evaluated {
                value,
                raw: RawEntries::Distinct,
            });
        }
        if value == base.value {
            self.check_receiver(&base, id)?;
            return Ok(base);
        }
        if let RawEntries::Listed(items) = &base.raw {
            let mut count = self.int(0)?;
            for item in items.iter() {
                let kept = self.contains(item.clone(), value.clone(), id)?;
                let add = self.select(kept, self.int(1)?, self.int(0)?)?;
                count = self.arith(CoreBinOp::Add, count, add, id)?;
            }
            self.check_count(count.clone(), id)?;
            return Ok(Evaluated {
                value,
                raw: RawEntries::Exact(count),
            });
        }
        if let RawEntries::Exact(n) = &base.raw {
            let empty = self.is_empty_set(&value, id)?;
            let before = self.set_count(&base.value, id)?;
            let after = self.set_count(&value, id)?;
            let distinct = self.eq(n.clone(), before.clone(), id)?;
            let all = self.eq(before, after.clone(), id)?;
            let uniform = self.short(false, empty.clone(), |_| Ok(all))?;
            let determined = self.short(false, distinct.clone(), |_| Ok(uniform))?;
            self.trap_unless(
                determined,
                TrapReason::SetCharge,
                "a partial filter of a set with unknown multiplicities",
                id,
            )?;
            let retained = self.select(empty, self.int(0)?, n.clone())?;
            let count = self.select(distinct, after, retained)?;
            self.check_count(count.clone(), id)?;
            return Ok(Evaluated {
                value,
                raw: RawEntries::Exact(count),
            });
        }
        let bound = base.upper(self);
        self.lists(bound, id)?;
        Ok(Evaluated::bounded(value, bound))
    }

    fn check_receiver(&mut self, a: &Evaluated, id: Option<ExprId>) -> R<()> {
        if let Some(bound) = a.upper(self)
            && bound <= self.vector_limit()
        {
            return Ok(());
        }
        if let Some(n) = a.exact(self, id)? {
            return self.check_count(n, id);
        }
        let bound = a.upper(self);
        self.lists(bound, id)
    }

    /// A nonempty receiver grows by exactly the change in cardinality. An empty
    /// receiver returns the other operand, with its own raw entries, without growing.
    fn union_entries(
        &mut self,
        a: Evaluated,
        b: Evaluated,
        value: CoreVal,
        needs_count: bool,
        id: Option<ExprId>,
    ) -> R<Evaluated> {
        let empty = self.is_empty_set(&a.value, id)?;
        let distinct = matches!(a.raw, RawEntries::Distinct);
        if distinct && !needs_count && matches!(b.raw, RawEntries::Distinct) {
            return Ok(Evaluated {
                value,
                raw: RawEntries::Distinct,
            });
        }
        let after = self.set_count(&value, id)?;
        let count = if distinct {
            if needs_count {
                self.short(false, empty.clone(), |s| {
                    s.check_count(after.clone(), id)?;
                    Ok(s.bool(true))
                })?;
            }
            if static_bool(&empty) == Some(false) || matches!(b.raw, RawEntries::Distinct) {
                return Ok(Evaluated {
                    value,
                    raw: RawEntries::Distinct,
                });
            }
            after
        } else {
            let raw = a
                .exact(self, id)?
                .ok_or_else(|| DeclineReason::UnboundedSet {
                    expr: id,
                    entries: a.upper(self),
                    limit: self.vector_limit(),
                })?;
            let before = self.set_count(&a.value, id)?;
            let added = self.arith(CoreBinOp::Sub, after, before, id)?;
            if needs_count {
                let max = self.int(self.vector_limit() as usize)?;
                let room = self.arith(CoreBinOp::Sub, max, raw.clone(), id)?;
                let fits = self.compare(CoreBinOp::Le, added.clone(), room, id)?;
                let ok = self.short(false, empty.clone(), |_| Ok(fits))?;
                self.check_set_size(ok, id)?;
            }
            self.arith(CoreBinOp::Add, raw, added, id)?
        };
        let raw = if static_bool(&empty) == Some(false) {
            RawEntries::Exact(count)
        } else if let Some(other) = b.exact(self, id)? {
            RawEntries::Exact(self.select(empty, other, count)?)
        } else {
            RawEntries::Unknown
        };
        Ok(Evaluated { value, raw })
    }

    pub(super) fn set_count(&mut self, set: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match set {
            CoreVal::Static(c) => {
                let n = self.set_members(c, id)?.len();
                self.int(n)
            }
            CoreVal::Dynamic(..) => self.cardinality(set.clone(), id),
        }
    }

    pub(super) fn check_count(&mut self, count: CoreVal, id: Option<ExprId>) -> R<()> {
        let Ok(max) = i32::try_from(self.vector_limit()) else {
            return self.lists(None, id);
        };
        let fits = self.compare(
            CoreBinOp::Le,
            count,
            CoreVal::Static(self.tree.int(max)),
            id,
        )?;
        self.check_set_size(fits, id)
    }

    pub(super) fn check_materialized(&mut self, set: &CoreVal, id: Option<ExprId>) -> R<()> {
        let count = self.set_count(set, id)?;
        self.check_count(count, id)
    }
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests {
    use super::*;

    fn copies(
        op: SetOp,
        receiver: &[u8],
        other: &[u8],
    ) -> (Result<Copies, CopyError<()>>, Vec<u8>) {
        let mut out = Vec::new();
        let result = copy_entries(
            op,
            receiver,
            other,
            10,
            |x, target| {
                Ok(match target {
                    Target::Receiver => receiver.contains(x),
                    Target::Other => other.contains(x),
                })
            },
            |&x| out.push(x),
        );
        (result, out)
    }

    #[test]
    fn copies_in_receiver_order_and_enumerates_only_new_union_members() {
        let raw = &[2, 0, 2, 0, 2];
        let other = &[1, 2];
        assert_eq!(
            copies(SetOp::Union, raw, other),
            (Ok(Copies::Built), vec![2, 0, 2, 0, 2, 1])
        );
        assert_eq!(
            copies(SetOp::Intersect, raw, other),
            (Ok(Copies::Built), vec![2, 2, 2])
        );
        assert_eq!(
            copies(SetOp::Difference, raw, other),
            (Ok(Copies::Built), vec![0, 0])
        );
        assert_eq!(
            copies(SetOp::Union, &[], other),
            (Ok(Copies::Other), vec![])
        );
    }

    #[test]
    fn prior_normalization_changes_which_append_fails() {
        for (op, other) in [
            (SetOp::Union, &[1][..]),
            (SetOp::Intersect, &[1]),
            (SetOp::Difference, &[2]),
        ] {
            assert_eq!(
                copies(op, &[1; 11], other),
                (Err(CopyError::Growth), vec![1; 10])
            );
            assert_eq!(copies(op, &[1], other), (Ok(Copies::Built), vec![1]));
        }
        assert_eq!(
            copies(SetOp::Union, &[1; 10], &[1, 2]),
            (Err(CopyError::Growth), vec![1; 10])
        );
    }
}
