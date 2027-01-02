//! Membership and inclusion, tested against the form of the set without building it where TLC
//! builds none

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Expr, ExprId, ExprKind};
use warpspec_value::canon::{CanonValue, Node, OpError, ops};

use super::super::env::{Bound, Callable, Env, lookup};
use super::super::value::mixed;
use super::super::varying::varies;
use super::super::{
    MAX_UNROLL, R, Raising, Spec, St, members, model_member, sorts, static_bool, too_large,
    unsupported,
};
use super::SetVal;
use super::filter::stmts_pure;
use super::stream::Stream;
use super::structure::RecordNames;
use crate::pipeline::analysis::{FuncKind, Shape};
use crate::pipeline::core_ir::{
    ArenaOp, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Domain, FoldPlan, FoldSource, IterPlan,
    SetSource, Sort, Stmt,
};

impl<'a> Spec<'a> {
    /// `left \subseteq right`, testing each member of `left` against `right` without building
    /// the enclosing powerset or interval. `EnumerableValue.isSubsetEq` walks `left` in the
    /// order it lists it and stops at the first member outside, so that order decides whether
    /// a member outside or a member whose test fails comes first
    pub(in crate::pipeline::specialize) fn subset_of(
        &mut self,
        left: &'a Expr,
        right: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let left_val = self.value(left, env, st)?;
        let known = self.computed_val(st, left, env, &left_val);
        let elem_kind = self.member_func_kind(st, left, env);
        let target = self.set_val(right, env, st)?;
        let outer = std::mem::replace(&mut self.unlisted, !known);
        let ordered = known || self.one_at_most(&left_val);
        let r = self.order_free(ordered, id, |s| {
            // the set on the left tests each member, so its handler wraps what a test raises
            s.raising(s.raising.source_demoted(), |s| {
                let member = sorts::elem(&sorts::of(&left_val));
                let test = |s: &mut Self| s.all_members(left_val, &target, elem_kind, st, id);
                match target.compares_all(&member, s.types) {
                    true => test(s),
                    false => s.holding([left, right], env, st, test),
                }
            })
        });
        self.unlisted = outer;
        r
    }

    /// Whether `x`, a member of the set a `\cap` or `\` lists, is in the other operand `target`:
    /// the listed set runs the test, so its handler wraps what the test raises
    pub(super) fn member_of_operand(
        &mut self,
        x: CoreVal,
        target: &SetVal<'a>,
        x_kind: FuncKind,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.raising(self.raising.source_demoted(), |s| {
            s.member(x, target, x_kind, st, id)
        })
    }

    fn all_members(
        &mut self,
        left: CoreVal,
        target: &SetVal<'a>,
        elem_kind: FuncKind,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        // TLC's `SetEnumValue.EmptySet.isSubsetEq(target)` tests zero members and returns TRUE
        if matches!(&left, CoreVal::Static(c) if matches!(c.node(), Node::Set(xs) if xs.is_empty()))
        {
            return Ok(self.bool(true));
        }
        if let SetVal::Value(v) = target {
            let unlisted = self.unlisted;
            self.compared(&sorts::of(&left), &sorts::of(v), id, |_| unlisted)?;
            return self.subseteq(left, v.clone(), id);
        }
        if self.regs.is_none()
            && let Some(folded) = self.try_static_all_members(&left, target, elem_kind, st, id)?
        {
            return Ok(folded);
        }
        match self.enumerable(left, id)? {
            CoreVal::Static(s) if self.raising == Raising::Unordered => {
                // a member TLC may test before one outside has to be tested too
                let mut ok = self.bool(true);
                for x in self.set_members(&s, id)? {
                    let inside =
                        self.member(CoreVal::Static(x.clone()), target, elem_kind, st, id)?;
                    ok = self.connect(true, ok, inside);
                }
                Ok(ok)
            }
            CoreVal::Static(s) => {
                let mut ok = self.bool(true);
                for x in self.set_members(&s, id)? {
                    ok = self.short(true, ok, |sp| {
                        sp.member(CoreVal::Static(x.clone()), target, elem_kind, st, id)
                    })?;
                }
                Ok(ok)
            }
            domain @ CoreVal::Dynamic(..) => {
                let (bound, x) = self.bound(Domain::Set(domain));
                let plan = IterPlan {
                    bounds: vec![bound],
                };
                let acc = self.b.fresh_temp(Sort::Bool);
                let inside = CoreVal::Dynamic(acc, Sort::Bool);
                if self.raising == Raising::Unordered {
                    // a member TLC may test before one outside has to be tested too
                    let body = self.looped(|s| {
                        s.block(|s| {
                            let x = s.member(x, target, elem_kind, st, id)?;
                            Ok(s.connect(true, inside.clone(), x))
                        })
                    })?;
                    let plan = FoldPlan::Value {
                        sort: Sort::Bool,
                        seed: self.bool(true),
                        source: FoldSource::Members(plan),
                    };
                    self.b.push(Stmt::Fold { acc, plan, body });
                    return Ok(inside);
                }
                let body = self.looped(|s| s.block(|s| s.member(x, target, elem_kind, st, id)))?;
                self.b.push(Stmt::quantifier(acc, true, plan, body));
                Ok(inside)
            }
        }
    }

    /// The members `x' \subseteq S` assigns: each subset of S
    pub(in crate::pipeline::specialize) fn subsets(
        &mut self,
        s: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Stream> {
        match self.value(s, env, st)? {
            CoreVal::Static(c) => {
                if let Some(n) = members(&c).map(|m| m.len()).filter(|&n| n > 12) {
                    return too_large("SUBSET of a set", Some(n), id);
                }
                let all = ops::subset::<_, OpError>(self.tree, &c);
                let all = self.op(all, id)?;
                Ok(Stream::Static(self.set_members(&all, id)?.to_vec()))
            }
            v @ CoreVal::Dynamic(_, Sort::Set(_)) => {
                let sort = Sort::Set(Box::new(sorts::of(&v)));
                self.produce(SetSource::Power(v), sort, id)
                    .map(Stream::Dynamic)
            }
            v @ CoreVal::Dynamic(_, Sort::Dynamic) => self.whole_power(v, id).map(Stream::Dynamic),
            CoreVal::Dynamic(..) => unsupported("SUBSET of a non-set"),
        }
    }

    /// Whether the value of `x` is in the set `s` denotes, `x` evaluated first and the set's
    /// parts once. A powerset (`SubsetValue.member`) walks `x`'s members in the order TLC
    /// lists them until the first outside its base, as `\subseteq` does
    pub(in crate::pipeline::specialize) fn member_of(
        &mut self,
        x: &'a Expr,
        s: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        // a listed set without members, which the value is never compared with, may hide here
        let compared = if let ExprKind::SetEnum(items) = &s.kind {
            !items.is_empty()
        } else {
            self.form(st, s, env).reduces() == Some(false)
        };
        let xv = match compared {
            true => self.value(x, env, st)?,
            false => self.stored_value(x, env, st)?,
        };
        self.value_member_of((x, xv), s, env, st)
    }

    /// The condition and branches of an `IF` between sets TLC holds in forms that differ in how
    /// they test a member
    pub(in crate::pipeline::specialize) fn unsettled_choice(
        &self,
        s: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> Option<[&'a Expr; 3]> {
        if let ExprKind::Label(x) = &s.kind {
            return self.unsettled_choice(x, env, st);
        }
        let ExprKind::If(c, yes, no) = &s.kind else {
            return None;
        };
        let settled = self.form(st, s, env).reduces().is_some();
        (!settled).then_some([&**c, &**yes, &**no])
    }

    /// The members `s` lists and the scope they are written in, where TLC evaluates that
    /// enumeration for this use of `s` alone: as written, through an argument read nowhere
    /// else, or through a definition it evaluates at each use
    fn listed_afresh(&mut self, s: &'a Expr, env: &Env<'a>) -> R<Option<(&'a [Expr], Env<'a>)>> {
        self.charge(1)?;
        if let ExprKind::SetEnum(items) = &s.kind {
            return Ok(Some((items, env.clone())));
        }
        if let ExprKind::Label(x) = &s.kind {
            return self.listed_afresh(x, env);
        }
        if let ExprKind::Local(slot) = &s.kind {
            return match lookup(env, *slot) {
                Some((Bound::Lazy(arg), _)) if arg.once => self.listed_afresh(arg.expr, &arg.env),
                Some((Bound::Let(def), Some(at)))
                    if def.params.is_empty() && !def.recursive && at.evaluates_per_use() =>
                {
                    self.no_let_effects(def)?;
                    self.listed_afresh(&def.body, &Some(at))
                }
                Some(_) | None => Ok(None),
            };
        }
        if let ExprKind::Call(op, args) = &s.kind
            && !self.facts.effects.op(*op).any()
            && let def = &self.input.program.ops[*op]
            && !def.rec_fn
            && !def.recursive
            && (!args.is_empty() || (!def.constant && !def.startup_reads_state))
        {
            let (body, at) = self.call_frame(&Callable::Global(*op), args, env)?;
            return self.listed_afresh(body, &at);
        }
        Ok(None)
    }

    /// [`Self::member_of`] for the value `xv` of `x`
    fn value_member_of(
        &mut self,
        (x, xv): (&'a Expr, CoreVal),
        s: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        if let Some([c, yes, no]) = self.unsettled_choice(s, env, st) {
            let c = self.truth(c, env, st, "an IF condition")?;
            return self.cond(
                c,
                |sp| sp.value_member_of((x, xv.clone()), yes, env, st),
                |sp| sp.value_member_of((x, xv.clone()), no, env, st),
            );
        }
        let id = Some(s.id());
        let set = s;
        let form = self.inspected(s, env, st);
        let x_kind = self.func_kind(st, x, env);
        // TLC lists an enumeration in order only once something needs that order. It evaluates
        // all of a fresh one, then tests each member against the value until the first hit
        if let Some((items, at)) = self.listed_afresh(s, env)?
            && items.len() <= MAX_UNROLL
            && !self.may_be_unlisted(st, x, env, &xv)
        {
            let mut values = Vec::with_capacity(items.len());
            for item in items {
                values.push(self.comparison_value(item, &at, st)?);
            }
            let mut found = self.bool(false);
            for item in values {
                found = self.short(false, found, |sp| {
                    sp.holding([x, s], env, st, |sp| sp.compare_value(item, xv.clone(), id))
                })?;
            }
            return Ok(found);
        }
        let known = !form.tests_subsets() || self.computed_val(st, x, env, &xv);
        let sv = self.form_val(form, st)?;
        let unlisted = self.may_be_unlisted(st, x, env, &xv);
        let outer = std::mem::replace(&mut self.unlisted, unlisted);
        let r = self.order_free(known, id, |s| {
            let compares = sv.compares_all(&sorts::of(&xv), s.types);
            let test = |s: &mut Self| s.member(xv, &sv, x_kind, st, id);
            match compares {
                true => test(s),
                false => s.holding([x, set], env, st, test),
            }
        });
        self.unlisted = outer;
        r
    }

    /// Whether `key` is in the domain `set` of a function applied to it, TLC's error where it
    /// is not
    pub(in crate::pipeline::specialize) fn in_domain(
        &mut self,
        key: CoreVal,
        set: &SetVal<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<()> {
        let inside = self.member(key, set, FuncKind::Unknown, st, id)?;
        self.check_inside(inside, id)
    }

    pub(in crate::pipeline::specialize) fn member(
        &mut self,
        x: CoreVal,
        s: &SetVal<'a>,
        x_kind: FuncKind,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        // tests that distinguish strings from model values need the original kind
        let x = if matches!(x, CoreVal::Dynamic(_, Sort::Symbol))
            && !matches!(s, SetVal::Value(_) | SetVal::Listed(_) | SetVal::Union(_))
        {
            self.whole(x, id)
        } else {
            x
        };
        if self.regs.is_some() || matches!(s, SetVal::Value(_) | SetVal::Opaque) {
            return self.member_inner(x, s, x_kind, st, id);
        }
        if matches!(x, CoreVal::Dynamic(_, Sort::Dynamic))
            && !self.in_fold_trial
            && matches!(s, SetVal::Union(parts) if parts.iter().all(|p| matches!(p, SetVal::Int | SetVal::Nat | SetVal::Value(CoreVal::Static(_)) | SetVal::Listed(_))))
            && let Some(result) = self.finite_membership(&x, s, x_kind, st, id)?
        {
            return Ok(result);
        }
        let mark = self.mark();
        self.open();
        let r = self.member_inner(x, s, x_kind, st, id);
        if let Ok(ref v) = r
            && static_bool(v).is_some()
            && stmts_pure(self.b.top_stmts())
        {
            self.close();
            self.discard_code(mark);
            return r;
        }
        self.keep(mark);
        self.merge_scope();
        r
    }

    /// Folds a scalar union only when every stored value gives the same
    /// answer without evaluating an effect or a failing comparison
    fn finite_membership(
        &mut self,
        x: &CoreVal,
        set: &SetVal<'a>,
        kind: FuncKind,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let shape = self.shape(x);
        let Shape::Atoms(values) = self.shapes.get(shape).clone() else {
            return Ok(None);
        };
        self.fold_trial(|s| {
            let mut answer = None;
            for value in values.iter() {
                s.open();
                let result = s.member_inner(CoreVal::Static(value.clone()), set, kind, st, id);
                let stmts = s.close();
                let Some(inside) = static_bool(&result?) else {
                    return Ok(None);
                };
                if !stmts.is_empty() || answer.is_some_and(|b| b != inside) {
                    return Ok(None);
                }
                answer = Some(inside);
            }
            Ok(answer.map(|b| s.bool(b)))
        })
    }

    fn member_inner(
        &mut self,
        x: CoreVal,
        s: &SetVal<'a>,
        x_kind: FuncKind,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.charge(1)?;
        match s {
            SetVal::Value(set) => {
                if self.unlisted {
                    self.tested(&x, set, id)?;
                }
                self.contains(x, set.clone(), id)
            }
            SetVal::Opaque => mixed(
                id,
                "membership in a set whose lazy TLC form the syntax does not tell".into(),
            ),
            SetVal::Doubtful(set) => {
                let outer = std::mem::replace(&mut self.unlisted, true);
                let r = self.order_free(false, id, |s| s.member(x, set, x_kind, st, id));
                self.unlisted = outer;
                r
            }
            SetVal::Sourced(inner) => self.raising(self.raising.source_demoted(), |s| {
                s.member(x, inner, x_kind, st, id)
            }),
            SetVal::Listed(values) => {
                let mut found = self.bool(false);
                for v in values {
                    let unlisted = self.unlisted;
                    self.compared(&sorts::of(&x), &sorts::of(v), id, |_| unlisted)?;
                    found = self.short(false, found, |s| s.eq(x.clone(), v.clone(), id))?;
                }
                Ok(found)
            }
            SetVal::Strings if varies(&x) => self.unless_model(&x.clone(), id, |sp| {
                let label = "Attempted to check if a value that is no string is in STRING";
                let _ = sp.of_kind(x, Sort::Str, (FaultCause::ModuleError, label.into()), id);
                Ok(sp.bool(true))
            }),
            SetVal::Strings => match sorts::of(&x) {
                Sort::Str => Ok(self.bool(true)),
                Sort::Model => self.no_member(&x, id),
                Sort::Symbol | Sort::Dynamic => {
                    unsupported("a STRING membership of a value of varying shape")
                }
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Variants(_)
                | Sort::Record(_)
                | Sort::Function { .. } => self.fail(
                    FaultCause::ModuleError,
                    format!(
                        "Attempted to check if a value of sort {:?} is in STRING",
                        sorts::of(&x)
                    ),
                    id,
                ),
            },
            SetVal::Nat | SetVal::Int if varies(&x) => self.unless_model(&x.clone(), id, |sp| {
                let label = "Attempted to check if a value that is no integer is in Nat or Int";
                let x = sp.of_kind(x, Sort::Int, (FaultCause::ModuleError, label.into()), id);
                sp.member(x, s, FuncKind::Unknown, st, id)
            }),
            SetVal::Nat | SetVal::Int => {
                let Some(i) = self.int_member(&x, FaultCause::ModuleError, id)? else {
                    return Ok(self.bool(false));
                };
                match s {
                    SetVal::Nat => {
                        let zero = CoreVal::Static(self.tree.int(0));
                        self.compare(CoreBinOp::Ge, i, zero, id)
                    }
                    SetVal::Int
                    | SetVal::Strings
                    | SetVal::Interval(..)
                    | SetVal::Value(_)
                    | SetVal::Opaque
                    | SetVal::Doubtful(_)
                    | SetVal::Listed(_)
                    | SetVal::Sequences(_)
                    | SetVal::Subset(_)
                    | SetVal::FuncSet(..)
                    | SetVal::Union(_)
                    | SetVal::Intersect(..)
                    | SetVal::Difference(..)
                    | SetVal::RecordSet(_)
                    | SetVal::Product(_)
                    | SetVal::Filter { .. }
                    | SetVal::Sourced(_) => Ok(self.bool(true)),
                }
            }
            SetVal::Interval(lo, hi) => {
                // TLC's IntervalValue.member returns FALSE for any value when hi < lo
                let non_empty = self.compare(CoreBinOp::Le, lo.clone(), hi.clone(), id)?;
                if varies(&x) {
                    return self.short(true, non_empty, |sp| {
                        sp.unless_model(&x.clone(), id, |sp| {
                            let label =
                                "Attempted to check if a value that is no integer is in an interval";
                            let error = (FaultCause::EvalError, label.into());
                            let x = sp.of_kind(x, Sort::Int, error, id);
                            sp.member(x, s, FuncKind::Unknown, st, id)
                        })
                    });
                }
                self.short(true, non_empty, |s| {
                    let Some(i) = s.int_member(&x, FaultCause::EvalError, id)? else {
                        return Ok(s.bool(false));
                    };
                    let ge = s.compare(CoreBinOp::Ge, i.clone(), lo.clone(), id)?;
                    let le = s.compare(CoreBinOp::Le, i, hi.clone(), id)?;
                    Ok(s.connect(true, ge, le))
                })
            }
            SetVal::Sequences(base) => {
                if let CoreVal::Static(v) = &x
                    && let Node::Seq(xs) = v.node()
                {
                    let mut ok = self.bool(true);
                    for x in xs {
                        let x = CoreVal::Static(x.clone());
                        ok =
                            self.short(true, ok, |s| s.member(x, base, FuncKind::Unknown, st, id))?;
                    }
                    return Ok(ok);
                }
                if varies(&x) && sorts::of(&x) == Sort::Dynamic {
                    if matches!(**base, SetVal::Nat) && !self.types.typed() {
                        return self.on_arena_or_trap(ArenaOp::InNatSeq, [x], id);
                    }
                    // a model value or string is no sequence, which TLC answers in ways of its own
                    return self.raising(self.raising.entry(), |s| s.whole_seq(x, base, st, id));
                }
                let sort = sorts::of(&x);
                if sort == Sort::Model {
                    return self.no_member(&x, id);
                }
                if matches!(sort, Sort::Bool | Sort::Int | Sort::Str | Sort::Set(_)) {
                    return self.fail(
                        FaultCause::ModuleError,
                        "Expected a sequence in Seq membership".into(),
                        id,
                    );
                }
                if !matches!(sort, Sort::Seq(_) | Sort::Tuple(_)) {
                    return unsupported("a Seq membership test on a value without a sequence sort");
                }
                let domain = self.domain(x.clone(), id)?;
                let (bound, i) = self.bound(Domain::Set(domain));
                let plan = IterPlan {
                    bounds: vec![bound],
                };
                let acc = self.b.fresh_temp(Sort::Bool);
                let body = self.looped(|s| {
                    s.block(|s| {
                        let v = s.apply(x, i, id)?;
                        s.member(v, base, FuncKind::Unknown, st, id)
                    })
                })?;
                self.b.push(Stmt::quantifier(acc, true, plan, body));
                Ok(CoreVal::Dynamic(acc, Sort::Bool))
            }
            SetVal::Subset(base) => match (&x, sorts::of(&x)) {
                (CoreVal::Static(c), _) if members(c).is_none() => self.fail(
                    FaultCause::EvalError,
                    format!("Attempted to check if the value {c} is in a powerset"),
                    id,
                ),
                (_, Sort::Set(_) | Sort::Dynamic) | (CoreVal::Static(_), _) => {
                    self.all_members(x, base, FuncKind::Unknown, st, id)
                }
                (CoreVal::Dynamic(..), _) => self.fail(
                    FaultCause::EvalError,
                    "Attempted to check if a value that is no set is in a powerset".into(),
                    id,
                ),
            },
            SetVal::FuncSet(d, r) => {
                let dom = match &**d {
                    SetVal::Value(dom) => dom.clone(),
                    // an interval equals the enumeration of its members
                    SetVal::Interval(lo, hi) => self.interval(lo, hi, id)?,
                    SetVal::Product(parts) => self.product_domain(&x, parts, id)?,
                    SetVal::Opaque
                    | SetVal::Doubtful(_)
                    | SetVal::Listed(_)
                    | SetVal::Nat
                    | SetVal::Int
                    | SetVal::Strings
                    | SetVal::Sequences(_)
                    | SetVal::Subset(_)
                    | SetVal::FuncSet(..)
                    | SetVal::Union(_)
                    | SetVal::Intersect(..)
                    | SetVal::Difference(..)
                    | SetVal::RecordSet(_)
                    | SetVal::Filter { .. }
                    | SetVal::Sourced(_) => {
                        return unsupported("a function set over a domain TLC keeps lazily");
                    }
                };
                let keys = match &dom {
                    CoreVal::Static(c) => match members(c) {
                        Some(keys) => Some(keys),
                        None => {
                            return self.fail(
                                FaultCause::EvalError,
                                format!("the domain {c} of a function set is no set"),
                                id,
                            );
                        }
                    },
                    CoreVal::Dynamic(..) => None,
                };
                if matches!(&x, CoreVal::Dynamic(_, Sort::Dynamic)) {
                    return self.unless_model(&x, id, |s| {
                        let have = s.domain(x.clone(), id)?;
                        let same = s.eq(dom.clone(), have, id)?;
                        s.short(true, same, |s| s.ranged(&x, keys, dom.clone(), r, st, id))
                    });
                }
                if !self.function_like(&x, id)? {
                    return Ok(self.bool(false));
                }
                let have = self.domain(x.clone(), id)?;
                // TLC asks the set's domain about the function's. It asks an interval the other
                // way round, which gives the same answer
                let dom_ok = self.eq(dom.clone(), have, id)?;
                self.short(true, dom_ok, |s| s.ranged(&x, keys, dom, r, st, id))
            }
            SetVal::Union(parts) => {
                // SetCupValue.member tests its operands in order, stopping at one that holds
                let mut ok = self.bool(false);
                for part in parts {
                    ok = self.short(false, ok, |s| s.member(x.clone(), part, x_kind, st, id))?;
                }
                Ok(ok)
            }
            SetVal::Intersect(a, b) => {
                // SetCapValue.member tests its left operand first, then its right
                let in_a = self.member(x.clone(), a, x_kind, st, id)?;
                self.short(true, in_a, |s| s.member(x, b, x_kind, st, id))
            }
            SetVal::Difference(a, b) => {
                // SetDiffValue.member tests its left operand first, then rejects members of right
                let in_a = self.member(x.clone(), a, x_kind, st, id)?;
                self.short(true, in_a, |s| {
                    let in_b = s.member(x, b, x_kind, st, id)?;
                    Ok(s.not(in_b))
                })
            }
            SetVal::RecordSet(product) => {
                if matches!(&x, CoreVal::Dynamic(_, Sort::Dynamic)) {
                    return self
                        .unless_model(&x, id, |s| s.whole_record(&x, x_kind, product, st, id));
                }
                if !self.function_like(&x, id)? {
                    return Ok(self.bool(false));
                }
                let empty_result = |s: &mut Self| -> R<CoreVal> {
                    if x_kind.converts_empty_to_record() == Some(true) {
                        Ok(s.bool(product.iter().next().is_none()))
                    } else {
                        mixed(
                            id,
                            "testing an empty function whose domain may be an interval against a \
                             record set"
                                .into(),
                        )
                    }
                };
                match (&x, sorts::of(&x)) {
                    (CoreVal::Static(c), _) => match c.node() {
                        Node::Seq([]) | Node::Fun([]) => return empty_result(self),
                        Node::Seq(_) | Node::Fun(_) => {
                            return self.fail(
                                FaultCause::EvalError,
                                format!(
                                    "Attempted to check if the non-record {c} is in a record set"
                                ),
                                id,
                            );
                        }
                        Node::Rec(_)
                        | Node::Bool(_)
                        | Node::Int(_)
                        | Node::Str(_)
                        | Node::Model(_)
                        | Node::Set(_)
                        | Node::Unsorted(_)
                        | Node::Unlisted(_) => {}
                    },
                    (CoreVal::Dynamic(..), Sort::Tuple(xs)) if xs.is_empty() => {
                        return empty_result(self);
                    }
                    (CoreVal::Dynamic(..), Sort::Tuple(_)) => {
                        return self.fail(
                            FaultCause::EvalError,
                            "Attempted to check if a non-empty tuple is in a record set".into(),
                            id,
                        );
                    }
                    (CoreVal::Dynamic(..), Sort::Seq(_)) => {
                        let len = self.length(&x, id)?;
                        let zero = self.int(0)?;
                        let is_empty = self.eq(len, zero, id)?;
                        return self.cond(is_empty, empty_result, |s| {
                            s.fail(
                                FaultCause::EvalError,
                                "Attempted to check if a non-empty sequence is in a record set"
                                    .into(),
                                id,
                            )
                        });
                    }
                    (CoreVal::Dynamic(..), Sort::Function { dom, .. }) => {
                        if matches!(*dom, Sort::Str | Sort::Dynamic | Sort::Bottom) {
                            if self.has_arena() {
                                return self.whole_record(&x, x_kind, product, st, id);
                            }
                            return unsupported(
                                "record-set membership without a known record form",
                            );
                        }
                        let have = self.domain(x.clone(), id)?;
                        let empty = self.op(self.tree.set(Vec::new()), id)?;
                        let is_empty = self.eq(have, CoreVal::Static(empty), id)?;
                        return self.cond(is_empty, empty_result, |s| {
                            s.fail(
                                FaultCause::EvalError,
                                "Attempted to check if a non-record function is in a record set"
                                    .into(),
                                id,
                            )
                        });
                    }
                    (CoreVal::Dynamic(..), _) => {}
                }
                match self.record_names(&x)? {
                    RecordNames::One(names) => self.record_walk(&x, &names, product, st, id),
                    RecordNames::Any(rows) => {
                        // the domain decides which names TLC walks, and the rows' differ
                        let have = self.domain(x.clone(), id)?;
                        self.record_rows(&x, &have, rows, product, st, id)
                    }
                    RecordNames::Unknown => {
                        unsupported("record-set membership without a known record form")
                    }
                }
            }
            SetVal::Product(factors) => match (&x, sorts::of(&x)) {
                (CoreVal::Static(c), _) => match c.node() {
                    Node::Model(_) => self.no_member(&x, id),
                    Node::Bool(_)
                    | Node::Int(_)
                    | Node::Str(_)
                    | Node::Set(_)
                    | Node::Unsorted(_)
                    | Node::Unlisted(_)
                    | Node::Seq(_)
                    | Node::Rec(_)
                    | Node::Fun(_) => match super::super::tuple_parts(c) {
                        Some(xs) if xs.len() == factors.len() => {
                            let mut acc = self.bool(true);
                            for (elem, f) in xs.into_iter().zip(factors) {
                                acc = self.short(true, acc, |s| {
                                    s.member(CoreVal::Static(elem), f, FuncKind::Unknown, st, id)
                                })?;
                            }
                            Ok(acc)
                        }
                        Some(_) => Ok(self.bool(false)),
                        None if matches!(
                            c.node(),
                            Node::Fun(kv) if kv.iter().all(|(k, _)| matches!(k.node(), Node::Int(_)))
                        ) =>
                        {
                            // TLC's `SetOfTuplesValue.member` returns FALSE for any function whose
                            // domain is an interval or contains only integers, faulting only on a
                            // non-integer key
                            Ok(self.bool(false))
                        }
                        None => self.fail(
                            FaultCause::EvalError,
                            format!(
                                "Attempted to check if non-tuple {c} is in a Cartesian product"
                            ),
                            id,
                        ),
                    },
                },
                (CoreVal::Dynamic(..), Sort::Tuple(xs)) => {
                    if xs.len() != factors.len() {
                        return Ok(self.bool(false));
                    }
                    let mut acc = self.bool(true);
                    for (i, f) in factors.iter().enumerate() {
                        acc = self.short(true, acc, |s| {
                            let k = CoreVal::Static(s.tree.int(i as i32 + 1));
                            let elem = s.apply(x.clone(), k, id)?;
                            s.member(elem, f, FuncKind::Unknown, st, id)
                        })?;
                    }
                    Ok(acc)
                }
                (CoreVal::Dynamic(..), Sort::Seq(_)) => {
                    let len = self.bind(CoreExpr::Unary(CoreUnOp::Len, x.clone()), Sort::Int);
                    let want = CoreVal::Static(self.tree.int(factors.len() as i32));
                    let same = self.eq(len, want, id)?;
                    self.short(true, same, |s| {
                        let mut acc = s.bool(true);
                        for (i, f) in factors.iter().enumerate() {
                            acc = s.short(true, acc, |s| {
                                let k = CoreVal::Static(s.tree.int(i as i32 + 1));
                                let elem = s.apply(x.clone(), k, id)?;
                                s.member(elem, f, FuncKind::Unknown, st, id)
                            })?;
                        }
                        Ok(acc)
                    })
                }
                (CoreVal::Dynamic(..), Sort::Symbol) => {
                    unsupported("a product membership of a value of varying shape")
                }
                (CoreVal::Dynamic(..), Sort::Model) => self.no_member(&x, id),
                (CoreVal::Dynamic(..), Sort::Dynamic) if self.has_arena() => {
                    // Len accepts strings. The product test rejects them and
                    // distinguishes non-tuple functions from model values
                    let mut acc =
                        self.on_arena(ArenaOp::ProductArity(factors.len()), [x.clone()], id)?;
                    for (i, f) in factors.iter().enumerate() {
                        let at = self.int(i + 1)?;
                        acc = self.short(true, acc, |s| {
                            let part = s.apply(x.clone(), at, id)?;
                            s.member(part, f, FuncKind::Unknown, st, id)
                        })?;
                    }
                    Ok(acc)
                }
                (CoreVal::Dynamic(..), Sort::Function { .. } | Sort::Dynamic) => {
                    unsupported("membership of a function or dynamic value in a Cartesian product")
                }
                (
                    CoreVal::Dynamic(..),
                    Sort::Bottom
                    | Sort::Bool
                    | Sort::Int
                    | Sort::Str
                    | Sort::Set(_)
                    | Sort::Variants(_)
                    | Sort::Record(_),
                ) => self.fail(
                    FaultCause::EvalError,
                    "Attempted to check if a non-tuple is in a Cartesian product".into(),
                    id,
                ),
            },
            SetVal::Filter { base, pred, env } => {
                // SetPredValue.member catches failures in both the base test and the predicate
                self.raising(self.raising.caught(), |s| {
                    let inside = s.member(x.clone(), base, x_kind, st, id)?;
                    s.short(true, inside, |s| {
                        let benv = s.push_env(env, vec![Bound::value(x)]);
                        s.truth(pred, &benv, st, "a set filter's predicate")
                    })
                })
            }
        }
    }

    /// Whether every element of the sequence `x`, held whole, is in `base`
    fn whole_seq(
        &mut self,
        x: CoreVal,
        base: &SetVal<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let (lo, hi) = (self.int(1)?, self.length(&x, id)?);
        self.every(Domain::Interval { lo, hi }, |s, i| {
            let v = s.apply(x.clone(), i, id)?;
            s.member(v, base, FuncKind::Unknown, st, id)
        })
    }

    /// Whether `test` holds of every member of `domain`, tested in order up to one it fails
    pub(super) fn every(
        &mut self,
        domain: Domain,
        test: impl FnOnce(&mut Self, CoreVal) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let (bound, x) = self.bound(domain);
        let bounds = vec![bound];
        let acc = self.b.fresh_temp(Sort::Bool);
        let body = self.looped(|s| s.block(|s| test(s, x)))?;
        self.b
            .push(Stmt::quantifier(acc, true, IterPlan { bounds }, body));
        Ok(CoreVal::Dynamic(acc, Sort::Bool))
    }

    /// Whether the value of `x` at every key of its domain `dom`, listed in `keys` where they
    /// are known, is in `range`
    fn ranged(
        &mut self,
        x: &CoreVal,
        keys: Option<Vec<CanonValue>>,
        dom: CoreVal,
        range: &SetVal<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let Some(keys) = keys else {
            return self.every(Domain::Set(dom), |s, k| {
                let v = s.apply(x.clone(), k, id)?;
                s.member(v, range, FuncKind::Unknown, st, id)
            });
        };
        let mut acc = self.bool(true);
        for k in keys {
            acc = self.short(true, acc, |s| {
                let v = s.apply(x.clone(), CoreVal::Static(k), id)?;
                s.member(v, range, FuncKind::Unknown, st, id)
            })?;
        }
        Ok(acc)
    }

    /// `x` as an integer to test against `Nat`, `Int` or an interval: none for an untyped
    /// model value, which TLC says is in none of them, and TLC's error for another value, of
    /// `cause`: `Nat` and `Int` are a module's sets, an interval the evaluator's
    fn int_member(
        &mut self,
        x: &CoreVal,
        cause: FaultCause,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        match sorts::of(x) {
            Sort::Int => Ok(Some(x.clone())),
            Sort::Model => self.no_member(x, id).map(|_| None),
            Sort::Symbol | Sort::Dynamic => {
                unsupported("an integer membership of a value of varying shape")
            }
            Sort::Bottom
            | Sort::Bool
            | Sort::Str
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Variants(_)
            | Sort::Record(_)
            | Sort::Function { .. } => self.fail(
                cause,
                format!(
                    "Attempted to check if a value of sort {:?} is in a set of integers",
                    sorts::of(x)
                ),
                id,
            ),
        }
    }

    /// FALSE, as TLC answers whether the model value `x` is in a set of values of another kind,
    /// or the error it raises where `x` is typed
    pub(super) fn no_member(&mut self, x: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let none = self.bool(false);
        if model_member(x, self.types.typed()) == Some(false) {
            return Ok(none);
        }
        let label = "Attempted to compare a typed model value with a value of another kind";
        if let CoreVal::Static(_) = x {
            return self.fail(FaultCause::EvalError, label.into(), id);
        }
        let Some(untyped) = self.models.as_ref().map(|models| {
            let untyped =
                |m: &&CanonValue| matches!(m.node(), Node::Model(m) if m.model_type().is_none());
            models.iter().filter(untyped).cloned().collect()
        }) else {
            return unsupported("a model value where some constant has no canonical form");
        };
        let untyped = self.op(self.tree.set(untyped), id)?;
        let compares = self.contains(x.clone(), CoreVal::Static(untyped), id)?;
        self.check(compares, FaultCause::EvalError, label.into(), id)?;
        Ok(none)
    }
}
