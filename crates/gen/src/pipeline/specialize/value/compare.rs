//! Equality, order and inclusion of two values

use std::collections::VecDeque;

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::{Constructor, FunctionTarget};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, PathEl};
use warpspec_value::canon::{self, CanonValue, CheckError, Node, OpError, ops};

use super::super::apply::Constructor as Lambda;
use super::super::env::{Bound, Env, lookup};
use super::super::sets::{TupleWidth, ranked_fields, run};
use super::super::stored::Compared;
use super::super::varying::ModelTypes;
use super::super::{
    Halt, Mode, R, Spec, St, members, model_member, sorts, static_int, unsupported,
};
use super::branch::selected_item;
use super::build::{all_static, module_set};
use super::{Demand, is_always_set};
use crate::pipeline::analysis::{FuncKind, GraphKeys, LazyForm, LazyParts, SetClass};
use crate::pipeline::core_ir::{ArenaOp, CoreBinOp, CoreExpr, CoreVal, Sort};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// A part of a lazy set: its value, and the expression and scope that gave it
type Part<'a> = (CoreVal, &'a Expr, Env<'a>);

/// The most keys an update of a function is compared with another at one by one
pub(super) const COMPARED_KEYS: usize = 16;

impl<'a> Spec<'a> {
    pub(super) fn part_values(
        &mut self,
        parts: &[(&'a Expr, Env<'a>)],
        st: &St,
    ) -> R<Vec<CoreVal>> {
        parts
            .iter()
            .map(|(x, env)| self.value(x, env, st))
            .collect()
    }

    /// The parts TLC compares of the tuple `x` stands for, in evaluation order: the members of
    /// each nested tuple, through the names that stand for one, and any other expression whole.
    /// It evaluates none of them
    pub(super) fn tuple_parts(
        &mut self,
        x: &'a Expr,
        env: &Env<'a>,
        out: &mut Vec<(&'a Expr, Env<'a>)>,
    ) -> R<()> {
        if let ExprKind::Label(y) = &x.kind {
            return self.tuple_parts(y, env, out);
        }
        if let ExprKind::Tuple(xs) = &x.kind {
            return xs.iter().try_for_each(|y| self.tuple_parts(y, env, out));
        }
        if let ExprKind::Call(op, args) = &x.kind
            && args.is_empty()
            && let def = &self.input.program.ops[*op]
            && !def.rec_fn
            && !matches!(self.input.startup.memos.get(op.index()), Some(Some(_)))
        {
            return self.unfold(|s| s.tuple_parts(&def.body, &None, out));
        }
        if let ExprKind::Local(slot) = &x.kind {
            match lookup(env, *slot) {
                Some((Bound::Lazy(scoped), _)) => {
                    return self.tuple_parts(scoped.expr, &scoped.env, out);
                }
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.no_let_effects(def)?;
                    return self.unfold(|s| s.tuple_parts(&def.body, &at, out));
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => {}
            }
        }
        out.push((x, env.clone()));
        Ok(())
    }

    /// `[a]_v` as a value: `v` is compared only where `a` is false
    pub(in crate::pipeline::specialize) fn square(
        &mut self,
        a: &'a Expr,
        v: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let taken = self.truth(a, env, st, "an action")?;
        self.short(false, taken, |s| s.unchanged_value(v, env, st))
    }

    // equality and membership

    /// A module set can participate in a comparison without being enumerated
    pub(in crate::pipeline::specialize) fn comparison_value(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
    ) -> R<Comparison> {
        if module_set(e) {
            self.set_val(e, env, st)?;
            return Ok(Comparison::ModuleSet);
        }
        let value = self.value_by(e, env, st, d)?;
        if self.may_be_unlisted(st, e, env, &value) {
            return unsupported(DeclineRule::LazyValue, "a comparison with an unlisted set");
        }
        Ok(Comparison::Value(value))
    }

    /// Whether `item` equals `x`, TLC asking `item`
    pub(in crate::pipeline::specialize) fn compare_value(
        &mut self,
        item: Comparison,
        x: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match item {
            Comparison::Value(y) => self.eq(y, x, id),
            Comparison::ModuleSet
                if sorts::of(&x) == Sort::Model
                    && model_member(&x, self.types.typed()) == Some(false) =>
            {
                Ok(self.bool(false))
            }
            Comparison::ModuleSet if matches!(sorts::of(&x), Sort::Dynamic | Sort::Symbol) => {
                unsupported(
                    DeclineRule::VaryingShape,
                    "a module set compared with a value of varying kind",
                )
            }
            Comparison::ModuleSet => self.fail(
                FaultCause::EvalError,
                "Attempted to compare a module set with a non-overridden value".into(),
                id,
            ),
        }
    }

    pub(super) fn construction(
        &self,
        recursive: bool,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
    ) -> Constructor {
        Constructor::of(
            recursive,
            binds
                .iter()
                .map(|b| self.value_class(st, &b.set, env).always_reduces()),
        )
    }

    /// Whether TLC evaluates every entry of `c` under `target` before it reads the key
    pub(in crate::pipeline::specialize) fn built_before_key(
        &self,
        c: &super::super::apply::Constructor<'a>,
        target: FunctionTarget,
        st: &St,
    ) -> R<bool> {
        if c.recursive || target == FunctionTarget::KeepLazy {
            return Ok(false);
        }
        let class = |b: &'a Bind| self.value_class(st, &b.set, &c.env);
        if c.binds
            .iter()
            .any(|b| class(b).class.reduces() == Some(false))
        {
            return Ok(false);
        }
        if c.binds.iter().any(|b| !class(b).always_reduces()) {
            return unsupported(
                DeclineRule::LazyValue,
                "an initial predicate applying a function over a set TLC may not list",
            );
        }
        Ok(true)
    }

    /// `f[args]` with every entry of `f` evaluated first
    pub(in crate::pipeline::specialize) fn applied_built(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let built = self.value(f, env, st)?;
        let key = self.key(args, env, st, id)?.value;
        self.apply(built, key, id)
    }

    /// Whether the values of `a` and `b` are equal
    pub(super) fn equal(
        &mut self,
        [a, b]: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if self.clash(a, b, env, st)? {
            return self.fail(
                FaultCause::EvalError,
                "Attempted to compare a function over a value that is no set".into(),
                id,
            );
        }
        if module_set(b) && !module_set(a) {
            let x = self.value(a, env, st)?;
            let item = self.comparison_value(b, env, st, Demand::Value)?;
            return self.compare_value(item, x, id);
        }
        if let Some(equal) = self.equal_by_parts([a, b], env, st, id)? {
            return Ok(equal);
        }
        if let (ExprKind::Tuple(xs), ExprKind::Tuple(ys)) = (&a.kind, &b.kind)
            && let Some(equal) = self.equal_tuples([xs, ys], env, st, id)?
        {
            return Ok(equal);
        }
        self.held_entries([a, b], env, st)?;
        let same_kind = may_skip_listing_eq(self.form(st, a, env), self.form(st, b, env));
        let eq_demand = match same_kind {
            true => Demand::SameKind,
            false => Demand::Normalized,
        };
        // TLC evaluates both operands before equality forces a lazy function.
        // forcing happens outside the eager constructor's source wrapper
        let (x, y) = if let Some(c) = self.unbuilt(a, env, st)
            && !self.built_on_sets(&c, st)
        {
            self.forced_operands(&c, b, env, st, id)?
        } else {
            let quiet = !self.facts.effects.at(b.id()).any();
            let x = if quiet && !self.may_raise_non_eval(b, st, 16) {
                self.value_by(a, env, st, eq_demand)?
            } else if let Some(x) = self.or_declined(|s| s.value(a, env, st))? {
                x
            } else if quiet
                && (self.value_class(st, a, env).class.reduces() == Some(false)
                    || self.constructor(a, env).is_some())
            {
                for operand in [a, b] {
                    self.value_by(operand, env, st, Demand::Evaluated)?;
                }
                self.value_by(a, env, st, eq_demand)?
            } else {
                self.value(a, env, st)?
            };
            if sorts::of(&x) == Sort::Model && model_member(&x, self.types.typed()) == Some(false) {
                if let Some(c) = self.unbuilt(b, env, st)
                    && self.surely_unbuilt(&c, st)?
                {
                    return Ok(self.bool(false));
                }
                if self.target == FunctionTarget::Reduce
                    && self.constructor(b, env).is_some()
                    && self.quiet(b, st)
                {
                    self.value_by(b, env, st, Demand::Evaluated)?;
                    return Ok(self.bool(false));
                }
                if is_always_set(b) {
                    self.value_by(b, env, st, Demand::Evaluated)?;
                    return Ok(self.bool(false));
                }
            }
            let x_shape = self.shape(&x);
            let x_is_set = self.holds_sets(x_shape) == Some(true);
            if is_always_set(b) && !x_is_set && disjoint_value_class(&sorts::of(&x)).is_some() {
                self.value_by(b, env, st, Demand::Evaluated)?;
                return self.fail(
                    FaultCause::EvalError,
                    format!(
                        "Attempted to check equality of incompatible values ({:?} and a set)",
                        sorts::of(&x)
                    ),
                    id,
                );
            }
            if x_is_set && self.constructor(b, env).is_some() && self.quiet(b, st) {
                self.value_by(b, env, st, Demand::Evaluated)?;
                return self.fail(
                    FaultCause::EvalError,
                    "Attempted to check equality of a set and a function".into(),
                    id,
                );
            }
            // a model value is unequal to anything, whatever listing it would raise
            let b_demand = match x_is_set || !may_be_model(&x) {
                true => eq_demand,
                false => Demand::Value,
            };
            (x, self.value_by(b, env, st, b_demand)?)
        };
        // TLC lists both sets, unless it holds them in one lazy form, and compares their sizes
        // before any member
        if !same_kind && let Some(same_size) = self.same_size([&x, &y], id)? {
            return self.short(true, same_size, |s| {
                match s.known_sets_equal([a, b], [&x, &y], env, st, id)? {
                    Some(equal) => Ok(equal),
                    None => s.equal_values([a, b], [x, y], env, st, id),
                }
            });
        }
        self.equal_values([a, b], [x, y], env, st, id)
    }

    /// Whether `a = b` is surely TLC's evaluation error as it converts a function it cannot list
    /// the domain of. The left operand converts itself whatever the right one is, and the right
    /// one is converted for any left one but a model value
    fn clash(&mut self, a: &'a Expr, b: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
        if !self.raises_eval_alone(a, env, st)? || !self.raises_eval_alone(b, env, st)? {
            return Ok(false);
        }
        if self.unlistable(a, env, st)? {
            return Ok(true);
        }
        if let (ExprKind::Tuple(xs), ExprKind::Tuple(ys)) = (&a.kind, &b.kind) {
            // tuples of one length are compared from their first items on
            return match (xs.as_slice(), ys.as_slice()) {
                ([x, ..], [y, ..]) if xs.len() == ys.len() => self.clash(x, y, env, st),
                _ => Ok(false),
            };
        }
        if self.unlistable(b, env, st)? {
            return self.never_model(a, env, st);
        }
        // a literal compared with a value of another kind fails before any item is looked at
        for (held, other) in [(a, b), (b, a)] {
            let Some(items) = literal_items(held) else {
                continue;
            };
            for item in items {
                if self.unlistable(item, env, st)? {
                    return self.never_function(other, env, st);
                }
            }
        }
        Ok(false)
    }

    /// Whether `e` is surely a set, a number, a string or a Boolean
    fn never_function(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
        if is_always_set(e) {
            return Ok(true);
        }
        let v = self.or_declined(|s| s.value(e, env, st))?;
        let class = |v: &CoreVal| disjoint_value_class(&sorts::of(v));
        Ok(v.is_some_and(|v| matches!(class(&v), Some(0..=3))))
    }

    /// Whether `e` is surely no model value
    pub(in crate::pipeline::specialize) fn never_model(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<bool> {
        if matches!(e.kind, ExprKind::Tuple(_) | ExprKind::Record(_))
            || is_always_set(e)
            || self.constructor(e, env).is_some()
            || self.unlistable(e, env, st)?
        {
            return Ok(true);
        }
        let v = self.or_declined(|s| s.value(e, env, st))?;
        Ok(v.is_some_and(|v| !may_be_model(&v)))
    }

    /// Whether evaluating `e` raises at most an evaluation error, counting no entry of a function
    /// that is never built
    fn raises_eval_alone(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
        if self.quiet(e, st)
            || matches!(
                e.kind,
                ExprKind::Builtin(BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings, _)
            )
        {
            return Ok(true);
        }
        if let Some(items) = literal_items(e).or_else(|| Some(selected_item(e)?.0)) {
            return self.all_raise_eval_alone(items, env, st);
        }
        if let ExprKind::Except(f, updates) = &e.kind {
            return Ok(self.quiet_updates(updates, st) && self.raises_eval_alone(f, env, st)?);
        }
        self.unlistable(e, env, st)
    }

    /// [`Self::raises_eval_alone`] of each of `es`
    pub(in crate::pipeline::specialize) fn all_raise_eval_alone(
        &mut self,
        es: impl IntoIterator<Item = &'a Expr>,
        env: &Env<'a>,
        st: &St,
    ) -> R<bool> {
        for e in es {
            if !self.raises_eval_alone(e, env, st)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn quiet_updates(&self, updates: &'a [(Vec<PathEl>, Expr)], st: &St) -> bool {
        let quiet = |el: &'a PathEl| match el {
            PathEl::Idx(keys) => keys.iter().all(|key| self.quiet(key, st)),
            PathEl::Field(_) => true,
        };
        (updates.iter()).all(|(path, value)| path.iter().all(quiet) && self.quiet(value, st))
    }

    /// Whether `e` is a function TLC surely fails to convert, as it cannot list its domain, or
    /// one selected from a literal or updated. Evaluating `e` raises at most an evaluation error
    pub(in crate::pipeline::specialize) fn unlistable(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<bool> {
        if let ExprKind::Except(f, updates) = &e.kind {
            // TLC keeps the updates of a function it has not built beside it
            return Ok(self.quiet_updates(updates, st) && self.unlistable(f, env, st)?);
        }
        if let ExprKind::Local(slot) = &e.kind
            && let Some((Bound::Lazy(named), _)) = lookup(env, *slot)
        {
            return self.unlistable(named.expr, &named.env, st);
        }
        if let Some((items, at)) = selected_item(e) {
            return Ok(self.unlistable(items[at], env, st)?
                && self.all_raise_eval_alone(items, env, st)?);
        }
        let Some(c) = self.constructor(e, env) else {
            return Ok(false);
        };
        if !c.binds.iter().all(|b| self.quiet(&b.set, st))
            || !self.held_unbuilt(c.binds, &c.env, st)?
        {
            return Ok(false);
        }
        for b in c.binds {
            let listed = self.trial(|s| s.domain_set(&b.set, &c.env, st, Demand::Listed, None));
            match listed {
                Err(Halt::Fails(_)) => return Ok(true),
                Err(h @ Halt::Halted(_)) => return Err(h),
                Ok(_) | Err(Halt::Decline(_)) => {}
            }
        }
        Ok(false)
    }

    /// Whether the tuples of `xs` and of `ys` are equal, where the values of two items do not
    /// tell how TLC compares those: one is a function it keeps unbuilt, or a set it compares by
    /// the parts it keeps. TLC evaluates every item, compares the lengths and then the items in
    /// order up to two unequal ones
    fn equal_tuples(
        &mut self,
        [xs, ys]: [&'a [Expr]; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let items = || xs.iter().chain(ys);
        let mut kept = |x| {
            self.constructor(x, env).is_some() || self.inspected(x, env, st).lazy_parts().is_some()
        };
        if !items().any(&mut kept) || !items().all(|x| self.quiet(x, st)) {
            return Ok(None);
        }
        let mut values = Vec::with_capacity(xs.len() + ys.len());
        for x in items() {
            values.push((x, self.or_declined(|s| s.value(x, env, st))?));
        }
        let (left, right) = values.split_at(xs.len());
        let untold = |((x, v), (y, w)): (&(&'a Expr, Option<CoreVal>), &(_, Option<CoreVal>))| {
            let (Some(v), Some(w)) = (v, w) else {
                return true;
            };
            let unlisted =
                |s: &Self| s.may_be_unlisted(st, x, env, v) || s.may_be_unlisted(st, y, env, w);
            (self.compared(&sorts::of(v), &sorts::of(w), id, unlisted)).is_err()
        };
        if values.iter().all(|(_, v)| v.is_some()) && !left.iter().zip(right).any(untold) {
            return Ok(None);
        }
        for x in items() {
            self.value_by(x, env, st, Demand::Evaluated)?;
        }
        let mut equal = self.bool(xs.len() == ys.len());
        for (x, y) in xs.iter().zip(ys) {
            equal = self.short(true, equal, |s| s.equal([x, y], env, st, id))?;
        }
        Ok(Some(equal))
    }

    /// Converts the first entry of `a`, where it is a function over the domain of the function `b`
    /// and that entry is a function with no value of its own. TLC builds the outer functions, which
    /// converts no entry, and fails as it compares the first two
    fn held_entries(&mut self, [a, b]: [&'a Expr; 2], env: &Env<'a>, st: &St) -> R<()> {
        if !self.quiet(a, st) || !self.quiet(b, st) {
            return Ok(());
        }
        let (Some(f), Some(g)) = (self.constructor(a, env), self.constructor(b, env)) else {
            return Ok(());
        };
        for (x, c) in [(a, &f), (b, &g)] {
            if self.held_unbuilt(c.binds, &c.env, st)?
                && self.or_declined(|s| s.value(x, env, st))?.is_none()
            {
                for operand in [a, b] {
                    self.value_by(operand, env, st, Demand::Evaluated)?;
                }
                self.value_by(x, env, st, Demand::Normalized)?;
            }
        }
        let ([over], [also]) = (f.binds, g.binds) else {
            return Ok(());
        };
        if over.tuple || also.tuple || !self.built_on_sets(&f, st) || !self.built_on_sets(&g, st) {
            return Ok(());
        }
        let mut keys = Vec::new();
        for (set, env) in [(&over.set, &f.env), (&also.set, &g.env)] {
            match self.or_declined(|s| s.value(set, env, st))? {
                Some(CoreVal::Static(keys_of)) => keys.push(keys_of),
                Some(CoreVal::Dynamic(..)) | None => return Ok(()),
            }
        }
        let Some(key) = members(&keys[0]).and_then(|xs| xs.first().cloned()) else {
            return Ok(());
        };
        if keys[0] != keys[1] {
            return Ok(());
        }
        let [f_env, g_env] = [&f, &g]
            .map(|c| self.push_env(&c.env, vec![Bound::value(CoreVal::Static(key.clone()))]));
        if self.constructor(f.body, &f_env).is_none()
            || self.or_declined(|s| s.value(f.body, &f_env, st))?.is_some()
        {
            return Ok(());
        }
        for (body, env) in [(f.body, &f_env), (g.body, &g_env)] {
            self.value_by(body, env, st, Demand::Evaluated)?;
        }
        self.value_by(f.body, &f_env, st, Demand::Normalized)?;
        Ok(())
    }

    /// Whether two sets have as many members, where comparing those may fail
    fn same_size(&mut self, sets: [&CoreVal; 2], id: Option<ExprId>) -> R<Option<CoreVal>> {
        let fixed = sets.iter().all(|v| matches!(v, CoreVal::Static(_)));
        let [a, b] = sets.map(sorts::of);
        if !fixed && (!self.has_arena() || comparable(&a, &b, self.types)) {
            return Ok(None);
        }
        for set in sets {
            let shape = self.shape(set);
            if self.holds_sets(shape) != Some(true) {
                return Ok(None);
            }
        }
        let [x, y] = sets;
        let (x, y) = (self.set_count(x, id)?, self.set_count(y, id)?);
        self.eq(x, y, id).map(Some)
    }

    /// Whether two known sets of one size are equal, none where that depends on how TLC holds
    /// them
    fn known_sets_equal(
        &mut self,
        [a, b]: [&'a Expr; 2],
        sets: [&CoreVal; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let [CoreVal::Static(x), CoreVal::Static(y)] = sets else {
            return Ok(None);
        };
        if members(x).is_none() || members(y).is_none() {
            return Ok(None);
        }
        let equal = self.holding([a, b], env, st, |s| canon::eq(&s.told(), x, y));
        if matches!(equal, Err(CheckError::Decline(_))) {
            return Ok(None);
        }
        let equal = self.op(equal, id)?;
        Ok(Some(self.bool(equal)))
    }

    /// Whether evaluating `e` shows nothing and raises at most an evaluation error, the class of
    /// what listing or converting another operand raises, so that one may come first
    pub(in crate::pipeline::specialize) fn quiet(&self, e: &'a Expr, st: &St) -> bool {
        !self.facts.effects.at(e.id()).any() && !self.may_raise_non_eval(e, st, 16)
    }

    /// Whether evaluating `e` in `st` could raise a fault other than `EvalError`
    /// (`ModuleError`, `AssertFalse`, or `UndefinedIdent`), which would preempt a left-operand
    /// set-listing `EvalError` in `a = b` or an earlier element in `UNION { ... }`
    pub(in crate::pipeline::specialize) fn may_raise_non_eval(
        &self,
        e: &'a Expr,
        st: &St,
        depth: usize,
    ) -> bool {
        let rec = |x: &'a Expr| self.may_raise_non_eval(x, st, depth);
        match &e.kind {
            ExprKind::Lit(_) | ExprKind::Const(_) | ExprKind::Local(_) => false,
            ExprKind::Var(_) => !matches!(
                st.mode,
                Mode::State
                    | Mode::Next
                    | Mode::Witness
                    | Mode::View
                    | Mode::Step
                    | Mode::Atom
                    | Mode::Edge
            ),
            ExprKind::SetEnum(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Product(xs)
            | ExprKind::And(xs)
            | ExprKind::Or(xs) => xs.iter().any(rec),
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => fs.iter().any(|(_, x)| rec(x)),
            ExprKind::Not(x) | ExprKind::Label(x) | ExprKind::Field(x, _) => rec(x),
            ExprKind::Implies(a, b)
            | ExprKind::Equiv(a, b)
            | ExprKind::Eq(a, b)
            | ExprKind::Neq(a, b)
            | ExprKind::In(a, b)
            | ExprKind::NotIn(a, b)
            | ExprKind::FuncSet(a, b) => rec(a) || rec(b),
            ExprKind::If(c, a, b) => rec(c) || rec(a) || rec(b),
            ExprKind::Case(arms, other) => {
                arms.iter().any(|(p, x)| rec(p) || rec(x)) || other.as_deref().is_some_and(rec)
            }
            ExprKind::SetFilter(b, p) | ExprKind::Choose(b, p) => rec(&b.set) || rec(p),
            ExprKind::Let(group, body) => group.defs.iter().any(|d| rec(&d.body)) || rec(body),
            ExprKind::SetMap(body, binds)
            | ExprKind::Quant(_, binds, body)
            | ExprKind::FuncCons(binds, body) => binds.iter().any(|b| rec(&b.set)) || rec(body),
            ExprKind::Builtin(b, args) => {
                let listed = matches!(
                    b,
                    BuiltinId::Boolean
                        | BuiltinId::Union
                        | BuiltinId::Intersect
                        | BuiltinId::SetMinus
                        | BuiltinId::BigUnion
                        | BuiltinId::Subset
                        | BuiltinId::Subseteq
                        | BuiltinId::Range
                        | BuiltinId::Domain
                        | BuiltinId::Cardinality
                        | BuiltinId::IsFiniteSet
                        | BuiltinId::TlcEval
                        | BuiltinId::ColonGt
                        | BuiltinId::AtAt
                        | BuiltinId::Nat
                        | BuiltinId::IntSet
                        | BuiltinId::Strings
                        | BuiltinId::Seq
                );
                !listed || args.iter().any(rec)
            }
            ExprKind::Call(id, args) => {
                let op = &self.input.program.ops[*id];
                let constant = args.is_empty() && depth > 0 && op.params.is_empty() && !op.rec_fn;
                !constant || self.may_raise_non_eval(&op.body, st, depth - 1)
            }
            ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::CallLocal(..)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Except(..)
            | ExprKind::App(..)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => true,
        }
    }

    /// The function constructor `e` stands for, where TLC may still hold it unbuilt
    pub(super) fn unbuilt(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> Option<Lambda<'a>> {
        self.constructor(e, env).filter(|c| {
            !self
                .construction(c.recursive, c.binds, &c.env, st)
                .builds(self.target)
        })
    }

    /// Whether TLC holds `c` unbuilt whatever its domains hold, and evaluates no entry of it. They
    /// are evaluated here where it does
    fn surely_unbuilt(&mut self, c: &Lambda<'a>, st: &St) -> R<bool> {
        if self.held_unbuilt(c.binds, &c.env, st)? {
            return Ok(true);
        }
        let lazy = |b: &Bind| self.form(st, &b.set, &c.env).reduces() == Some(false);
        if !c.recursive && self.target == FunctionTarget::Reduce && !c.binds.iter().any(lazy) {
            return Ok(false);
        }
        self.bind_sets(c.binds, &c.env, st, Demand::Value, None)?;
        Ok(true)
    }

    /// Whether `a` and `b` are equal where TLC keeps both as lazy sets of one class. It compares
    /// two powersets by what they are powersets of, which neither has to be a set, and any other
    /// two by whether each is empty and then part by part
    fn equal_by_parts(
        &mut self,
        sides: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let [a, b] = sides.map(|e| self.inspected(e, env, st).lazy_parts());
        let (Some(a), Some(b)) = (a, b) else {
            return Ok(None);
        };
        // the sets TLC tests for being empty, in order, the pairs it then compares, and its answer
        // where all of those are equal
        let (tested, pairs, rest) = match (a, b) {
            (LazyParts::Subset(a), LazyParts::Subset(b)) => {
                let [x, y] = [self.lazy_part(a, st)?, self.lazy_part(b, st)?];
                self.compared(&sorts::of(&x.0), &sorts::of(&y.0), id, |_| false)?;
                return self.equal_parts([x, y], st, id).map(Some);
            }
            (LazyParts::Functions(a), LazyParts::Functions(b)) => {
                let ([d, r], [e, s]) = (a, b);
                let [d, r] = [self.lazy_part(d, st)?, self.lazy_part(r, st)?];
                let [e, s] = [self.lazy_part(e, st)?, self.lazy_part(s, st)?];
                let tested = vec![
                    [vec![d.0.clone()], vec![e.0.clone()]],
                    [vec![r.0.clone()], vec![s.0.clone()]],
                ];
                (tested, vec![[d, e], [r, s]], true)
            }
            (LazyParts::Tuples(a), LazyParts::Tuples(b)) => {
                let a = self.lazy_parts(a, st)?;
                let b = self.lazy_parts(b, st)?;
                let tested = vec![[&a, &b].map(|xs| xs.iter().map(|x| x.0.clone()).collect())];
                match a.len() == b.len() {
                    true => {
                        let pairs = a.into_iter().zip(b).map(|(a, b)| [a, b]);
                        (tested, pairs.collect(), true)
                    }
                    false => (tested, Vec::new(), false),
                }
            }
            (LazyParts::Records(a), LazyParts::Records(b)) => {
                let mut sides = Vec::with_capacity(2);
                for fields in [a, b] {
                    let (names, sets): (Vec<_>, Vec<_>) = fields.into_iter().unzip();
                    let names = (names.into_iter())
                        .map(|n| self.ranked_name(self.input.program.names.text(n)))
                        .collect::<R<Vec<_>>>()?;
                    let sets = self.lazy_parts(sets, st)?;
                    sides.push(ranked_fields(names.into_iter().zip(sets).collect())?);
                }
                let tested = vec![[0, 1].map(|i: usize| {
                    sides[i]
                        .iter()
                        .map(|(_, x)| x.0.clone())
                        .collect::<Vec<_>>()
                })];
                let [a, b] = [&sides[0], &sides[1]];
                let (m, n) = (a.iter().count(), b.iter().count());
                // TLC compares the sets of each name before it looks at the next name
                let pairs: Vec<_> = (a.iter().zip(b.iter()))
                    .filter(|_| m == n)
                    .take_while(|((m, _), (n, _))| m == n)
                    .map(|((_, a), (_, b))| [a.clone(), b.clone()])
                    .collect();
                let same = m == n && pairs.len() == m;
                (tested, pairs, same)
            }
            (
                LazyParts::Subset(_)
                | LazyParts::Functions(_)
                | LazyParts::Tuples(_)
                | LazyParts::Records(_),
                _,
            ) => return Ok(None),
        };
        self.by_parts(tested.into(), (pairs, rest), st, id)
            .map(Some)
    }

    /// The first set of `tested` that is empty on one side decides, then the first of the `pairs`
    /// whose sides differ, and then `rest`
    fn by_parts(
        &mut self,
        mut tested: VecDeque<[Vec<CoreVal>; 2]>,
        (pairs, rest): (Vec<[Part<'a>; 2]>, bool),
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some([a, b]) = tested.pop_front() {
            let a = self.any_empty(&a, id)?;
            let b = self.any_empty(&b, id)?;
            let other = b.clone();
            return self.cond(
                a,
                |_| Ok(b),
                |s| {
                    let differ = s.bool(false);
                    s.cond(
                        other,
                        |_| Ok(differ),
                        |s| s.by_parts(tested, (pairs, rest), st, id),
                    )
                },
            );
        }
        let mut equal = self.bool(true);
        for pair in pairs {
            equal = self.short(true, equal, |s| s.equal_parts(pair, st, id))?;
        }
        self.short(true, equal, |s| Ok(s.bool(rest)))
    }

    fn lazy_part(&mut self, (e, env): (&'a Expr, Env<'a>), st: &St) -> R<Part<'a>> {
        Ok((self.value(e, &env, st)?, e, env))
    }

    fn lazy_parts(&mut self, parts: Vec<(&'a Expr, Env<'a>)>, st: &St) -> R<Vec<Part<'a>>> {
        parts.into_iter().map(|p| self.lazy_part(p, st)).collect()
    }

    fn equal_parts(&mut self, [a, b]: [Part<'a>; 2], st: &St, id: Option<ExprId>) -> R<CoreVal> {
        let held = [&a, &b].map(|(_, e, env)| self.held(st, e, env));
        self.holding_all(held, |s| s.eq(a.0, b.0, id))
    }

    /// Whether TLC builds `c` at once where each of its domains is a set
    fn built_on_sets(&self, c: &Lambda<'a>, st: &St) -> bool {
        let reduced = |b: &Bind| self.form(st, &b.set, &c.env).reduces() == Some(true);
        Constructor::of(c.recursive, c.binds.iter().map(reduced)).builds(self.target)
    }

    /// The function `c`, built once the other operand `b` is evaluated, and that operand
    fn forced_operands(
        &mut self,
        c: &Lambda<'a>,
        b: &'a Expr,
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<(CoreVal, CoreVal)> {
        let walked = match self.quiet(b, st) {
            true => Demand::Listed,
            false => Demand::Value,
        };
        let sets = self.bind_sets(c.binds, &c.env, st, walked, id)?;
        let y = self.value(b, env, st)?;
        if !sorts::of(&y).is_function() {
            return unsupported(
                DeclineRule::LazyValue,
                "a lazy function compared to a possible non-function",
            );
        }
        let Some(keys) = all_static(&sets) else {
            return unsupported(
                DeclineRule::LazyValue,
                "lazy function equality with varying domains",
            );
        };
        let entry = (TupleWidth::AtLeast, self.raising);
        let x = self.function_entries(c.binds, c.body, &c.env, st, &keys, entry)?;
        Ok((x, y))
    }

    /// Whether `x` and `y`, the values of `a` and `b`, are equal
    fn equal_values(
        &mut self,
        [a, b]: [&'a Expr; 2],
        [x, y]: [CoreVal; 2],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.compared(&sorts::of(&x), &sorts::of(&y), id, |s| {
            s.may_be_unlisted(st, a, env, &x) || s.may_be_unlisted(st, b, env, &y)
        })?;
        if comparable(&sorts::of(&x), &sorts::of(&y), self.types) {
            return self.eq(x, y, id);
        }
        self.holding([a, b], env, st, |s| s.eq(x, y, id))
    }

    /// TLC's `a = b`
    pub(in crate::pipeline::specialize) fn eq(
        &mut self,
        a: CoreVal,
        b: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            let equal = self.op(canon::eq(&self.told(), x, y), id)?;
            return Ok(self.bool(equal));
        }
        match self.compares(&a, &b) {
            Compared::Never => return Ok(self.bool(false)),
            // listing the possibilities proves equality can hold, but does not
            // make a tuple's other elements fit the literal's register sort
            Compared::Sometimes => {
                if self.has_arena()
                    && !comparable(&sorts::of(&a), &sorts::of(&b), self.types)
                    && !self.same_register(&a, &b)
                {
                    return self.whole_eq([a, b], id);
                }
            }
            Compared::Unknown => {
                let (sa, sb) = (sorts::of(&a), sorts::of(&b));
                if let (Some(ca), Some(cb)) = (disjoint_value_class(&sa), disjoint_value_class(&sb))
                    && ca != cb
                {
                    return self.fail(
                        FaultCause::EvalError,
                        format!(
                            "Attempted to check equality of incompatible values ({sa:?} and {sb:?})"
                        ),
                        id,
                    );
                }
                if !comparable(&sa, &sb, self.types) {
                    if !self.has_arena() {
                        return mixed(
                            id,
                            format!(
                                "an equality of a {sa:?} with a {sb:?}, which TLC may answer by \
                             receiver"
                            ),
                        );
                    }
                    if !self.same_register(&a, &b) {
                        return self.whole_eq([a, b], id);
                    }
                }
            }
        }
        if let Some(keys) = self.updated_keys(&a, &b) {
            let mut same = self.bool(true);
            for key in keys {
                let x = self.apply(a.clone(), CoreVal::Static(key.clone()), id)?;
                let y = self.apply(b.clone(), CoreVal::Static(key), id)?;
                let here = self.eq(x, y, id)?;
                same = self.connect(true, same, here);
            }
            return Ok(same);
        }
        Ok(self.bind(CoreExpr::Binary(CoreBinOp::Eq, a, b), Sort::Bool))
    }

    pub(super) fn known_domain(&mut self, f: &CoreVal) -> Option<CanonValue> {
        let shape = self.shape(f);
        let keys = self.shapes.builtin(BuiltinId::Domain, &[shape]);
        self.shapes.known(keys).cloned()
    }

    /// TLC's element-wise equality between a fixed-length tuple `a` and a tuple or sequence `b`,
    /// checking length first and short-circuiting on the first unequal element
    pub(super) fn tuple_eq(&mut self, a: CoreVal, b: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let len_a = match (&a, sorts::of(&a)) {
            (_, Sort::Tuple(xs)) => xs.len(),
            (CoreVal::Static(c), _) => match c.node() {
                Node::Seq(xs) => xs.len(),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Unsorted(_)
                | Node::Rec(_)
                | Node::Fun(_) => return self.eq(a, b, id),
            },
            _ => return self.eq(a, b, id),
        };
        if let Sort::Tuple(ys) = sorts::of(&b)
            && ys.len() != len_a
        {
            return Ok(self.bool(false));
        }
        let same_len = match sorts::of(&b) {
            Sort::Tuple(_) => self.bool(true),
            Sort::Seq(_) => {
                let lb = self.length(&b, id)?;
                let la = self.int(len_a)?;
                self.eq(lb, la, id)?
            }
            Sort::Bottom
            | Sort::Bool
            | Sort::Int
            | Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Set(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. }
            | Sort::Dynamic => return self.eq(a, b, id),
        };
        self.short(true, same_len, |s| {
            let mut acc = s.bool(true);
            for i in 1..=len_a {
                acc = s.short(true, acc, |s| {
                    let idx = s.int(i)?;
                    let ea = s.apply(a.clone(), idx.clone(), id)?;
                    let eb = s.apply(b.clone(), idx, id)?;
                    s.eq(ea, eb, id)
                })?;
            }
            Ok(acc)
        })
    }

    /// `x \in set` for an evaluated set
    pub(in crate::pipeline::specialize) fn contains(
        &mut self,
        x: CoreVal,
        set: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(a), CoreVal::Static(b)) = (&x, &set) {
            let r = ops::mem::<_, OpError>(&self.told(), a, b);
            let r = self.op(r, id)?;
            return Ok(self.bool(r));
        }
        if let CoreVal::Static(b) = &set
            && members(b).is_some_and(|m| m.is_empty())
        {
            return Ok(self.bool(false));
        }
        if let CoreVal::Static(b) = &set
            && let Some((lo, hi)) = run(b)
            && sorts::of(&x) == Sort::Int
        {
            let (lo, hi) = (self.tree.int(lo), self.tree.int(hi));
            let above = self.compare(CoreBinOp::Ge, x.clone(), CoreVal::Static(lo), id)?;
            let below = self.compare(CoreBinOp::Le, x, CoreVal::Static(hi), id)?;
            return Ok(self.connect(true, above, below));
        }
        if let Some(held) = self.contains_all(&x, &set) {
            return Ok(self.bool(held));
        }
        let ss = sorts::of(&set);
        if self.has_arena()
            && (ss == Sort::Dynamic
                || matches!(&ss, Sort::Set(e) if !comparable(&sorts::of(&x), e, self.types)))
        {
            return self.on_arena(ArenaOp::In, [x, set], id);
        }
        if !matches!(ss, Sort::Set(_)) {
            return match ss {
                Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. } => self.fail(
                    FaultCause::EvalError,
                    "Attempted to test membership in a value that is not a set".into(),
                    id,
                ),
                Sort::Bottom | Sort::Dynamic | Sort::Set(_) => unsupported(
                    DeclineRule::OperandSort,
                    "membership in a value whose sort is no set",
                ),
            };
        }
        if !comparable(&sorts::of(&x), &sorts::elem(&ss), self.types) {
            return mixed(
                id,
                "membership of a value of another sort than the set's members".into(),
            );
        }
        Ok(self.bind(CoreExpr::Binary(CoreBinOp::In, x, set), Sort::Bool))
    }

    pub(in crate::pipeline::specialize) fn subseteq(
        &mut self,
        a: CoreVal,
        b: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(x), CoreVal::Static(y)) = (&a, &b) {
            if self.raising == super::super::Raising::Unordered {
                // a member TLC may test before one outside has to be tested too
                let mut inside = true;
                for member in self.set_members(x, id)? {
                    inside &= self.op(ops::mem::<_, OpError>(&self.told(), member, y), id)?;
                }
                return Ok(self.bool(inside));
            }
            let r = ops::is_subseteq::<_, OpError>(&self.told(), x, y);
            let r = self.op(r, id)?;
            return Ok(self.bool(r));
        }
        let (sa, sb) = (sorts::of(&a), sorts::of(&b));
        if !matches!(sa, Sort::Set(_) | Sort::Dynamic | Sort::Bottom) {
            return self.fail(
                FaultCause::EvalError,
                "Attempted to evaluate an expression of form S \\subseteq T, but S was not \
                 enumerable."
                    .into(),
                id,
            );
        }
        // TLC finds each member of a set equal to itself; only skip runtime checks when both
        // sides are statically known sets
        if matches!(sa, Sort::Set(_))
            && matches!(sb, Sort::Set(_))
            && (a == b || self.within(&a, &b))
        {
            return Ok(self.bool(true));
        }
        if self.has_arena()
            && (sa == Sort::Dynamic
                || sb == Sort::Dynamic
                || !matches!(sb, Sort::Set(_))
                || !comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types))
        {
            return self.on_arena(ArenaOp::SubsetEq, [a, b], id);
        }
        if !matches!(sa, Sort::Set(_))
            || !matches!(sb, Sort::Set(_))
            || !comparable(&sorts::elem(&sa), &sorts::elem(&sb), self.types)
        {
            return mixed(
                id,
                "a subset test of sets whose members TLC may compare by receiver".into(),
            );
        }
        Ok(self.bind(CoreExpr::Binary(CoreBinOp::SubsetEq, a, b), Sort::Bool))
    }

    /// An integer comparison, with the error of TLC's module for an operand of another kind
    pub(in crate::pipeline::specialize) fn compare(
        &mut self,
        op: CoreBinOp,
        a: CoreVal,
        b: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let a = self.integer(a, FaultCause::ModuleError, id)?;
        let b = self.integer(b, FaultCause::ModuleError, id)?;
        if let (Some(x), Some(y)) = (static_int(&a), static_int(&b)) {
            let r = match op {
                CoreBinOp::Lt => x < y,
                CoreBinOp::Le => x <= y,
                CoreBinOp::Gt => x > y,
                CoreBinOp::Ge => x >= y,
                CoreBinOp::Eq
                | CoreBinOp::Ne
                | CoreBinOp::Add
                | CoreBinOp::Sub
                | CoreBinOp::Mul
                | CoreBinOp::Bit(_)
                | CoreBinOp::Div
                | CoreBinOp::Mod
                | CoreBinOp::Pow
                | CoreBinOp::Range
                | CoreBinOp::In
                | CoreBinOp::SubsetEq
                | CoreBinOp::Append
                | CoreBinOp::Concat
                | CoreBinOp::Apply
                | CoreBinOp::And
                | CoreBinOp::Or => {
                    return unsupported(
                        DeclineRule::UnprovenOperation,
                        "an integer comparison of another operator",
                    );
                }
            };
            return Ok(self.bool(r));
        }
        Ok(self.bind(CoreExpr::Binary(op, a, b), Sort::Bool))
    }

    /// `v` as an integer, TLC's error of `cause` for a value of another kind: a method that
    /// tests its operand raises its module's own error, and one that only casts it fails in
    /// Java, which TLC reports as an error of its evaluator
    pub(in crate::pipeline::specialize) fn integer(
        &mut self,
        v: CoreVal,
        cause: FaultCause,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match &v {
            CoreVal::Static(c) => match c.node() {
                Node::Int(_) => Ok(v),
                Node::Bool(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Unsorted(_)
                | Node::Seq(_)
                | Node::Rec(_)
                | Node::Fun(_) => self.fail(
                    cause,
                    "A value that is no integer was used as an integer".into(),
                    id,
                ),
            },
            CoreVal::Dynamic(_, Sort::Int) => Ok(v),
            CoreVal::Dynamic(_, Sort::Dynamic) if self.has_arena() => {
                let label = "A value that is no integer was used as an integer".to_owned();
                Ok(self.of_kind(v, Sort::Int, (cause, label), id))
            }
            CoreVal::Dynamic(_, Sort::Bottom) => self.no_value("an arithmetic operand", id),
            CoreVal::Dynamic(_, Sort::Dynamic) => unsupported(
                DeclineRule::VaryingShape,
                "an arithmetic operand whose shape varies across states",
            ),
            CoreVal::Dynamic(
                _,
                Sort::Bool
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Variants(_)
                | Sort::Function { .. },
            ) => self.fail(
                cause,
                "A value that is no integer was used as an integer".into(),
                id,
            ),
        }
    }

    /// The key test of a function TLC may hold as a lambda or a graph, where no test of `k`
    /// against its domain can raise, so both answer alike. The keys of `f` do not show an empty
    /// part of a lambda's domain that `k` is tested against ([`Self::lose_parts`])
    pub(super) fn agreed_keys(
        &mut self,
        kind: FuncKind,
        f: &CoreVal,
        k: &CoreVal,
    ) -> Option<GraphKeys> {
        if kind == FuncKind::LazyListed {
            return Some(GraphKeys::Listed);
        }
        let agreed = match (sorts::of(f), sorts::of(k)) {
            // a list, an interval, a tuple and a lambda all find an integer by its value
            (Sort::Seq(_) | Sort::Tuple(_), Sort::Int) => true,
            // and a list, a record and a lambda a string
            (Sort::Record(_) | Sort::Variants(_), Sort::Str) => true,
            (Sort::Function { dom, .. }, Sort::Int) => *dom == Sort::Int,
            (Sort::Function { dom, .. }, Sort::Set(_) | Sort::Model | Sort::Bool) => {
                matches!(kind, FuncKind::Lazy | FuncKind::NonInterval) && self.keyed_alike(k, &dom)
            }
            _ => false,
        };
        if !agreed || self.parts_lost {
            return None;
        }
        self.tested_untold = true;
        Some(GraphKeys::Mixed)
    }

    /// Whether TLC finds the key `k` among those of sort `dom` by value alone
    pub(super) fn keyed_alike(&self, k: &CoreVal, dom: &Sort) -> bool {
        comparable(&sorts::of(k), dom, self.types)
    }
}

/// Whether `a = b` could match one of TLC's structural same-kind shortcuts
/// (`SubsetValue`, `SetOfFcnsValue`, `SetOfRcdsValue`, `SetOfTuplesValue`), where a nested
/// `SUBSET V` is compared structurally without listing `V`
fn may_skip_listing_eq(a: SetClass, b: SetClass) -> bool {
    let structural = |c: SetClass| match c {
        SetClass::Lazy(LazyForm::Subset | LazyForm::Product) => Some(c),
        SetClass::Unknown => None,
        SetClass::Enumerated
        | SetClass::Interval
        | SetClass::Reduced
        | SetClass::Lazy(
            LazyForm::Union
            | LazyForm::BigUnion
            | LazyForm::Intersect
            | LazyForm::Difference
            | LazyForm::Filter
            | LazyForm::Infinite,
        ) => Some(SetClass::Enumerated),
    };
    match (structural(a), structural(b)) {
        (Some(SetClass::Enumerated), _) | (_, Some(SetClass::Enumerated)) => false,
        (Some(x), Some(y)) => x == y,
        (None, _) | (_, None) => true,
    }
}

/// Whether a value of sort `s` may be a model value
pub(in crate::pipeline::specialize) fn may_be_model(v: &CoreVal) -> bool {
    let sort = match v {
        CoreVal::Static(c) => return matches!(c.node(), Node::Model(_)),
        CoreVal::Dynamic(_, sort) => sort,
    };
    match sort {
        Sort::Model | Sort::Symbol | Sort::Dynamic | Sort::Bottom => true,
        Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Set(_)
        | Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. } => false,
    }
}

/// Values TLC may compare only by their Java class
pub(in crate::pipeline::specialize) fn mixed<T>(expr: Option<ExprId>, why: String) -> R<T> {
    Err(Halt::Decline(crate::pipeline::admission::Decline::path(
        TrapReason::MixedKinds,
        DeclineReason::IdentitySensitive {
            op: None,
            expr,
            why,
        },
    )))
}

/// The items of a tuple or record written out
fn literal_items(e: &Expr) -> Option<Vec<&Expr>> {
    if let ExprKind::Record(fields) = &e.kind {
        return Some(fields.iter().map(|(_, x)| x).collect());
    }
    let ExprKind::Tuple(xs) = &e.kind else {
        return None;
    };
    Some(xs.iter().collect())
}

/// Disjoint TLC value classes whose equality always raises `EvalError` regardless of receiver
/// order (excluding `Model`, `Dynamic`, and `Bottom`)
pub(in crate::pipeline::specialize) fn disjoint_value_class(s: &Sort) -> Option<u8> {
    match s {
        Sort::Bool => Some(0),
        Sort::Int => Some(1),
        Sort::Str => Some(2),
        Sort::Set(_) => Some(3),
        Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. } => Some(4),
        Sort::Bottom | Sort::Symbol | Sort::Model | Sort::Dynamic => None,
    }
}

/// Whether TLC compares values of sorts `a` and `b` by value alone, with no error a receiver
/// could raise: only where both have one shape, and model values are compared only with model
/// values and only when no two can have types of their own (`A_1` and `B_1`), which fail to compare
pub(in crate::pipeline::specialize) fn comparable(a: &Sort, b: &Sort, types: ModelTypes) -> bool {
    let j = sorts::join(a, b);
    !sorts::has_dynamic(&j) && !(types.clash() && contains_model(&j))
}

pub(in crate::pipeline::specialize) enum Comparison {
    ModuleSet,
    Value(CoreVal),
}

/// Whether a sort holds model values anywhere
pub(in crate::pipeline::specialize) fn contains_model(s: &Sort) -> bool {
    match s {
        Sort::Symbol | Sort::Model | Sort::Dynamic => true,
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str => false,
        Sort::Set(e) | Sort::Seq(e) => contains_model(e),
        Sort::Tuple(xs) => xs.iter().any(contains_model),
        Sort::Variants(rows) => rows.iter().any(|fs| fs.values().any(contains_model)),
        Sort::Record(fs) => fs.values().any(contains_model),
        Sort::Function { dom, range } => contains_model(dom) || contains_model(range),
    }
}
