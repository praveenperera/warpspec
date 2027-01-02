//! Membership and inclusion, tested against the form of the set without building it where TLC
//! builds none

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};
use warpspec_value::canon::{self, CanonValue, Node};

use super::super::env::{Bound, Callable, Env, Scoped, Source, lookup};
use super::super::kinds::one_empty;
use super::super::operand::Reads;
use super::super::value::{Demand, mixed};
use super::super::varying::varies;
use super::super::{
    MAX_UNROLL, R, Raising, Spec, St, members, model_member, sorts, static_bool, unsupported,
};
use super::choice::{Arm, Choice};
use super::filter::stmts_pure;
use super::stream::Stream;
use super::structure::RecordNames;
use super::walk::Asked;
use super::{SetVal, Tested};
use crate::pipeline::analysis::{FuncKind, LazyForm, SetClass, Shape};
use crate::pipeline::core_ir::{
    ArenaOp, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Domain, FoldPlan, FoldSource, IterPlan, SetOp,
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
        if let Some(choice) = self.unsettled_choice(left, env, st)? {
            return self.choice_subset_of(&choice, (right, env), st, id);
        }
        self.settled_subset_of((left, env), (right, env), st, id)
    }

    /// Each branch of an `IF` between sets TLC holds in different forms, tested in its own
    fn choice_subset_of(
        &mut self,
        choice: &Choice<'a>,
        right: (&'a Expr, &Env<'a>),
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match choice.first() {
            Arm::Tested { test, set, rest } => {
                let test = self.truth(test, &choice.env, st, choice.what())?;
                self.cond(
                    test,
                    |s| s.settled_subset_of((set, &choice.env), right, st, id),
                    |s| s.choice_subset_of(&rest, right, st, id),
                )
            }
            Arm::Other(set) => self.settled_subset_of((set, &choice.env), right, st, id),
            Arm::None(case) => self.no_case(case),
        }
    }

    pub(super) fn settled_subset_of(
        &mut self,
        (left, env): (&'a Expr, &Env<'a>),
        (right, right_env): (&'a Expr, &Env<'a>),
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let Some(inside) = self.wide_subset_of((left, env), (right, right_env), st, id)? {
            return Ok(inside);
        }
        let left_val = match self.or_declined(|s| s.listed(left, env, st))? {
            Some(v) => v,
            None => {
                if let Some(set) = self.loose_members(left, env, st)? {
                    let kind = self.member_func_kind(st, left, env);
                    let target = self.set_val(right, right_env, st)?;
                    let Some(xs) = self.listed_loosely(set, Asked::First, id)? else {
                        return unsupported(
                            DeclineRule::LazyValue,
                            "a subset test that may end before TLC's error",
                        );
                    };
                    let held = [self.held(st, left, env), self.held(st, right, right_env)];
                    return self
                        .holding_all(held, |s| s.loose_subset_of(&xs, (&target, kind), st, id));
                }
                self.listed(left, env, st)?
            }
        };
        if !self.sorts_when_tested(st, right, right_env) {
            return self.listed_subset_of((left, env, left_val), (right, right_env), st, id);
        }
        self.value_by(right, right_env, st, Demand::Evaluated)?;
        let left_val = self.enumerable(left_val, id)?;
        let empty = self.is_empty_set(&left_val, id)?;
        self.cond(
            empty,
            |s| Ok(s.bool(true)),
            |s| s.listed_subset_of((left, env, left_val.clone()), (right, right_env), st, id),
        )
    }

    /// Whether TLC keeps `e` as a `UNION` lazily, whose sets it sorts only once it tests a
    /// member, where sorting them may fail
    pub(in crate::pipeline::specialize) fn sorts_when_tested(
        &self,
        st: &St,
        e: &'a Expr,
        env: &Env<'a>,
    ) -> bool {
        self.form(st, e, env) == SetClass::Lazy(LazyForm::BigUnion)
            && !self.facts.effects.at(e.id()).any()
    }

    /// [`Self::subset_of`] of the set `left_val` the expression `left` gives
    fn listed_subset_of(
        &mut self,
        (left, env, left_val): (&'a Expr, &Env<'a>, CoreVal),
        (right, right_env): (&'a Expr, &Env<'a>),
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let known = self.computed_val(st, left, env, &left_val);
        let elem_kind = self.member_func_kind(st, left, env);
        let tested = self.tested_from(left, env, st, Source::MemberOf);
        let target = self.set_val(right, right_env, st)?.testing(&tested);
        // TLC evaluates both operands, then fails on a left one it cannot list before any test
        let left_val = self.enumerable(left_val, id)?;
        let pure_right = !self.facts.effects.at(right.id()).any();
        // A set with at most one member has only one enumeration order
        let order_known = known || (self.one_at_most(&left_val) && pure_right);
        let held = [self.held(st, left, env), self.held(st, right, right_env)];
        let outer = std::mem::replace(&mut self.unlisted, !known);
        // the set on the left tests each member, so its handler wraps what a test raises
        let r = self.raising(self.raising.source_demoted(), |s| {
            s.each_choice(&target, &|s, target| {
                let member = sorts::elem(&sorts::of(&left_val));
                let test = |s: &mut Self| match &left_val {
                    CoreVal::Static(xs) if !order_known && pure_right => {
                        let xs = s.set_members(xs, id)?;
                        s.scanned(xs.len(), false, id, |s, i| {
                            s.member(CoreVal::Static(xs[i].clone()), target, elem_kind, st, id)
                        })
                    }
                    CoreVal::Static(_) | CoreVal::Dynamic(..) => {
                        s.order_free(order_known, id, |s| {
                            s.all_members(left_val.clone(), target, elem_kind, st, id)
                        })
                    }
                };
                match target.compares_all(&member, s.types) {
                    true => test(s),
                    false => s.holding_all(held, test),
                }
            })
        });
        self.unlisted = outer;
        r
    }

    /// Whether each of `xs`, members in no known order, is in `target`
    fn loose_subset_of(
        &mut self,
        xs: &[CanonValue],
        (target, kind): (&SetVal<'a>, FuncKind),
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let outer = std::mem::replace(&mut self.unlisted, true);
        let r = self.raising(self.raising.source_demoted(), |s| {
            s.each_choice(target, &|s, target| {
                s.scanned(xs.len(), false, id, |s, i| {
                    s.member(CoreVal::Static(xs[i].clone()), target, kind, st, id)
                })
            })
        });
        self.unlisted = outer;
        r
    }

    /// What `walk` makes of the set `target` chooses. TLC chose it before the walk, so each choice
    /// has a walk of its own, which may fail in every order where that of another does not
    pub(super) fn each_choice(
        &mut self,
        target: &SetVal<'a>,
        walk: &dyn Fn(&mut Self, &SetVal<'a>) -> R<CoreVal>,
    ) -> R<CoreVal> {
        match target {
            SetVal::Either { test, yes, no } => self.cond(
                test.clone(),
                |s| s.each_choice(yes, walk),
                |s| s.each_choice(no, walk),
            ),
            SetVal::Untold { .. }
            | SetVal::Unsettled(_)
            | SetVal::Doubtful(_)
            | SetVal::Value(_)
            | SetVal::Listed(_)
            | SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Interval(..)
            | SetVal::Sequences(_)
            | SetVal::Subset(_)
            | SetVal::FuncSet(..)
            | SetVal::RecordSet(_)
            | SetVal::Product(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::Filter { .. }
            | SetVal::Sourced(_) => walk(self, target),
        }
    }

    /// Whether TLC fails looking for `x` in `set` in whatever order it holds the members: no
    /// member is of the kind of `x`, and one is neither that nor a model value
    fn of_another_kind(&self, x: &CoreVal, set: &CoreVal) -> bool {
        let CoreVal::Static(set) = set else {
            return false;
        };
        let (Some(kind), Some(xs)) = (sorts::kind_of(x), members(set)) else {
            return false;
        };
        let mut kinds = xs.iter().filter_map(sorts::kind_of_value).peekable();
        kinds.peek().is_some() && kinds.all(|k| k != kind)
    }

    /// Whether TLC fails looking for `x` among `values` in whatever order it holds them, as
    /// [`Self::of_another_kind`] tells of a set. Declines where it may fail in some order only
    fn fails_in_any_order(&self, x: &CoreVal, values: &[CoreVal], id: Option<ExprId>) -> R<bool> {
        let compares = |v: &CoreVal| match (x, v) {
            (CoreVal::Static(x), CoreVal::Static(v)) => canon::eq(self.tree, x, v).is_ok(),
            (CoreVal::Dynamic(..), _) | (_, CoreVal::Dynamic(..)) => {
                self.settles(&sorts::of(x), &sorts::of(v))
            }
        };
        if values.iter().all(compares) {
            return Ok(false);
        }
        let other = |v: &CoreVal| match (sorts::kind_of(x), v) {
            (None, _) | (_, CoreVal::Dynamic(..)) => false,
            (Some(kind), CoreVal::Static(v)) => sorts::kind_of_value(v) != Some(kind),
        };
        if values.iter().all(other) {
            return Ok(true);
        }
        mixed(
            id,
            "membership in an enumeration of several kinds whose order is not told".into(),
        )
    }

    /// Whether every member `op` tests is of another kind than those it tests it against
    pub(in crate::pipeline::specialize) fn each_of_another_kind(
        &self,
        op: SetOp,
        a: &CoreVal,
        b: &CoreVal,
    ) -> bool {
        match (op, a) {
            // `SetCupValue` lists its operands and tests nothing
            (SetOp::Union, _) | (_, CoreVal::Dynamic(..)) => false,
            (SetOp::Intersect | SetOp::Difference, CoreVal::Static(a)) => {
                members(a).is_some_and(|xs| {
                    !xs.is_empty()
                        && (xs.iter()).all(|x| self.of_another_kind(&CoreVal::Static(x.clone()), b))
                })
            }
        }
    }

    /// What the syntax tells of the value of `e`, or of its members, which come `from` it
    pub(super) fn tested_from(
        &self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        from: fn(Scoped<'a>) -> Source<'a>,
    ) -> Tested<'a> {
        Tested {
            from: from(Scoped {
                expr: e,
                env: env.clone(),
            }),
            empties_convert: self.form_scope(st).empties_convert(self.input, e, env),
        }
    }

    /// Whether `x`, a member of the set a `\cap` or `\` lists, is in the other operand `target`:
    /// the listed set runs the test, so its handler wraps what the test raises
    pub(in crate::pipeline::specialize) fn member_of_operand(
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
    ) -> R<Stream<'a>> {
        match self.value(s, env, st)? {
            CoreVal::Static(c) => {
                let all = self.static_power(&c, id)?;
                Ok(Stream::Static(self.set_members(&all, id)?.to_vec()))
            }
            v @ CoreVal::Dynamic(_, Sort::Set(_)) => {
                let sort = Sort::Set(Box::new(sorts::of(&v)));
                self.produce(SetSource::Power(v), sort, id)
                    .map(|set| Stream::Walked(Domain::Set(set)))
            }
            v @ CoreVal::Dynamic(_, Sort::Dynamic) => {
                (self.whole_power(v, id)).map(|set| Stream::Walked(Domain::Set(set)))
            }
            CoreVal::Dynamic(..) => unsupported(DeclineRule::OperandSort, "SUBSET of a non-set"),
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
        if let Some(inside) = self.wide_member_of(x, s, env, st)? {
            return Ok(inside);
        }
        let xv = match self.or_declined(|s| s.value(x, env, st))? {
            Some(xv) => xv,
            None if self.converts_candidate(s, env, st)? => {
                self.value_by(x, env, st, Demand::Normalized)?
            }
            None => self.value(x, env, st)?,
        };
        self.value_member_of((x, env, xv), s, env, st)
    }

    /// Whether TLC converts a function to test it for membership in `set`, whatever the function
    /// is, and nothing `set` raises comes first
    fn converts_candidate(&mut self, set: &'a Expr, env: &Env<'a>, st: &St) -> R<bool> {
        if let ExprKind::SetEnum(items) = &set.kind {
            if !self.all_raise_eval_alone(items, env, st)? {
                return Ok(false);
            }
            for item in items {
                if self.never_model(item, env, st)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        if !self.quiet(set, st) {
            return Ok(false);
        }
        if matches!(
            self.form(st, set, env),
            SetClass::Lazy(LazyForm::Product | LazyForm::Subset)
        ) || matches!(set.kind, ExprKind::Builtin(BuiltinId::Seq, _))
        {
            return Ok(true);
        }
        // startup sorts what it keeps, and a sorted set is searched with the candidate as the
        // receiver, which a model value there does not hide
        let sorted = matches!(&set.kind, ExprKind::Call(op, args) if args.is_empty()
            && self.input.program.ops[*op].startup.keeps_value());
        Ok(match self.or_declined(|s| s.value(set, env, st))? {
            Some(CoreVal::Static(v)) => match members(&v) {
                Some(xs) => {
                    !xs.is_empty()
                        && (sorted || xs.iter().all(|x| !matches!(x.node(), Node::Model(_))))
                }
                None => true,
            },
            Some(CoreVal::Dynamic(..)) | None => false,
        })
    }

    /// The `IF` or `CASE` the set `s` names between sets TLC holds in forms that differ in how
    /// they test a member, or that may
    pub(in crate::pipeline::specialize) fn unsettled_choice(
        &mut self,
        s: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<Choice<'a>>> {
        let Some((s, env)) = self.unwrap_set_tracked(st, s, env) else {
            return Ok(None);
        };
        let Some(choice) = Choice::of(s, env) else {
            return Ok(None);
        };
        if self.form(st, s, &choice.env).reduces().is_none() {
            return Ok(Some(choice));
        }
        for set in choice.sets() {
            if self.may_stay_lazy(set, &choice.env, st)? {
                return Ok(Some(choice));
            }
        }
        Ok(None)
    }

    /// The choice of the set `s` that a set operation TLC evaluates and never lists is of, where
    /// one of its sets may keep that operation lazy and another may not
    pub(in crate::pipeline::specialize) fn evaluated_choice(
        &mut self,
        s: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<Choice<'a>>> {
        if self.facts.effects.at(s.id()).any() || self.value_class(st, s, env).always_reduces() {
            return Ok(None);
        }
        if let Some(choice) = self.unsettled_choice(s, env, st)? {
            return Ok(Some(choice));
        }
        let Some((s, env)) = self.unwrap_set_tracked(st, s, env) else {
            return Ok(None);
        };
        let Some(choice) = Choice::of(s, env) else {
            return Ok(None);
        };
        for set in choice.sets() {
            if self.never_at_once(set, &choice.env, st)? {
                return Ok(Some(choice));
            }
        }
        Ok(None)
    }

    fn member_of_choice(
        &mut self,
        (x, x_env, xv): (&'a Expr, &Env<'a>, CoreVal),
        choice: &Choice<'a>,
        st: &St,
    ) -> R<CoreVal> {
        match choice.first() {
            Arm::Tested { test, set, rest } => {
                let test = self.truth(test, &choice.env, st, choice.what())?;
                self.cond(
                    test,
                    |s| s.value_member_of((x, x_env, xv.clone()), set, &choice.env, st),
                    |s| s.member_of_choice((x, x_env, xv.clone()), &rest, st),
                )
            }
            Arm::Other(set) => self.value_member_of((x, x_env, xv), set, &choice.env, st),
            Arm::None(case) => self.no_case(case),
        }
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

    /// [`Self::member_of`] for the value `xv` of `x` in `x_env`
    fn value_member_of(
        &mut self,
        (x, x_env, xv): (&'a Expr, &Env<'a>, CoreVal),
        s: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        if let Some(choice) = self.unsettled_choice(s, env, st)? {
            return self.member_of_choice((x, x_env, xv), &choice, st);
        }
        let id = Some(s.id());
        // TLC compares the first member it listed whatever the others are, and a function it keeps
        // unbuilt is converted to be compared with anything
        if let ExprKind::SetEnum(items) = &s.kind
            && let [first, ..] = items.as_slice()
            && self.constructor(first, env).is_some()
            && items.iter().all(|x| self.quiet(x, st))
            && self.or_declined(|s| s.value(first, env, st))?.is_none()
        {
            for item in items {
                self.value_by(item, env, st, Demand::Evaluated)?;
            }
            self.value_by(first, env, st, Demand::Normalized)?;
        }
        if let ExprKind::SetEnum(items) = &s.kind
            && let [first, ..] = items.as_slice()
            && self.unlistable(first, env, st)?
            && self.all_raise_eval_alone(items, env, st)?
        {
            return self.fail(
                FaultCause::EvalError,
                "Attempted to compare a function over a value that is no set".into(),
                id,
            );
        }
        let set = s;
        let form = self.inspected(s, env, st);
        let x_kind = self.func_kind(st, x, x_env);
        // TLC lists an enumeration in order only once something needs that order. It evaluates
        // all of a fresh one, then tests each member against the value until the first hit
        if let Some((items, at)) = self.listed_afresh(s, env)?
            && items.len() <= MAX_UNROLL
            && !self.may_be_unlisted(st, x, x_env, &xv)
        {
            let mut values = Vec::with_capacity(items.len());
            for (i, item) in items.iter().enumerate() {
                // the first member is compared whatever the others are
                let asked = match i == 0 && items[1..].iter().all(|x| self.quiet(x, st)) {
                    true => Demand::SameKind,
                    false => Demand::Value,
                };
                values.push(self.comparison_value(item, &at, st, asked)?);
            }
            let held = [self.held(st, x, x_env), self.held(st, set, env)];
            let mut found = self.bool(false);
            for item in values {
                found = self.short(false, found, |sp| {
                    sp.holding_all(held, |sp| sp.compare_value(item, xv.clone(), id))
                })?;
            }
            return Ok(found);
        }
        let held = [self.held(st, x, x_env), self.held(st, set, env)];
        let known = !form.tests_subsets() || self.computed_val(st, x, x_env, &xv);
        let tested = self.tested_from(x, x_env, st, Source::ValueOf);
        let sv = self.form_val(form, st)?.testing(&tested);
        let unlisted = self.may_be_unlisted(st, x, x_env, &xv);
        let outer = std::mem::replace(&mut self.unlisted, unlisted);
        let r = self.order_free(known, id, |s| {
            let compares = sv.compares_all(&sorts::of(&xv), s.types);
            let test = |s: &mut Self| s.member(xv, &sv, x_kind, st, id);
            match compares {
                true => test(s),
                false => s.holding_all(held, test),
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
        if self.regs.is_some() || matches!(s, SetVal::Value(_) | SetVal::Untold { .. }) {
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
                if self.doubted {
                    self.tested(&x, set, id)?;
                } else if let CoreVal::Static(set) = set
                    && members(set).is_some_and(|xs| xs.is_empty())
                {
                    return Ok(self.bool(false));
                } else {
                    let unlisted = self.unlisted;
                    let member = sorts::elem(&sorts::of(set));
                    self.compared(&sorts::of(&x), &member, id, |_| unlisted)?;
                }
                self.contains(x, set.clone(), id)
            }
            SetVal::Unsettled(set) => self.unsettled(|s| s.member(x, set, x_kind, st, id)),
            SetVal::Untold { set, empties_alike } => {
                let alike = *empties_alike || one_empty(&sorts::of(&x), x_kind);
                self.either_form(&x, alike, set, id)?;
                self.order_free(false, id, |s| s.contains(x, set.clone(), id))
            }
            SetVal::Doubtful(set) => {
                let unlisted = std::mem::replace(&mut self.unlisted, true);
                let doubted = std::mem::replace(&mut self.doubted, true);
                let r = if let SetVal::Union(parts) = &**set {
                    // UnionValue.member tests the sets in the order TLC lists them
                    self.scanned(parts.len(), true, id, |s, i| {
                        s.member(x.clone(), &parts[i], x_kind, st, id)
                    })
                } else {
                    let fails = match &**set {
                        SetVal::Value(v) => self.of_another_kind(&x, v),
                        SetVal::Listed(values) => self.fails_in_any_order(&x, values, id)?,
                        SetVal::Untold { .. }
                        | SetVal::Unsettled(_)
                        | SetVal::Doubtful(_)
                        | SetVal::Nat
                        | SetVal::Int
                        | SetVal::Strings
                        | SetVal::Interval(..)
                        | SetVal::Sequences(_)
                        | SetVal::Subset(_)
                        | SetVal::FuncSet(..)
                        | SetVal::Union(_)
                        | SetVal::Either { .. }
                        | SetVal::Intersect(..)
                        | SetVal::Difference(..)
                        | SetVal::RecordSet(_)
                        | SetVal::Product(_)
                        | SetVal::Filter { .. }
                        | SetVal::Sourced(_) => false,
                    };
                    self.walked(false, fails, id, |s| {
                        s.member(x.clone(), set, x_kind, st, id)
                    })
                };
                (self.unlisted, self.doubted) = (unlisted, doubted);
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
                // a mixed set or function has no sort of its own
                Sort::Symbol | Sort::Dynamic if sorts::kind_of(&x).is_none() => unsupported(
                    DeclineRule::VaryingShape,
                    "a STRING membership of a value of varying shape",
                ),
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Variants(_)
                | Sort::Record(_)
                | Sort::Function { .. }
                | Sort::Symbol
                | Sort::Dynamic => self.fail(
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
                    | SetVal::Untold { .. }
                    | SetVal::Doubtful(_)
                    | SetVal::Unsettled(_)
                    | SetVal::Listed(_)
                    | SetVal::Sequences(_)
                    | SetVal::Subset(_)
                    | SetVal::FuncSet(..)
                    | SetVal::Union(_)
                    | SetVal::Either { .. }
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
                // the test of a sort that is a sequence's has nothing to check
                let _ = self.sequence_len(&x, Reads::Tuple, "Seq membership", id)?;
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
                (
                    CoreVal::Dynamic(..),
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
                ) => self.fail(
                    FaultCause::EvalError,
                    "Attempted to check if a non-enumerable value is in a powerset".into(),
                    id,
                ),
                (CoreVal::Dynamic(..), Sort::Bottom) => unsupported(
                    DeclineRule::OperandSort,
                    "membership in a powerset of a value with no sort",
                ),
            },
            SetVal::FuncSet(d, r) => {
                // SetOfFcnsValue.member asks whether `x` is a function before it reads the
                // domain or the range
                let whole = matches!(&x, CoreVal::Dynamic(_, Sort::Dynamic));
                if !whole && !self.function_like(&x, id)? {
                    return Ok(self.bool(false));
                }
                let dom = match &**d {
                    SetVal::Value(dom) => dom.clone(),
                    // an interval equals the enumeration of its members
                    SetVal::Interval(lo, hi) => self.interval(lo, hi, id)?,
                    SetVal::Product(parts) => self.product_domain(&x, parts, id)?,
                    lazy @ (SetVal::Subset(_) | SetVal::FuncSet(..)) => {
                        self.listed_domain(&x, lazy, id)?
                    }
                    SetVal::Untold { .. }
                    | SetVal::Doubtful(_)
                    | SetVal::Unsettled(_)
                    | SetVal::Listed(_)
                    | SetVal::Nat
                    | SetVal::Int
                    | SetVal::Strings
                    | SetVal::Sequences(_)
                    | SetVal::Union(_)
                    | SetVal::Either { .. }
                    | SetVal::Intersect(..)
                    | SetVal::Difference(..)
                    | SetVal::RecordSet(_)
                    | SetVal::Filter { .. }
                    | SetVal::Sourced(_) => {
                        return unsupported(
                            DeclineRule::LazyValue,
                            "a function set over a domain TLC keeps lazily",
                        );
                    }
                };
                let keys = match &dom {
                    CoreVal::Static(c) => members(c),
                    CoreVal::Dynamic(..) => None,
                };
                // TLC compares the function's domain with any value, and no function has one
                // that is no set
                let no_set = matches!(&dom, CoreVal::Static(_)) && keys.is_none();
                let ranged = |s: &mut Self, x: CoreVal| {
                    let have = s.domain(x.clone(), id)?;
                    let same = s.eq(have, dom.clone(), id)?;
                    s.short(true, same, |s| match no_set {
                        true => Ok(s.bool(false)),
                        false => s.ranged(&x, keys, dom, r, st, id),
                    })
                };
                match whole {
                    true => self.unless_model(&x, id, |s| ranged(s, x.clone())),
                    false => ranged(self, x),
                }
            }
            SetVal::Either { test, yes, no } => {
                let other = x.clone();
                self.cond(
                    test.clone(),
                    |s| s.member(x, yes, x_kind, st, id),
                    |s| s.member(other, no, x_kind, st, id),
                )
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
                        | Node::Unsorted(_) => {}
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
                                DeclineRule::RuntimeOperand,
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
                    RecordNames::Unknown => unsupported(
                        DeclineRule::RuntimeOperand,
                        "record-set membership without a known record form",
                    ),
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
                    self.parts_in(&x, factors, st, id)
                }
                (CoreVal::Dynamic(..), Sort::Seq(_)) => {
                    let len = self.bind(CoreExpr::Unary(CoreUnOp::Len, x.clone()), Sort::Int);
                    let want = CoreVal::Static(self.tree.int(factors.len() as i32));
                    let same = self.eq(len, want, id)?;
                    self.short(true, same, |s| s.parts_in(&x, factors, st, id))
                }
                (CoreVal::Dynamic(..), Sort::Model) => self.no_member(&x, id),
                (CoreVal::Dynamic(..), Sort::Dynamic | Sort::Symbol) => {
                    // Len accepts strings. The product test rejects them and
                    // distinguishes non-tuple functions from model values
                    let arity = ArenaOp::ProductArity(factors.len());
                    let tuple = self.on_arena(arity, [x.clone()], id)?;
                    self.short(true, tuple, |s| s.parts_in(&x, factors, st, id))
                }
                (CoreVal::Dynamic(..), Sort::Function { dom, .. }) => {
                    let keys = self.domain(x.clone(), id)?;
                    if *dom != Sort::Int {
                        // the empty function is a tuple of no parts
                        let n = self.cardinality(keys, id)?;
                        let none = self.int(0)?;
                        let empty = self.eq(n, none, id)?;
                        let label = "Attempted to check if a non-tuple is in a Cartesian product";
                        self.check(empty, FaultCause::EvalError, label.into(), id)?;
                        return Ok(self.bool(false));
                    }
                    let places = (1..=factors.len())
                        .map(|i| i32::try_from(i).map(|i| self.tree.int(i)))
                        .collect::<Result<Vec<_>, _>>();
                    let Ok(places) = places else {
                        return unsupported(
                            DeclineRule::LoweringCapacityLimit,
                            "a product past 32-bit indices",
                        );
                    };
                    let places = self.op(self.tree.set(places), id)?;
                    let tuple = self.eq(keys, CoreVal::Static(places), id)?;
                    self.short(true, tuple, |s| s.parts_in(&x, factors, st, id))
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
            SetVal::Filter {
                base,
                pred,
                env,
                from,
            } => {
                // SetPredValue.member catches failures in both the base test and the predicate
                self.raising(self.raising.caught(), |s| {
                    let inside = s.member(x.clone(), base, x_kind, st, id)?;
                    s.short(true, inside, |s| {
                        let benv = s.push_env_from(env, vec![Bound::value(x)], from.clone());
                        s.truth(pred, &benv, st, "a set filter's predicate")
                    })
                })
            }
        }
    }

    /// Whether each part of the tuple `x`, which has one for each of `factors`, is in its factor,
    /// tested in order up to one that is not
    fn parts_in(
        &mut self,
        x: &CoreVal,
        factors: &[SetVal<'a>],
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let mut acc = self.bool(true);
        for (i, f) in factors.iter().enumerate() {
            let at = self.int(i + 1)?;
            acc = self.short(true, acc, |s| {
                let part = s.apply(x.clone(), at, id)?;
                s.member(part, f, FuncKind::Unknown, st, id)
            })?;
        }
        Ok(acc)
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
            // a mixed set or function has no sort of its own
            Sort::Symbol | Sort::Dynamic if sorts::kind_of(x).is_none() => unsupported(
                DeclineRule::VaryingShape,
                "an integer membership of a value of varying shape",
            ),
            Sort::Bottom
            | Sort::Bool
            | Sort::Str
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Variants(_)
            | Sort::Record(_)
            | Sort::Function { .. }
            | Sort::Symbol
            | Sort::Dynamic => self.fail(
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
            return unsupported(
                DeclineRule::IncomparableOperands,
                "a model value where some constant has no canonical form",
            );
        };
        let untyped = self.op(self.tree.set(untyped), id)?;
        let compares = self.contains(x.clone(), CoreVal::Static(untyped), id)?;
        self.check(compares, FaultCause::EvalError, label.into(), id)?;
        Ok(none)
    }
}
