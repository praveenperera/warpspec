//! Evaluating a function's target or a domain with TLC's KeepLazy, and TLC's lazy values

use std::borrow::Cow;
use std::cell::OnceCell;
use std::rc::Rc;

use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{Bind, Expr, ExprKind, OpId};
use warpspec_tlc_value::SetSource;
use warpspec_tlc_value::val::ValueSources;
use warpspec_value::canon::LazyState;

use crate::diagnostic::{Maker, ValueSource};
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::context::{Ctx, SnapSt};
use crate::eval::effects::Deferral;
use crate::eval::env::{Binding, Closure, Env, Frame, lookup};
use crate::eval::filter::LazyFilterEntry;
use crate::eval::function::{FunctionBuild, LazyExcept, LazyFunEntry};
use crate::eval::members::Members;
use crate::eval::misread::Read;
use crate::eval::node::Branch;
use crate::eval::provenance::{made_alike, sorted_members};
use crate::eval::recursion::EntryState;
use crate::fingerprint::State;
use crate::value::{self, Conversion, Dom, FunctionView, Items, Lazy, LazySet, Value};

/// The result of evaluating the function target of `f[args]` with TLC's `EvalControl.KeepLazy`:
/// either a materialized value or an unbuilt function constructor closure (`FcnLambdaValue`)
#[derive(Clone)]
pub(super) enum Callable<'p> {
    Val(Value, ValueSource),
    Lambda {
        binds: &'p [Bind],
        sets: Vec<Value>,
        body: &'p Expr,
        env: Env<'p>,
        state: EntryState,
        object: FunctionObject,
    },
}

/// The object TLC makes for a function it leaves unbuilt. Its holders share it, so an operation
/// that builds it for one builds it for all
#[derive(Clone)]
pub(super) enum FunctionObject {
    /// The value startup keeps of a recursive definition
    Definition(OpId),
    /// One evaluation of its constructor made it, to evaluate its entries under `entries`.
    /// `value` is the one the first holder to need one gave it
    Made {
        value: Rc<OnceCell<Value>>,
        entries: FunctionTarget,
    },
}

impl FunctionObject {
    pub(super) fn made(entries: FunctionTarget) -> Self {
        Self::Made {
            value: Rc::default(),
            entries,
        }
    }

    /// Another function with the same entries, which no holder of this one shares. The uses of a
    /// recursive definition before the replay have already built the one startup keeps, or none
    /// of them does
    fn copied(self) -> Self {
        match self {
            Self::Definition(id) => Self::Definition(id),
            Self::Made { entries, .. } => Self::made(entries),
        }
    }

    /// The recursive definition whose kept function this is
    pub(super) fn definition(&self) -> Option<OpId> {
        match self {
            Self::Definition(id) => Some(*id),
            Self::Made { .. } => None,
        }
    }
}

impl<'p> Machine<'p> {
    /// What TLC holds of `v`, a value with a lazy function or filter
    pub(crate) fn lazy_state(&self, v: &Value) -> LazyState {
        let funs = self.lazy.funs.borrow();
        if let Value::LazyFun(id) = v
            && funs[id.0 as usize].built().is_some()
        {
            return LazyState::Built;
        }
        let unbuilt = |id: &value::LazyFunId| funs[id.0 as usize].graph().is_none();
        match crate::par::value_holds_filter(v) || !value::lazy_functions(v).iter().all(unbuilt) {
            true => LazyState::Unsettled,
            false => LazyState::Unbuilt,
        }
    }

    /// A cache miss must leave the predicate to the action walker: evaluating
    /// it here could test a variable that the predicate is meant to assign
    pub(crate) fn cached_guard(
        &self,
        binding: &Binding<'p>,
        frame: &Rc<Frame<'p>>,
        cx: &Ctx,
    ) -> R<Option<Value>> {
        if !cx.control.reads_action_cache() {
            return Ok(None);
        }
        let (memo, owner) = match binding {
            Binding::Arg(_, _, memo) => (memo, None),
            // An action LET must visit disjuncts a value read short-circuited.
            Binding::Let(d, super::env::LetFrom::Expression, memo) if d.params.is_empty() => {
                (memo, Some(frame))
            }
            Binding::Let(..) | Binding::Thunk(..) | Binding::Val(..) | Binding::Op(_) => {
                return Ok(None);
            }
        };
        match memo.get_callable(cx, self, owner) {
            None => Ok(None),
            Some(Callable::Val(v, _)) => Ok(Some(v)),
            Some(Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state,
                ..
            }) => {
                // TLC formats the cached function for the non-Boolean error.
                // If expansion fails it shows the expression, not the entry error
                match self.build_func_cons_eager(
                    binds,
                    &sets,
                    body,
                    &env,
                    &state.context(cx),
                    FunctionBuild::Construct(self.effects()),
                ) {
                    Err(f) if f.is_tlc_error() => Err(self.replaces_caught(
                        &[],
                        "A non-boolean expression (function) was used as a formula".into(),
                    )),
                    result => result.map(Some),
                }
            }
        }
    }

    /// Estimates heap bytes directly owned by a captured state snapshot
    fn snap_bytes(st: &SnapSt) -> u64 {
        match st {
            SnapSt::None => 0,
            SnapSt::Full(vs) => (vs.len() * std::mem::size_of::<Value>()) as u64,
            SnapSt::Partial(vs) => (vs.len() * std::mem::size_of::<Option<Value>>()) as u64,
        }
    }

    /// Stores a lazy function closure in the arena and returns its opaque value handle
    pub(super) fn alloc_lazy_fun(
        &self,
        pending: value::PendingFunction<LazyFunEntry<'p>>,
    ) -> R<Value> {
        let entry = pending.entry();
        let extra = Self::snap_bytes(&entry.ctx.cur)
            .saturating_add(Self::snap_bytes(&entry.ctx.next))
            .saturating_add((entry.sets.len() * std::mem::size_of::<Value>()) as u64)
            .saturating_add((entry.excepts.len() * std::mem::size_of::<LazyExcept>()) as u64);
        if extra > 0 {
            self.limits
                .memory
                .admit_value_growth(extra, || "lazy function closure".to_string())?;
        }
        let id =
            self.lazy
                .funs
                .borrow_mut()
                .insert(pending, value::LazyFunId, &self.limits.memory)?;
        Ok(Value::LazyFun(id))
    }

    /// Stores a lazy filter closure in the arena and returns its handle there
    pub(super) fn alloc_lazy_filter(&self, entry: LazyFilterEntry<'p>) -> R<value::LazyFilterId> {
        let extra =
            Self::snap_bytes(&entry.ctx.cur).saturating_add(Self::snap_bytes(&entry.ctx.next));
        if extra > 0 {
            self.limits
                .memory
                .admit_value_growth(extra, || "lazy filter closure".to_string())?;
        }
        self.lazy
            .filters
            .borrow_mut()
            .insert(entry, value::LazyFilterId, &self.limits.memory)
    }

    /// The control the evaluation in progress passes to a function
    pub(super) fn target(&self) -> FunctionTarget {
        match self.lazy.keep.get() {
            true => FunctionTarget::KeepLazy,
            false => FunctionTarget::Reduce,
        }
    }

    /// Runs `run` passing `target` to every function it evaluates
    pub(super) fn under<T>(&self, target: FunctionTarget, run: impl FnOnce() -> T) -> T {
        let keep = target == FunctionTarget::KeepLazy;
        let prev = self.lazy.keep.replace(keep);
        let result = run();
        self.lazy.keep.set(prev);
        result
    }

    pub(super) fn eval_target(&self, f: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Callable<'p>> {
        let target = self.under(FunctionTarget::KeepLazy, || {
            self.eval_lazy_mode(f, env, cx, FunctionTarget::KeepLazy)
        });
        match target? {
            // a VIEW builds a tuple or record with no source whatever its parts hold, and a miss
            // is the tuple's own, found without asking any part
            Callable::Val(v @ (Value::Seq(..) | Value::Rec(..)), ValueSource::Unknown)
                if self.value_sources() == ValueSources::Inherited
                    && self.origin(f, env, cx).is_ok_and(|at| {
                        matches!(at.e.kind, ExprKind::Tuple(_) | ExprKind::Record(_))
                    }) =>
            {
                Ok(Callable::Val(v, ValueSource::Unsourced))
            }
            target => Ok(target),
        }
    }

    /// TLC passes the caller's evaluation control to the operand of `DOMAIN`
    pub(crate) fn eval_domain(
        &self,
        (domain, e): (&Expr, &'p Expr),
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let _lazy = self.enter_lazy();
        match self.eval_lazy_mode(e, env, cx, self.target())? {
            Callable::Lambda { sets, .. } => {
                if sets.len() == 1 {
                    let set = sets.into_iter().next().expect("one bound");
                    self.adopt(domain, &set);
                    Ok(set)
                } else {
                    Ok(Value::Lazy(LazySet::new(Lazy::Product(sets))))
                }
            }
            Callable::Val(v, _) if !v.is_fcn() => {
                v.domain(self.budget()).inspect_err(|f| self.raised_here(f))
            }
            Callable::Val(v, _) => {
                let v = self.taken_whole(v)?;
                let keys = v.domain(self.budget())?;
                // TLC hands out the interval or the bound the function was built on itself
                let held = v.unbuilt()
                    || matches!(
                        v,
                        Value::LazyFun(_)
                            | Value::Fun(_, Dom::Interval)
                            | Value::Seq(_, Dom::Interval)
                    );
                if held {
                    self.adopt(domain, &keys);
                }
                Ok(keys)
            }
        }
    }

    /// Reduce before returning to an argument or LET memo so later reads share the entries
    pub(super) fn eval_lazy_mode(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
        mode: FunctionTarget,
    ) -> R<Callable<'p>> {
        // a memo may keep what this gives
        let target = self.for_any_reading(|| self.frame(e, || self.lazy_node(e, env, cx, mode)))?;
        if self.maker() != Maker::CallStack {
            return Ok(target);
        }
        Ok(match self.as_held(target) {
            Callable::Val(v, source) => Callable::Val(self.copied_by_replay(v)?, source),
            Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state,
                object,
            } => Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state,
                object: object.copied(),
            },
        })
    }

    /// The value `v` of an expression as TLC's call-stack tool gives it. That tool copies an
    /// unbuilt function after each evaluation (`CallStackTool.eval`), so an operation that
    /// builds the copy leaves the function a `LET`, an argument or a state holds unbuilt
    pub(super) fn copied_by_replay(&self, v: Value) -> R<Value> {
        match &v {
            Value::LazyFun(id)
                if self.maker() == Maker::CallStack
                    && self.lazy.funs.borrow()[id.0 as usize].built().is_none() =>
            {
                value::LazyEval::fun_print_copy(self, *id)
            }
            _ => Ok(v),
        }
    }

    fn lazy_node(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
        mode: FunctionTarget,
    ) -> R<Callable<'p>> {
        let _g = self.enter()?;
        if self.can_enter_recursive(e, env)
            && let Some(entry) = self.recursive_entry(e, env, cx)?
        {
            return self.eval_entry(entry.body, &entry.env, &entry.state, cx, mode);
        }
        let branch = match self.read(|| self.branch(e, env, cx))? {
            // the condition made no effect, so it can be evaluated again
            Read::Each(own, beside) if !own.is_one_with(&beside) => {
                let value = self.eval_node(e, env, cx)?;
                return Ok(Callable::Val(value, ValueSource::Unknown));
            }
            Read::One(branch) | Read::Each(branch, _) => branch,
        };
        if let Branch::Into { expr, env: inner } = branch {
            return self.eval_lazy_mode(expr, inner.as_ref().unwrap_or(env), cx, mode);
        }
        match &e.kind {
            ExprKind::FuncCons(binds, body) => {
                let sets = self.function_domains(binds, env, cx)?;
                let constructor = self.constructor(binds, &sets, body, env);
                if constructor.builds(mode) {
                    return self
                        .build_func_cons_eager(
                            binds,
                            &sets,
                            body,
                            env,
                            cx,
                            FunctionBuild::Construct(self.effects()),
                        )
                        .map(|v| Callable::Val(v, ValueSource::Unknown));
                }
                Ok(Callable::Lambda {
                    binds,
                    sets,
                    body,
                    env: env.clone(),
                    state: EntryState::Use,
                    object: FunctionObject::made(constructor.entries(mode)),
                })
            }
            ExprKind::App(f, args) => {
                let target = self.eval_target(f, env, cx)?;
                self.apply_callable((f, target), args, env, cx, Some(mode))
            }
            ExprKind::Call(id, args) => self.call_global_lazy(*id, args, env, cx, mode),
            ExprKind::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Op(c) => {
                        let c = c.clone();
                        self.call_closure_lazy(&c, e, args, env, cx, mode)
                    }
                    Binding::Let(d, ..) => {
                        let c = Closure::Let(d, frame.clone());
                        self.call_closure_lazy(&c, e, args, env, cx, mode)
                    }
                    Binding::Val(v, _) if args.is_empty() => {
                        Ok(Callable::Val(v.clone(), ValueSource::Unknown))
                    }
                    _ => Err(Fault::unsupported("applying a value as an operator")),
                }
            }
            ExprKind::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Thunk(x, tenv) => self.eval_lazy_mode(x, tenv, cx, mode),
                    Binding::Arg(x, tenv, memo) => {
                        if let Some(c) = memo.get_callable(cx, self, None) {
                            return Ok(c);
                        }
                        let res = self.eval_lazy_mode(x, tenv, cx, mode)?;
                        memo.put_callable(cx, &res, Some(frame), &self.lazy.cyclic_frames);
                        Ok(res)
                    }
                    Binding::Let(d, from, memo) if d.params.is_empty() => {
                        let keep = memo.may_keep();
                        if keep && let Some(c) = memo.target(cx, self, frame) {
                            return Ok(c);
                        }
                        let fenv = self.let_env(d, *from, frame);
                        let res = self.eval_lazy_mode(&d.body, &fenv, cx, mode)?;
                        if keep {
                            memo.put_callable(cx, &res, Some(frame), &self.lazy.cyclic_frames);
                        }
                        Ok(res)
                    }
                    Binding::Op(Closure::Global(id))
                        if self.prog.hir.ops[*id].params.is_empty() =>
                    {
                        self.call_global_lazy(*id, &[], env, cx, mode)
                    }
                    _ => self
                        .local(*s, env, cx)
                        .map(|v| Callable::Val(v, ValueSource::Unknown)),
                }
            }
            _ => {
                let v = self.eval_node(e, env, cx)?;
                Ok(Callable::Val(v, self.built_by(e, env, cx)))
            }
        }
    }

    /// Whether TLC's call-stack tool gives `x`, the left operand `a` of a comparison, a source.
    /// The search and the replay of its failing step must class an error alike, so both answer
    /// for the replay. A value neither can trace counts as having none, and its error keeps the
    /// class it was raised with
    pub(super) fn compared_source(
        &self,
        a: &'p Expr,
        x: &Value,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> SetSource {
        let source = self.settled_source(x, &self.traced(a, env, cx));
        match source {
            ValueSource::Built(_) => SetSource::Expression,
            ValueSource::Viewed(_)
            | ValueSource::Unsourced
            | ValueSource::Decoded
            | ValueSource::Closure(_)
            | ValueSource::Unknown
            | ValueSource::Undecided => SetSource::None,
        }
    }

    /// Keep the selected branch as the operand source without evaluating its guard twice
    pub(super) fn comparison_operand(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<(&'p Expr, Value)> {
        self.selected_operand(e, env, cx, Self::eval)
    }

    /// The expression whose value `e` is, past each conditional, with the value `give` finds
    pub(super) fn selected_operand(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
        give: fn(&Self, &'p Expr, &Env<'p>, &Ctx) -> R<Value>,
    ) -> R<(&'p Expr, Value)> {
        if matches!(e.kind, ExprKind::If(..) | ExprKind::Case(..)) {
            return self.frame(e, || {
                let _guard = self.enter()?;
                let Branch::Into { expr, env: None } = self.branch(e, env, cx)? else {
                    unreachable!("a conditional selects a branch without binding names")
                };
                self.selected_operand(expr, env, cx, give)
            });
        }
        give(self, e, env, cx).map(|value| (e, value))
    }

    /// Whether TLC fails to list the set `v` whatever its members are
    pub(crate) fn cannot_list(&self, v: &Value) -> bool {
        value::definitely_non_enumerable(v, self.budget()).unwrap_or(false)
    }

    /// The source an error comparing two operands leaves through. TLC compares through the left
    /// value, `x.equals(y)`, and a scalar there only prints the right one
    pub(super) fn comparison(
        &self,
        [(a, x), (b, y)]: [(&'p Expr, &Value); 2],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> ValueSource {
        match x {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => {
                self.receiver(a, x, env, cx)
            }
            // an infinite set refuses any other value without asking it
            Value::Lazy(l) if matches!(**l, Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Any) => {
                self.receiver(a, x, env, cx).own()
            }
            // it lists itself first, so the right value raises nothing
            _ if y.is_set() && self.cannot_list(x) => self.receiver(a, x, env, cx).own(),
            // no set converts to a function, nor a function to a set
            _ if self.compares_entries(x)
                && (self.compares_entries(y) || !matches!(y, Value::LazyFun(_)))
                || sorted_members(x).is_some()
                    && (sorted_members(y).is_some() || !matches!(y, Value::Lazy(_)))
                || made_alike(x, y).is_some()
                || self.value_sources() == ValueSources::Inherited && x.is_set() =>
            {
                let (of_x, of_y) = (self.provenance(a, env, cx), self.provenance(b, env, cx));
                self.equality_source((x, &of_x), (y, &of_y))
            }
            _ => self.between(self.receiver(a, x, env, cx), self.receiver(b, y, env, cx)),
        }
    }

    /// A nested operand needs a value slot even for an unapplied lambda
    pub(super) fn eval_component(&self, x: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let target = self.eval_lazy_mode(x, env, cx, FunctionTarget::KeepLazy)?;
        self.held_value(target, cx)
    }

    /// `target` as its holders find it now, a value once one of them needed it as one
    pub(super) fn as_held(&self, target: Callable<'p>) -> Callable<'p> {
        let held = match &target {
            Callable::Val(..) => None,
            Callable::Lambda { object, .. } => match object {
                FunctionObject::Definition(id) => (self.prog.cache(*id).memo.borrow().value())
                    .map(|v| (v.clone(), ValueSource::Unsourced)),
                FunctionObject::Made { value, .. } => {
                    value.get().map(|v| (v.clone(), ValueSource::Unknown))
                }
            },
        };
        held.map_or(target, |(v, source)| Callable::Val(v, source))
    }

    /// The value of a function evaluated in `cx`, which every holder of it shares from here on
    pub(super) fn held_value(&self, target: Callable<'p>, cx: &Ctx) -> R<Value> {
        match self.as_held(target) {
            Callable::Val(v, _) => Ok(v),
            Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state,
                object,
            } => match object {
                FunctionObject::Definition(id) => self.share_recursive(id, sets),
                FunctionObject::Made { value, entries } => {
                    let cx = state.context(cx);
                    let held = self.hold_lambda(binds, sets, body, env, &cx, entries)?;
                    Ok(value.get_or_init(|| held).clone())
                }
            },
        }
    }
}

impl<'p> value::LazyEval for Machine<'p> {
    fn filter_member(&self, id: value::LazyFilterId, x: &Value) -> R<bool> {
        self.filter_test(id, x, None)
            .inspect_err(|f| self.leaves_filter(id, &self.filter_set(id), f))
    }

    fn filter_base(&self, id: value::LazyFilterId) -> R<Value> {
        Ok(self.filter_set(id))
    }

    fn filter_materialize(&self, id: value::LazyFilterId) -> R<Value> {
        let out = self.filter_walk(id, true);
        self.lazy.filters.borrow()[id.0 as usize].listed.set(true);
        let out = out?;
        Value::set_unsized(out, self.budget(), false)
    }

    fn filter_elements(&self, id: value::LazyFilterId) -> R<Items<Value>> {
        let out = self.filter_walk(id, false)?;
        self.budget().items(out)
    }

    fn filter_is_empty(&self, id: value::LazyFilterId) -> R<bool> {
        let holds_none = || {
            let _g = self.enter()?;
            let entry = self.lazy_filter(id);
            let budget = self.budget();
            entry.enumerable(self)?;
            let _deferred = self.defer(Deferral::FilterPredicate);
            let members = Members::of(&entry.set, budget)?;
            for i in 0..members.len() {
                budget.tick()?;
                let x = members.get(i, budget)?;
                if entry.test(self, &x, None)? {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        holds_none().inspect_err(|f| self.leaves_filter(id, &self.filter_set(id), f))
    }

    fn filter_source(&self, id: value::LazyFilterId) -> R<Option<String>> {
        let entry = self.lazy.filters.borrow()[id.0 as usize].clone();
        let Some(source) = self.prog.locations.constructor(&entry.body.id()) else {
            return Ok(None);
        };
        Ok(Some(format!(
            "{{{} \\in {} : <expression {}> }}",
            source.names.join(", "),
            entry.set.argument_text(self.budget())?,
            source.body
        )))
    }

    fn fun_source(&self, id: value::LazyFunId) -> R<Option<String>> {
        let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
        self.constructor_text(pending.entry().constructor())
    }

    fn fun_updates(&self, id: value::LazyFunId) -> Vec<Value> {
        let funs = self.lazy.funs.borrow();
        (funs[id.0 as usize].entry().excepts.iter())
            .flat_map(|ex| std::iter::once(&ex.value).chain(&ex.path).cloned())
            .collect()
    }

    fn fun_domain(&self, id: value::LazyFunId) -> R<Value> {
        let funs = self.lazy.funs.borrow();
        let entry = match funs[id.0 as usize].view()? {
            FunctionView::Graph(graph) => return graph.domain(self.budget()),
            FunctionView::Lambda(entry) => entry,
        };
        Ok(match entry.sets.as_slice() {
            [set] => set.clone(),
            sets => Value::Lazy(LazySet::new(Lazy::Product(sets.to_vec()))),
        })
    }

    fn fun_select(&self, id: value::LazyFunId, k: &Value) -> R<Option<Value>> {
        self.inside_value(|| self.lazy_fun_select(id, k))
    }

    fn fun_tuple(&self, id: value::LazyFunId, _: value::Budget<'_>) -> R<Option<Items<Value>>> {
        self.inside_value(|| self.to_tuple(&Value::LazyFun(id)))
            .inspect_err(|f| self.leaves_function(id, f))
    }

    fn fun_graph(&self, id: value::LazyFunId) -> Option<Value> {
        self.lazy.funs.borrow()[id.0 as usize].graph().cloned()
    }

    fn fun_built(&self, id: value::LazyFunId) -> Option<Value> {
        self.lazy.funs.borrow()[id.0 as usize].built().cloned()
    }

    fn fun_graph_copy(&self, id: value::LazyFunId) -> R<Value> {
        let _guard = self.enter()?;
        let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
        if let Some(graph) = pending.graph() {
            return Ok(graph.clone());
        }
        if self.may_have_effects(pending.entry().body, &pending.entry().env) {
            return Err(Fault::unsupported(
                "effects while reading a stored function for replay",
            ));
        }
        self.build_graph(pending)
    }

    fn fun_print_copy(&self, id: value::LazyFunId) -> R<Value> {
        let copy = self.lazy.funs.borrow()[id.0 as usize].clone();
        let copied = self.alloc_lazy_fun(match self.maker() {
            Maker::CallStack => copy.with_entry(|entry| LazyFunEntry {
                maker: Maker::CallStack,
                ..entry
            }),
            Maker::Search | Maker::Plain => copy,
        })?;
        if let (Value::LazyFun(new), false) = (&copied, self.built_before_pass(id)) {
            self.built_in_pass(*new);
        }
        Ok(copied)
    }

    fn fun_materialize(&self, id: value::LazyFunId) -> R<Value> {
        self.materialize_fun(id)
            .inspect_err(|f| self.leaves_function(id, f))
    }

    fn fun_for_message(&self, id: value::LazyFunId) -> R<Option<Value>> {
        match self.materialize_fun(id) {
            Ok(graph) => Ok(Some(graph)),
            Err(f) if f.is_tlc_error() => {
                let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
                if self.may_have_effects(pending.entry().body, &pending.entry().env) {
                    return Err(Fault::unsupported(
                        "effects while formatting a lazy function",
                    ));
                }
                self.caught_failure();
                Ok(None)
            }
            Err(f) => Err(f),
        }
    }
}

/// Count the keys in a stored walk before normalization, not in the graph
/// deduplicated for comparison. A walk of at most one key cannot reorder or repeat.
fn short_key_walk(set: &Value) -> Option<usize> {
    let keys = match set {
        Value::Set(xs) => xs,
        Value::Lazy(l) => match &**l {
            Lazy::Unreduced(
                xs,
                _,
                value::Origin::Diff(..) | value::Origin::Cap(..) | value::Origin::Enum,
            ) => xs,
            Lazy::Cup(a, b, _) => return short_key_walk(a)?.checked_add(short_key_walk(b)?),
            _ => return None,
        },
        _ => return None,
    };
    (keys.len() <= 1 && keys.iter().all(value::can_reuse)).then_some(keys.len())
}

impl<'p> Machine<'p> {
    /// The functions `state` holds unbuilt, each with the index of the variable holding it
    pub(crate) fn unbuilt_functions(&self, state: State<'_>) -> Vec<(usize, value::LazyFunId)> {
        let funs = self.lazy.funs.borrow();
        let held = |(i, v)| value::lazy_functions(v).into_iter().map(move |id| (i, id));
        let values = state.values().enumerate();
        values
            .flat_map(held)
            .filter(|(_, id)| funs[id.0 as usize].graph().is_none())
            .collect()
    }

    /// `v` for a reader that cannot hold this machine's closures: each function TLC could list
    /// without changing its keys as its graph, and `None` where `v` holds any other closure.
    /// A graph over a domain TLC has still to reduce loses the distinction between its stored
    /// keys and that domain. The copy no longer tells whether TLC built the function, so what
    /// reads it must not ask ([`crate::reach::walks_shared_function`])
    pub(crate) fn without_closures<'v>(&self, v: &'v Value) -> Option<Cow<'v, Value>> {
        if !v.has_opaque_lazy() {
            return Some(Cow::Borrowed(v));
        }
        let listable = value::lazy_functions(v).into_iter().all(|id| {
            let funs = self.lazy.funs.borrow();
            let pending = &funs[id.0 as usize];
            pending.entry().sets.iter().all(value::is_reducible) && pending.view().is_ok()
        });
        let copy = listable
            .then(|| v.graph_copy(self.budget()).ok())
            .flatten()?;
        (!copy.has_opaque_lazy()).then_some(Cow::Owned(copy))
    }

    /// The functions in the values startup keeps, which every evaluation of their definitions
    /// shares
    pub(crate) fn startup_functions(&self) -> Vec<value::LazyFunId> {
        let caches = self.prog.caches.iter();
        caches
            .filter_map(|cache| cache.memo.borrow().value().map(value::lazy_functions))
            .flatten()
            .collect()
    }

    /// Whether what startup keeps of the definition at index `op` is a recursive function its
    /// saved domain makes again
    pub(crate) fn holds_lambda_alone(&self, op: usize) -> bool {
        let cache = &self.prog.caches[op];
        cache
            .rec_dom
            .borrow()
            .value()
            .is_some_and(|sets| sets.iter().all(value::is_reducible))
    }

    /// Converts function `id` as TLC does when it writes a queued state
    pub(crate) fn convert_queued(&self, id: value::LazyFunId) -> R<()> {
        let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
        if pending.graph().is_some() {
            return Ok(());
        }
        if self.may_have_effects(pending.entry().body, &pending.entry().env) {
            return Err(Fault::unsupported(
                "effects of a stored function TLC builds as its state queue writes it to disk",
            ));
        }
        self.materialize_fun(id).map(drop).map_err(|f| match f {
            f if f.is_tlc_error() => Fault::unsupported(
                "a stored function that fails as TLC's state queue writes it to disk",
            ),
            f => f,
        })
    }

    /// Converts function `id` as TLC does where it prints the value holding it, which leaves a
    /// failing one as it is
    pub(crate) fn convert_printed(&self, id: value::LazyFunId) -> R<()> {
        let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
        if pending.graph().is_none()
            && self.may_have_effects(pending.entry().body, &pending.entry().env)
        {
            return Err(Fault::unsupported(
                "effects of a stored function TLC builds as it prints a trace",
            ));
        }
        Value::LazyFun(id).convert_shown(self.budget()).map(drop)
    }

    /// Records that TLC may have converted function `id` or be about to
    pub(crate) fn leave_undecided(&self, id: value::LazyFunId, why: value::Undecided) {
        self.lazy.funs.borrow()[id.0 as usize].leave_undecided(why);
    }

    /// How many functions have been converted in place, each for every state and definition
    /// that shares it
    pub(crate) fn functions_converted(&self) -> u64 {
        self.lazy.converted.get()
    }

    /// Leaves function `id`, which the search converted to compare a state, as TLC holds it
    /// where its own comparison never came to the function
    pub(crate) fn leave_unconverted(&self, id: value::LazyFunId) -> R<()> {
        let mut funs = self.lazy.funs.borrow_mut();
        let function = &mut funs[id.0 as usize];
        if self.may_have_effects(function.entry().body, &function.entry().env) {
            return Err(Fault::unsupported(
                "effects of a stored function SYMMETRY compares no part of",
            ));
        }
        if function.graph().is_some() {
            function.leave_unconverted();
            self.lazy.converted.set(self.lazy.converted.get() - 1);
        }
        Ok(())
    }

    /// Runs `run`, which works out what TLC would do or record without TLC evaluating anything,
    /// and leaves every value as TLC holds it: a function it builds is unbuilt again, a set keeps
    /// none of the members it lists, and no effect runs
    pub(super) fn unobserved<T>(&self, run: impl FnOnce() -> T) -> T {
        if self.lazy.unobserved.replace(true) {
            return run();
        }
        let held = self.held_failure();
        let result = {
            let _deferred = self.defer(Deferral::Verification);
            run()
        };
        self.hold_again(held);
        self.lazy.unobserved.set(false);
        let built = self.lazy.built_unobserved.take();
        self.lazy
            .converted
            .set(self.lazy.converted.get() - built.len() as u64);
        let mut funs = self.lazy.funs.borrow_mut();
        for id in built {
            funs[id.0 as usize].leave_unconverted();
        }
        drop(funs);
        result
    }

    fn materialize_fun(&self, id: value::LazyFunId) -> R<Value> {
        let _g = self.enter()?;
        let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
        if let Some(graph) = pending.graph() {
            return Ok(graph.clone());
        }
        // a component of a product or record can contribute duplicate or reordered keys
        let mut indexed = true;
        for set in &pending.entry().sets {
            if short_key_walk(set).is_some_and(|n| n <= 1) {
                continue;
            }
            value::visit_lazy_values(set, &mut |l| {
                indexed &= !value::unstable_walk(l);
            });
        }
        let built = self.build_graph(pending)?;
        self.lazy.funs.borrow()[id.0 as usize].converted(if indexed {
            Conversion::Indexed(built.clone())
        } else {
            Conversion::WholeOnly(built.clone())
        })?;
        self.lazy.converted.set(self.lazy.converted.get() + 1);
        self.built_in_pass(id);
        if self.lazy.unobserved.get() {
            self.lazy.built_unobserved.borrow_mut().push(id);
        }
        Ok(built)
    }

    fn build_graph(&self, pending: value::PendingFunction<LazyFunEntry<'p>>) -> R<Value> {
        pending.materialize(|entry| {
            let budget = self.budget();
            // TLC's `FcnLambdaValue.toFcnRcd` calls `this.params.size()` first, raising a
            // runtime error on non-enumerable domains or 32-bit product overflow
            let mut total = 1u64;
            for (bind, set) in entry.binds.iter().zip(&entry.sets) {
                let sz = value::listing_size(set, budget).inspect_err(|f| {
                    let from = || {
                        self.as_made(entry.maker, || {
                            self.provenance(&bind.set, &entry.env, &entry.ctx.as_ctx())
                        })
                    };
                    self.listing_refused(set, from, None, f);
                })?;
                total = total.saturating_mul(sz);
                if total > i32::MAX as u64 {
                    return Err(Fault::eval(
                        "Overflow when computing the number of elements in a function's domain",
                    ));
                }
            }
            let cx = entry.ctx.as_ctx();
            let build = || {
                self.build_func_cons_eager(
                    entry.binds,
                    &entry.sets,
                    entry.body,
                    &entry.env,
                    &cx,
                    FunctionBuild::Force,
                )
            };
            let mut built = self.as_made(entry.maker, || self.under(entry.entries, build))?;
            for ex in entry.excepts {
                built = self.take_except_val(&built, &ex.path, ex.value)?;
            }
            Ok(built)
        })
    }
}
