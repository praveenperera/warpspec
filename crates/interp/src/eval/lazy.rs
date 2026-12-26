//! Evaluating a function's target or a domain with TLC's KeepLazy, and TLC's lazy values

use warpspec_sema::evaluation::{Constructor, FunctionTarget};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind};

use crate::diagnostic::ValueSource;
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::context::{Ctx, SnapCtx, SnapSt};
use crate::eval::env::{Binding, Closure, Env, lookup};
use crate::eval::filter::LazyFilterEntry;
use crate::eval::function::{FunctionBuild, LazyExcept, LazyFunEntry};
use crate::eval::members::Members;
use crate::eval::node::Branch;
use crate::eval::recursion::EntryState;
use crate::value::{self, Items, Lazy, LazySet, Value};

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
    },
}

impl<'p> Machine<'p> {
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

    /// `r`, computed eagerly for `what`, which TLC computes only where it is used: an error
    /// there may be one TLC never meets or reports as another, so the interpreter cannot
    /// report it as TLC would. In a fold it only has to fail as TLC's does, since TLC drops
    /// whichever error it is: nothing there comes from a state, so each set still has the form
    /// TLC built it in
    pub(super) fn lazily<T>(&self, r: R<T>, what: &str) -> R<T> {
        match r {
            Err(f) if f.is_tlc_error() && !self.in_fold() => Err(Fault::unsupported(format!(
                "an error in {what}, which TLC evaluates only where it is used: {}",
                f.message()
            ))),
            r => r,
        }
    }

    pub(super) fn eval_target(&self, f: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Callable<'p>> {
        let prev = self.lazy.keep.replace(true);
        let target = self.eval_lazy_mode(f, env, cx, FunctionTarget::KeepLazy);
        self.lazy.keep.set(prev);
        target
    }

    /// TLC passes the caller's evaluation control to the operand of `DOMAIN`
    pub(crate) fn eval_domain(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let _lazy = self.enter_lazy();
        let mode = if self.lazy.keep.get() {
            FunctionTarget::KeepLazy
        } else {
            FunctionTarget::Reduce
        };
        match self.eval_lazy_mode(e, env, cx, mode)? {
            Callable::Lambda { sets, .. } => {
                if sets.len() == 1 {
                    Ok(sets.into_iter().next().expect("one bound"))
                } else {
                    Ok(Value::Lazy(LazySet::new(Lazy::Product(sets))))
                }
            }
            Callable::Val(v, _) => v.domain(self.budget()),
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
        self.frame(e, || self.lazy_node(e, env, cx, mode))
    }

    fn lazy_node(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
        mode: FunctionTarget,
    ) -> R<Callable<'p>> {
        let _g = self.enter()?;
        if let Some(entry) = self.recursive_entry(e, env, cx)? {
            return self.eval_entry(entry.body, &entry.env, entry.state, cx, mode);
        }
        if let Branch::Into { expr, env: inner } = self.branch(e, env, cx)? {
            return self.eval_lazy_mode(expr, inner.as_ref().unwrap_or(env), cx, mode);
        }
        match &e.kind {
            ExprKind::FuncCons(binds, body) => {
                let sets = self.bind_sets(binds, env, cx)?;
                let recursive = self
                    .function_helper(body, env, binds.len())
                    .is_some_and(|helper| helper.recursive);
                if Constructor::of(recursive, sets.iter().map(value::is_reducible)).builds(mode) {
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
                })
            }
            ExprKind::App(f, args) => {
                let target = self.eval_target(f, env, cx)?;
                self.apply_callable(target, args, env, cx, Some(mode))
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
                    Binding::Val(v) if args.is_empty() => {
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
                        if let Some(c) = memo.get_callable(cx, self.budget(), None) {
                            return Ok(c);
                        }
                        let res = self.eval_lazy_mode(x, tenv, cx, mode)?;
                        memo.put_callable(cx, &res, None, &self.lazy.cyclic_frames);
                        Ok(res)
                    }
                    Binding::Let(d, from, memo) if d.params.is_empty() => {
                        let keep = d.memo || from.keeps_values();
                        if keep && let Some(c) = memo.get_callable(cx, self.budget(), Some(frame)) {
                            return Ok(c);
                        }
                        let fenv = Some(frame.clone());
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

    /// Which expression built the value `e` evaluates to in `env` and `cx`, as TLC's call-stack
    /// tool records it as the value's source: the one owner of a value's source for an
    /// assignment and for a function application's receiver. It follows only the bindings and
    /// definitions that pass a value on unchanged, and is [`ValueSource::Unknown`] wherever
    /// the value's source depends on more than the expression
    pub(crate) fn built_by(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> ValueSource {
        if !self.in_diagnostic() {
            return ValueSource::Unknown;
        }
        let (mut e, mut env, mut cx) = (e, env.clone(), *cx);
        // a chain of definitions longer than this is refused rather than followed
        for _ in 0..32 {
            if let Branch::Into { expr, env: inner } = Branch::unguarded(e, &env) {
                e = expr;
                env = inner.unwrap_or(env);
                continue;
            }
            match &e.kind {
                // Tool.evalAppl sets the source of the tuples, records and sets it builds, and of
                // the operand a set operator returns. Fingerprinting a state evaluates with no
                // call-stack tool, which sets none
                ExprKind::Tuple(_)
                | ExprKind::Record(_)
                | ExprKind::SetEnum(_)
                | ExprKind::SetMap(..)
                | ExprKind::FuncSet(..)
                | ExprKind::RecordSet(_)
                | ExprKind::Product(_)
                | ExprKind::Builtin(
                    BuiltinId::Union
                    | BuiltinId::Intersect
                    | BuiltinId::SetMinus
                    | BuiltinId::BigUnion
                    | BuiltinId::Domain
                    | BuiltinId::Subset,
                    _,
                ) => {
                    return self.built_at(e);
                }
                // a cfg constant, a definition SpecProcessor computed at startup, or the result
                // of a module's Java method
                ExprKind::Const(_)
                | ExprKind::Builtin(
                    BuiltinId::Range | BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings,
                    _,
                ) => return ValueSource::Unsourced,
                ExprKind::Var(i) => return self.var_source(i.index(), false, &cx),
                ExprKind::Primed(i) => return self.var_source(i.index(), true, &cx),
                ExprKind::Prime(x) if !cx.primed => {
                    e = x;
                    cx = cx.primed();
                }
                ExprKind::Local(s) => {
                    let (b, frame) = lookup(&env, *s);
                    match b {
                        Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => {
                            let tenv = tenv.clone();
                            e = x;
                            env = tenv;
                        }
                        Binding::Let(d, ..) if d.params.is_empty() => {
                            let frame = Some(frame.clone());
                            e = &d.body;
                            env = frame;
                        }
                        Binding::Val(_) | Binding::Op(_) | Binding::Let(..) => {
                            return ValueSource::Unknown;
                        }
                    }
                }
                ExprKind::Call(id, args) if args.is_empty() => {
                    let op = &self.prog.hir.ops[*id];
                    if !op.params.is_empty() || op.rec_fn {
                        return ValueSource::Unknown;
                    }
                    if self.may_keep(*id) {
                        return match self.prog.cache(*id).memo.borrow().value().is_some() {
                            true => ValueSource::Unsourced,
                            false => ValueSource::Unknown,
                        };
                    }
                    e = &op.body;
                    env = None;
                }
                _ => return ValueSource::Unknown,
            }
        }
        ValueSource::Unknown
    }

    /// The source `Tool.setSource` gives a value TLC builds at `e`, which only its call-stack tool
    /// does
    pub(crate) fn built_at(&self, e: &Expr) -> ValueSource {
        match self.untraced() {
            true => ValueSource::Unsourced,
            false => ValueSource::Built(e.id()),
        }
    }

    /// The source of `v`, the value `e` evaluated to in `env` and `cx`: what the value itself
    /// tells of it, else what the expression does ([`Self::built_by`])
    pub(crate) fn receiver(&self, e: &'p Expr, v: &Value, env: &Env<'p>, cx: &Ctx) -> ValueSource {
        match self.source_of(v) {
            ValueSource::Unknown => self.built_by(e, env, cx),
            known => known,
        }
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
                ValueSource::Unsourced
            }
            _ => self.between(self.receiver(a, x, env, cx), self.receiver(b, y, env, cx)),
        }
    }

    /// A nested operand needs a value slot even for an unapplied lambda
    pub(super) fn eval_component(&self, x: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        match self.eval_lazy_mode(x, env, cx, FunctionTarget::KeepLazy)? {
            Callable::Val(v, _) => Ok(v),
            Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state,
            } => self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
                binds,
                sets,
                body,
                env,
                ctx: SnapCtx::from_ctx(state.context(cx)),
                excepts: Vec::new(),
            })),
        }
    }
}

impl<'p> value::LazyEval for Machine<'p> {
    fn filter_member(&self, id: value::LazyFilterId, x: &Value) -> R<bool> {
        self.filter_test(id, x)
            .inspect_err(|f| self.leaves_filter(id, &self.filter_set(id), f))
    }

    fn filter_base(&self, id: value::LazyFilterId) -> R<Value> {
        Ok(self.filter_set(id))
    }

    fn filter_materialize(&self, id: value::LazyFilterId) -> R<Value> {
        let out = self.filter_walk(id, true)?;
        Value::set_unsized(out, self.budget(), false)
    }

    fn filter_elements(&self, id: value::LazyFilterId) -> R<Items<Value>> {
        let out = self.filter_walk(id, false)?;
        self.budget().items(out)
    }

    fn filter_is_empty(&self, id: value::LazyFilterId) -> R<bool> {
        let holds_none = || {
            let _g = self.enter()?;
            let entry = self.lazy.filters.borrow()[id.0 as usize].clone();
            let budget = self.budget();
            let non_enum = match &entry.set {
                Value::Set(_) => false,
                Value::Lazy(l) => {
                    matches!(&**l, Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_))
                }
                _ => true,
            };
            if non_enum {
                return Err(Fault::eval(format!(
                    "Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable",
                    entry.set
                )));
            }
            let members = Members::of(&entry.set, budget)?;
            for i in 0..members.len() {
                budget.tick()?;
                let x = members.get(i, budget)?;
                if entry.test(self, &x)? {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        holds_none().inspect_err(|f| self.leaves_filter(id, &self.filter_set(id), f))
    }

    fn fun_domain(&self, id: value::LazyFunId) -> R<Value> {
        let funs = self.lazy.funs.borrow();
        let entry = funs[id.0 as usize].entry();
        if entry.sets.len() == 1 {
            Ok(entry.sets[0].clone())
        } else {
            Ok(Value::Lazy(LazySet::new(Lazy::Product(entry.sets.clone()))))
        }
    }

    fn fun_select(&self, id: value::LazyFunId, k: &Value) -> R<Option<Value>> {
        self.inside_value(|| self.lazy_fun_select(id, k))
    }

    fn fun_materialize(&self, id: value::LazyFunId) -> R<Value> {
        self.materialize_fun(id)
            .inspect_err(|f| self.leaves_function(id, f))
    }
}

impl<'p> Machine<'p> {
    fn materialize_fun(&self, id: value::LazyFunId) -> R<Value> {
        let _g = self.enter()?;
        let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
        pending.materialize(|entry| {
            let budget = self.budget();
            // TLC's `FcnLambdaValue.toFcnRcd` calls `this.params.size()` first, raising a
            // runtime error on non-enumerable domains or 32-bit product overflow
            let mut total = 1u64;
            for set in &entry.sets {
                let sz = value::tlc_size(set, budget)
                    .inspect_err(|f| self.raised_on(self.source_of(set), &[], f))?;
                total = total.saturating_mul(sz);
                if total > *self.prog.integers.range().end() as u64 {
                    if self.prog.integers == crate::IntegerPolicy::Math {
                        return Err(Fault::unsupported(
                            "function domain size exceeds the signed 64-bit range",
                        ));
                    }
                    return Err(Fault::eval(
                        "Overflow when computing the number of elements in a function's domain",
                    ));
                }
            }
            let cx = entry.ctx.as_ctx();
            let mut built = self.build_func_cons_eager(
                entry.binds,
                &entry.sets,
                entry.body,
                &entry.env,
                &cx,
                FunctionBuild::Force,
            )?;
            for ex in entry.excepts {
                built = self.take_except_val(&built, &ex.path, ex.value)?;
            }
            Ok(built)
        })
    }
}
