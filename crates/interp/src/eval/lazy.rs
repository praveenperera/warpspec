//! Evaluating a function's target or a domain with TLC's KeepLazy, and TLC's lazy values

use warpspec_sema::evaluation::{Constructor, FunctionTarget};
use warpspec_sema::hir::{Bind, Expr, ExprKind};

use crate::diagnostic::ValueSource;
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::context::{Ctx, SnapCtx, SnapSt};
use crate::eval::env::{
    Binding, Closure, Env, LetFrom, destructure_slots, let_frame, lookup, push,
};
use crate::eval::filter::LazyFilterEntry;
use crate::eval::function::{FunctionBuild, LazyExcept, LazyFunEntry};
use crate::eval::members::Members;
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
            self.memory
                .admit_value_growth(extra, || "lazy function closure".to_string())?;
        }
        let id = self
            .lazy_funs
            .borrow_mut()
            .insert(pending, value::LazyFunId, &self.memory)?;
        Ok(Value::LazyFun(id))
    }

    /// Stores a lazy filter closure in the arena and returns its opaque lazy set value
    pub(super) fn alloc_lazy_filter(&self, entry: LazyFilterEntry<'p>) -> R<Value> {
        let extra =
            Self::snap_bytes(&entry.ctx.cur).saturating_add(Self::snap_bytes(&entry.ctx.next));
        if extra > 0 {
            self.memory
                .admit_value_growth(extra, || "lazy filter closure".to_string())?;
        }
        let id = self
            .lazy_filters
            .borrow_mut()
            .insert(entry, value::LazyFilterId, &self.memory)?;
        Ok(Value::Lazy(LazySet::new(Lazy::Filter(id))))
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
        let prev = self.keep_lazy.replace(true);
        let target = self.eval_lazy_mode(f, env, cx, FunctionTarget::KeepLazy);
        self.keep_lazy.set(prev);
        target
    }

    /// TLC passes the caller's evaluation control to the operand of `DOMAIN`
    pub(crate) fn eval_domain(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let _lazy = self.enter_lazy();
        let mode = if self.keep_lazy.get() {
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
        match &e.kind {
            ExprKind::FuncCons(binds, body) => {
                let sets = self.bind_sets(binds, env, cx)?;
                let recursive = matches!(
                    self.function_helper(body, env, binds.len()),
                    Some((_, _, true))
                );
                if Constructor::of(recursive, sets.iter().map(value::is_reducible)).builds(mode) {
                    return self
                        .build_func_cons_eager(
                            binds,
                            &sets,
                            body,
                            env,
                            cx,
                            FunctionBuild::Construct(self.effects.get()),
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
            ExprKind::Label(x) => self.eval_lazy_mode(x, env, cx, mode),
            ExprKind::If(c, t, f) => {
                if self.bool(c, env, cx)? {
                    self.eval_lazy_mode(t, env, cx, mode)
                } else {
                    self.eval_lazy_mode(f, env, cx, mode)
                }
            }
            ExprKind::Case(arms, other) => {
                for (p, x) in arms {
                    if self.bool(p, env, cx)? {
                        return self.eval_lazy_mode(x, env, cx, mode);
                    }
                }
                match other {
                    Some(o) => self.eval_lazy_mode(o, env, cx, mode),
                    None => Err(self.evaluator_fault(self.located_error(
                        e,
                        "Attempted to evaluate a CASE with no conditions true.".into(),
                    ))),
                }
            }
            ExprKind::Let(g, body) => {
                let env = let_frame(g, env, LetFrom::Expression);
                self.eval_lazy_mode(body, &env, cx, mode)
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
                        memo.put_callable(cx, &res, None, &self.cyclic_frames);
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
                            memo.put_callable(cx, &res, Some(frame), &self.cyclic_frames);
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
            match &e.kind {
                // fingerprinting a state evaluates with no call-stack tool, which sets none
                ExprKind::Tuple(_) | ExprKind::Record(_) if self.untraced() => {
                    return ValueSource::Unsourced;
                }
                // Tool.evalAppl sets the source of the TupleValue and RecordValue it builds
                ExprKind::Tuple(_) | ExprKind::Record(_) => return ValueSource::Built(e.id()),
                // a cfg constant, or a definition SpecProcessor computed at startup
                ExprKind::Const(_) => return ValueSource::Unsourced,
                ExprKind::Var(i) => return self.var_source(i.index(), false, &cx),
                ExprKind::Primed(i) => return self.var_source(i.index(), true, &cx),
                ExprKind::Prime(x) if !cx.primed => {
                    e = x;
                    cx = cx.primed();
                }
                ExprKind::Label(x) => e = x,
                ExprKind::Let(g, body) => {
                    env = let_frame(g, &env, LetFrom::Expression);
                    e = body;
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
        let _g = self.enter()?;
        let entry = self.lazy_filters.borrow()[id.0 as usize].clone();
        let budget = self.budget();
        if !value::member(x, &entry.set, budget).map_err(Fault::demote_module)? {
            return Ok(false);
        }
        let slots = destructure_slots(entry.bind, x)?;
        let env2 = push(&entry.env, slots);
        let cx = entry.ctx.as_ctx();
        self.bool(entry.body, &env2, &cx)
            .map_err(Fault::demote_module)
    }

    fn filter_base(&self, id: value::LazyFilterId) -> R<Value> {
        Ok(self.lazy_filters.borrow()[id.0 as usize].set.clone())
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

    fn fun_domain(&self, id: value::LazyFunId) -> R<Value> {
        let funs = self.lazy_funs.borrow();
        let entry = funs[id.0 as usize].entry();
        if entry.sets.len() == 1 {
            Ok(entry.sets[0].clone())
        } else {
            Ok(Value::Lazy(LazySet::new(Lazy::Product(entry.sets.clone()))))
        }
    }

    fn fun_select(&self, id: value::LazyFunId, k: &Value) -> R<Option<Value>> {
        self.lazy_fun_select(id, k)
    }

    fn fun_materialize(&self, id: value::LazyFunId) -> R<Value> {
        let _g = self.enter()?;
        let pending = self.lazy_funs.borrow()[id.0 as usize].clone();
        pending.materialize(|entry| {
            let budget = self.budget();
            // TLC's `FcnLambdaValue.toFcnRcd` calls `this.params.size()` first, raising a
            // runtime error on non-enumerable domains or 32-bit product overflow
            let mut total = 1u64;
            for set in &entry.sets {
                let sz = value::tlc_size(set, budget)?;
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
