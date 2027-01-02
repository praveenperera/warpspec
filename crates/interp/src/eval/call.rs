//! Calling definitions, operator values and functions

use std::rc::Rc;

use warpspec_sema::evaluation::{Defer, FunctionTarget};
use warpspec_sema::hir::{Expr, ExprKind, LocalSlot, OpDef, OpId};
use warpspec_tlc_value::{RuntimeClass, SelectMiss};

use crate::diagnostic::ValueSource;
use crate::error::{Fault, R, TlcError};
use crate::eval::Machine;
use crate::eval::context::Ctx;
use crate::eval::env::{Binding, Closure, Env, lookup, push};
use crate::eval::function::{Applying, Constructor, LazyFunEntry};
use crate::eval::lazy::{Callable, FunctionObject};
use crate::eval::memo::Memo;
use crate::eval::provenance::{Key, Provenance, Shown, holds_graph};
use crate::eval::recursion::{EntryState, RecursiveFunction};
use crate::eval::state_memo::Memoized;
use crate::value::{ActionForm, Value};

/// The refusal of an undefined operator passed to an operator TLC computes in Java: the JVM
/// fails to cast it to a value before the method runs, applied or not
pub(crate) fn undefined_java_operand() -> Fault {
    Fault::unsupported(
        "a constant with no value passed as an operator to one TLC computes in Java, which fails on it by a Java cast",
    )
}

/// An action application either tests a built entry or walks a lambda's body
pub(crate) enum ActionApplication<'p> {
    Value(Value),
    Walk(&'p Expr, Env<'p>),
}

impl<'p> Machine<'p> {
    pub(crate) fn local(&self, s: LocalSlot, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let (b, frame) = lookup(env, s);
        match b {
            Binding::Val(v, _) => Ok(v.clone()),
            Binding::Thunk(x, tenv) => self.held(x, tenv, cx),
            Binding::Arg(x, tenv, memo) => {
                match memo.get_callable(cx, self, None) {
                    Some(Callable::Val(v, _)) => return Ok(v),
                    Some(lambda) => {
                        let v = self.held_value(lambda, cx)?;
                        memo.put(cx, &v);
                        return Ok(v);
                    }
                    None => {}
                }
                let v = self.held(x, tenv, cx)?;
                memo.put(cx, &v);
                Ok(v)
            }
            Binding::Let(d, from, memo) => {
                if !d.params.is_empty() {
                    return Err(Fault::unsupported("an operator used as a value"));
                }
                let keep = memo.may_keep();
                if keep {
                    match memo.get_callable(cx, self, Some(frame)) {
                        Some(Callable::Val(v, _)) => return Ok(v),
                        Some(lambda) => {
                            let v = self.held_value(lambda, cx)?;
                            memo.put(cx, &v);
                            return Ok(v);
                        }
                        None => {}
                    }
                }
                let fenv = self.let_env(d, *from, frame);
                let v = self.held(&d.body, &fenv, cx)?;
                if keep {
                    memo.put(cx, &v);
                }
                Ok(v)
            }
            Binding::Op(c) => match c {
                Closure::Global(id) if self.prog.hir.ops[*id].params.is_empty() => {
                    self.call_global(*id, &[], env, cx)
                }
                _ => Err(Fault::unsupported("an operator used as a value")),
            },
        }
    }

    /// Whether each use of the definition with this body is a function of its own that TLC holds
    /// unbuilt here. One built at another use differs: it has no value at a key longer than its
    /// bounds
    fn holds_afresh(&self, body: &Expr) -> bool {
        self.lazy.keep.get()
            && matches!(&body.kind, ExprKind::FuncCons(binds, _) if binds.len() > 1)
    }

    pub(super) fn call_global_lazy(
        &self,
        id: OpId,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        mode: FunctionTarget,
    ) -> R<Callable<'p>> {
        let op = &self.prog.hir.ops[id];
        check_arity(op, args)?;
        let cache = self.prog.cache(id);
        if op.params.is_empty() {
            // a definition SpecProcessor failed to compute is left to the caller's EvalControl
            if let Some(v) = self.folded(id)? {
                return Ok(Callable::Val(v, ValueSource::Unsourced));
            }
            if op.rec_fn
                && let ExprKind::FuncCons(binds, body) = &op.body.kind
            {
                let RecursiveFunction { sets, state } = self.recursive_function(id, binds, cx)?;
                let object = match state {
                    EntryState::Startup => FunctionObject::Definition(id),
                    EntryState::Use | EntryState::Captured(_) => {
                        FunctionObject::made(FunctionTarget::KeepLazy)
                    }
                };
                return Ok(Callable::Lambda {
                    binds,
                    sets,
                    body,
                    env: None,
                    state,
                    object,
                });
            }
            let body_mode = if op.rec_fn {
                FunctionTarget::KeepLazy
            } else {
                mode
            };
            let frames = self.definition_env(id, env);
            if frames.is_some() || self.holds_afresh(&op.body) {
                return self.eval_lazy_mode(&op.body, &frames, cx, body_mode);
            }
            // use `subst` / `state_memo` only when already cached; never force an uncached
            // function constructor eagerly under KeepLazy, as TLC evaluates only the applied entry
            if let Some(memo) = &cache.subst {
                if let Some(v) = memo.get(cx) {
                    return Ok(Callable::Val(v, self.built_by(&op.body, &None, cx)));
                }
                let res = self.eval_lazy_mode(&op.body, &None, cx, body_mode)?;
                if let Callable::Val(v, _) = &res {
                    memo.put(cx, v);
                }
                return Ok(res);
            }
            if let Some(memo) = &cache.state_memo {
                let key = match memo.get(self, op, cx)? {
                    Memoized::Hit(v) => {
                        return Ok(Callable::Val(v, self.built_by(&op.body, &None, cx)));
                    }
                    Memoized::Miss(key) => key,
                };
                let res = self.eval_lazy_mode(&op.body, &None, cx, body_mode)?;
                if let (Some(key), Callable::Val(v, _)) = (key, &res) {
                    memo.put(key, v);
                }
                return Ok(res);
            }
            return self.eval_lazy_mode(&op.body, &None, cx, body_mode);
        }
        if let Some(owner) = self.prog.hir.ops.saved_domain_owner(id) {
            let entry = self.saved_entry(op, owner, args, env, cx)?;
            return self.eval_entry(entry.body, &entry.env, &entry.state, cx, mode);
        }
        let slots = self.global_args(id, args, env, cx)?;
        let fenv = push(&None, slots);
        let mode = if op.rec_fn {
            FunctionTarget::KeepLazy
        } else {
            mode
        };
        self.eval_lazy_mode(&op.body, &fenv, cx, mode)
    }

    /// [`Machine::call_closure`], leaving a function the call gives unbuilt
    pub(super) fn call_closure_lazy(
        &self,
        c: &Closure<'p>,
        applied: &'p Expr,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        mode: FunctionTarget,
    ) -> R<Callable<'p>> {
        match c {
            Closure::Global(id) => self.call_global_lazy(*id, args, env, cx, mode),
            Closure::Lambda(l, lenv) => {
                let slots = args
                    .iter()
                    .map(|a| self.arg_binding(a, 0, env, cx, Defer::FirstUse))
                    .collect::<R<Vec<_>>>()?;
                if slots.len() != l.params as usize {
                    return Err(Fault::unsupported("a LAMBDA applied to the wrong arity"));
                }
                let fenv = push(lenv, slots);
                self.eval_lazy_mode(&l.body, &fenv, cx, mode)
            }
            Closure::Let(d, frame) => {
                let fenv = Some(frame.clone());
                if d.params.is_empty() {
                    return self.eval_lazy_mode(&d.body, &fenv, cx, mode);
                }
                let slots = args
                    .iter()
                    .zip(&d.params)
                    .map(|(a, &k)| self.arg_binding(a, k, env, cx, Defer::FirstUse))
                    .collect::<R<Vec<_>>>()?;
                let fenv = push(&fenv, slots);
                self.eval_lazy_mode(&d.body, &fenv, cx, mode)
            }
            Closure::Undefined => Err(self.undefined_application(applied)),
        }
    }

    /// Evaluates the entry `body` of a function used in `cx`, whose entries read `state`. A
    /// function the entry returns unbuilt was built on that state too, and keeps it
    pub(super) fn eval_entry(
        &self,
        body: &'p Expr,
        env: &Env<'p>,
        state: &EntryState,
        cx: &Ctx,
        mode: FunctionTarget,
    ) -> R<Callable<'p>> {
        let mut result = self.eval_lazy_mode(body, env, &state.context(cx), mode)?;
        if let Callable::Lambda { state: own, .. } = &mut result {
            *own = state.of_result(own.clone());
        }
        Ok(result)
    }

    /// Applies `target`, what `f` gives, to `args`, evaluating the body lazily under `result_mode` when `Some`
    pub(super) fn apply_callable(
        &self,
        (f, target): (&'p Expr, Callable<'p>),
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        result_mode: Option<FunctionTarget>,
    ) -> R<Callable<'p>> {
        let shared;
        let (binds, sets, body, fenv, state) = match target {
            Callable::Val(fv, source) => {
                let fv = self.taken_whole(fv)?;
                // TLC checks it applies a function before it evaluates the argument
                if !fv.is_fcn() {
                    let reason = format!(
                        "A non-function ({} {fv}) was applied as a function.",
                        fv.describe()
                    );
                    // Tool.evalAppl raises this itself, never through a value's source
                    self.freeze(
                        crate::CheckError::Raised(TlcError::Eval(reason.clone())),
                        None,
                    );
                    return Err(Fault::eval(reason));
                }
                let key = self.function_key(args, env, cx)?;
                if let Value::LazyFun(id) = fv {
                    let graph = self.lazy.funs.borrow()[id.0 as usize].graph().cloned();
                    return self
                        .lazy_fun_apply(id, &key, cx.control)
                        .inspect_err(|fault| {
                            if let Some(graph) = &graph
                                && self.in_diagnostic()
                            {
                                let built = self.operand(f, &fv, env, cx);
                                let source = self.lookup_source(&built, graph, &key.value);
                                let of_key = key.built.as_deref().cloned();
                                let of_key = of_key.unwrap_or(Provenance::UNKNOWN);
                                self.raised_on(source, &[Shown::new(&key.value, of_key)], fault);
                            }
                        })
                        .map(|v| Callable::Val(v, ValueSource::Unknown));
                }
                let Key { value: k, built } = key;
                let of_key = || built.as_deref().cloned().unwrap_or(Provenance::UNKNOWN);
                self.tests_key_width(&fv, &k)?;
                return fv
                    .select_placing_miss(&k, self.budget(), |miss, reason| {
                        // TLC's `TupleValue.apply` and `RecordValue.apply` format only the key
                        // on a wrong-kind key, and only the receiver on a missing index or field
                        let formatted = &[match miss {
                            SelectMiss::WrongKeyKind => Shown::new(&k, of_key()),
                            SelectMiss::OutOfDomain => {
                                Shown::new(&fv, self.operand(f, &fv, env, cx))
                            }
                        }];
                        let source = match source {
                            ValueSource::Unknown => self.receiver(f, &fv, env, cx),
                            known => known,
                        };
                        match source {
                            ValueSource::Built(at) => self.freeze_formatting(
                                crate::CheckError::Raised(TlcError::Sourced(reason.clone())),
                                Some(at.expr()),
                                formatted,
                            ),
                            ValueSource::Viewed(_)
                            | ValueSource::Unsourced
                            | ValueSource::Decoded
                            | ValueSource::Closure(_) => self.freeze_formatting(
                                crate::CheckError::Raised(TlcError::Eval(reason.clone())),
                                None,
                                formatted,
                            ),
                            // only tuple and record misses reach this callback; the expression
                            // frame keeps their source unknown unless we can place it above
                            ValueSource::Unknown | ValueSource::Undecided => {}
                        }
                        Fault::eval(reason)
                    })
                    .inspect_err(|fault| {
                        if matches!(source, ValueSource::Decoded)
                            && matches!(fv, Value::Fun(..))
                            && !k.needs_fingerprint_norm()
                        {
                            self.raised_on(source, &[], fault);
                        } else if self.in_diagnostic() && holds_graph(&fv) {
                            let built = self.operand(f, &fv, env, cx);
                            let source = self.lookup_source(&built, &fv, &k);
                            let formatted = [Shown::new(&fv, built), Shown::new(&k, of_key())];
                            self.raised_on(source, &formatted, fault);
                        }
                    })
                    .map(|v| {
                        Callable::Val(
                            v,
                            match source {
                                ValueSource::Decoded => ValueSource::Decoded,
                                _ => ValueSource::Unknown,
                            },
                        )
                    });
            }
            Callable::Lambda {
                binds,
                sets,
                body,
                env,
                state,
                object,
            } => {
                shared = object.definition();
                (binds, sets, body, env, state)
            }
        };
        let key = self.function_key(args, env, cx)?;
        if let Some(id) = shared {
            self.tests_kept_width(id, binds, &key.value)?;
        }
        let use_cx = cx;
        let cx = &state.context(cx);
        let _domain = self.early_domain(body, &sets);
        let of = Constructor {
            binds,
            sets: &sets,
            body,
            env: &fenv,
        };
        let bound = |at: usize| self.bound_from((f, env, use_cx), (&binds[at], &fenv, cx));
        let (key, inner) = self.bind_lambda_key(of, &key, Applying::Value, &bound, || {
            self.build_func_cons(binds, &sets, body, &fenv, cx)
        })?;
        let (body, inner) = self.bound_entry(body, &inner, &key, &sets)?;
        if let Some(mode) = result_mode {
            self.eval_entry(body, &inner, &state, use_cx, mode)
        } else {
            self.held(body, &inner, cx)
                .map(|v| Callable::Val(v, ValueSource::Unknown))
        }
    }

    /// The bindings of the arguments `args` of the global operator `id`
    fn global_args(
        &self,
        id: OpId,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Vec<Binding<'p>>> {
        let op = &self.prog.hir.ops[id];
        args.iter()
            .zip(&op.params)
            .zip(&op.read_once)
            .map(|((a, &k), &once)| {
                let b = self.arg_binding(a, k, env, cx, Defer::value(once))?;
                // the method fails before it runs, though the body here may never apply it
                if matches!(b, Binding::Op(Closure::Undefined))
                    && self.prog.java_operators.contains(&id)
                {
                    return Err(undefined_java_operand());
                }
                Ok(b)
            })
            .collect()
    }

    /// The binding an argument expression passes for a parameter of arity `arity`
    pub(crate) fn arg_binding(
        &self,
        a: &'p Expr,
        arity: u32,
        env: &Env<'p>,
        _cx: &Ctx,
        defer: Defer,
    ) -> R<Binding<'p>> {
        if arity > 0 {
            return self.operator_argument(a, env).map(Binding::Op);
        }
        Ok(match (defer, &a.kind) {
            (Defer::EachUse | Defer::Once, _) => Binding::Thunk(a, env.clone()),
            // a literal or a variable reads the same value at each use as the one a kept
            // value would hold, and fails alike, so keeping it saves nothing; a bound value
            // is that value already
            (
                Defer::FirstUse,
                ExprKind::Lit(_) | ExprKind::Const(_) | ExprKind::Var(_) | ExprKind::Primed(_),
            ) => Binding::Thunk(a, env.clone()),
            (Defer::FirstUse, ExprKind::Local(s)) => match lookup(env, *s).0 {
                Binding::Val(v, built) => Binding::Val(v.clone(), built.clone()),
                _ => Binding::Arg(a, env.clone(), Memo::default()),
            },
            (Defer::FirstUse, _) => Binding::Arg(a, env.clone(), Memo::default()),
        })
    }

    pub(super) fn call_global(
        &self,
        id: OpId,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let op = &self.prog.hir.ops[id];
        check_arity(op, args)?;
        let cache = self.prog.cache(id);
        if op.params.is_empty() {
            if let Some(v) = self.folded(id)? {
                return Ok(v);
            }
            if op.rec_fn
                && let ExprKind::FuncCons(binds, body) = &op.body.kind
            {
                let RecursiveFunction { sets, state } = self.recursive_function(id, binds, cx)?;
                return match state {
                    EntryState::Startup => self.share_recursive(id, sets),
                    EntryState::Use | EntryState::Captured(_) => {
                        self.build_func_cons(binds, &sets, body, &None, cx)
                    }
                };
            }
            // what TLC's context decides differs between uses, so no value is kept
            let frames = self.definition_env(id, env);
            if frames.is_some() || self.holds_afresh(&op.body) {
                return self.held(&op.body, &frames, cx);
            }
            if let Some(memo) = &cache.subst {
                if let Some(v) = memo.get(cx) {
                    return Ok(v);
                }
                let v = self.held(&op.body, &None, cx)?;
                memo.put(cx, &v);
                return Ok(v);
            }
            if let Some(memo) = &cache.state_memo {
                let key = match memo.get(self, op, cx)? {
                    Memoized::Hit(v) => return Ok(v),
                    Memoized::Miss(key) => key,
                };
                let v = self.held(&op.body, &None, cx)?;
                if let Some(key) = key {
                    memo.put(key, &v);
                }
                return Ok(v);
            }
            return self.held(&op.body, &None, cx);
        }
        if let Some(owner) = self.prog.hir.ops.saved_domain_owner(id) {
            let entry = self.saved_entry(op, owner, args, env, cx)?;
            return self.held(entry.body, &entry.env, &entry.state.context(cx));
        }
        let slots = self.global_args(id, args, env, cx)?;
        let fenv = push(&None, slots);
        self.held(&op.body, &fenv, cx)
    }

    /// The value of the application `applied` of the operator value `c` to `args`
    pub(crate) fn call_closure(
        &self,
        c: &Closure<'p>,
        applied: &'p Expr,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        match c {
            Closure::Global(id) => self.call_global(*id, args, env, cx),
            Closure::Lambda(l, lenv) => {
                let slots = args
                    .iter()
                    .map(|a| self.arg_binding(a, 0, env, cx, Defer::FirstUse))
                    .collect::<R<Vec<_>>>()?;
                if slots.len() != l.params as usize {
                    return Err(Fault::unsupported("a LAMBDA applied to the wrong arity"));
                }
                let fenv = push(lenv, slots);
                self.held(&l.body, &fenv, cx)
            }
            Closure::Let(d, frame) => {
                let fenv = Some(frame.clone());
                if d.params.is_empty() {
                    return self.held(&d.body, &fenv, cx);
                }
                let slots = args
                    .iter()
                    .zip(&d.params)
                    .map(|(a, &k)| self.arg_binding(a, k, env, cx, Defer::FirstUse))
                    .collect::<R<Vec<_>>>()?;
                let fenv = push(&fenv, slots);
                self.held(&d.body, &fenv, cx)
            }
            Closure::Undefined => Err(self.undefined_application(applied)),
        }
    }

    /// TLC's error for the application `applied` of an operator nothing defines, raised before
    /// any argument is evaluated: it names the parameter applied, whatever was passed for it
    fn undefined_application(&self, applied: &Expr) -> Fault {
        match self.prog.applied_parameters.get(&applied.id()) {
            Some(f) => self.eval_error(
                &format!(
                    "In evaluation, the identifier {f} is either undefined or not an operator."
                ),
                applied,
            ),
            None => Fault::Internal("an applied operator parameter without a name".into()),
        }
    }

    /// Calls an operator value on argument values, as the Java of a module override does
    /// (`OpValue.eval` or `apply` under `EvalControl.Clear`)
    pub(crate) fn apply_closure(&self, c: &Closure<'p>, args: Vec<Value>, cx: &Ctx) -> R<Value> {
        let cx = &Ctx {
            control: cx.control.java_callback(),
            ..*cx
        };
        self.call_operator(c, args, cx)
            .map_err(|f| self.leaves_method(f))
    }

    fn call_operator(&self, c: &Closure<'p>, args: Vec<Value>, cx: &Ctx) -> R<Value> {
        let _g = self.enter()?;
        let slots: Vec<Binding<'p>> = args.into_iter().map(Binding::value).collect();
        match c {
            Closure::Global(id) => {
                let op = &self.prog.hir.ops[*id];
                if op.params.len() != slots.len() || op.params.iter().any(|&k| k > 0) {
                    return Err(Fault::unsupported(format!(
                        "{} applied as an operator argument",
                        op.name
                    )));
                }
                let fenv = push(&None, slots);
                self.eval(&op.body, &fenv, cx)
            }
            Closure::Lambda(l, lenv) => {
                if slots.len() != l.params as usize {
                    return Err(Fault::unsupported("a LAMBDA applied to the wrong arity"));
                }
                let fenv = push(lenv, slots);
                self.eval(&l.body, &fenv, cx)
            }
            Closure::Let(d, frame) => {
                if d.params.len() != slots.len() || d.params.iter().any(|&k| k > 0) {
                    return Err(Fault::unsupported(format!(
                        "{} applied as an operator argument",
                        d.name
                    )));
                }
                let fenv = push(&Some(frame.clone()), slots);
                self.eval(&d.body, &fenv, cx)
            }
            Closure::Undefined => Err(undefined_java_operand()),
        }
    }

    /// Tool.getInitStatesAppl builds reducible constructors before the key
    /// while getNextStatesApplSwitch requests KeepLazy on the target alone
    pub(crate) fn action_application(
        &self,
        f: &'p Expr,
        control: FunctionTarget,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<ActionApplication<'p>> {
        let _lazy = self.enter_lazy();
        let target = match control {
            FunctionTarget::Reduce => self.eval_lazy_mode(f, env, cx, control)?,
            FunctionTarget::KeepLazy => self.eval_target(f, env, cx)?,
        };
        let mut updated = None;
        let target = if let Callable::Val(Value::LazyFun(id), source) = target {
            let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
            match pending.action_form(|entry| self.entries_step_once(entry))? {
                ActionForm::Tested => Callable::Val(Value::LazyFun(id), source),
                ActionForm::Walked(entry) => {
                    if !entry.excepts.is_empty() {
                        updated = Some((id, entry.excepts.clone()));
                    }
                    Callable::Lambda {
                        binds: entry.binds,
                        sets: entry.sets.clone(),
                        body: entry.body,
                        env: entry.env.clone(),
                        state: EntryState::Use,
                        object: FunctionObject::Made {
                            value: Rc::new(Value::LazyFun(id).into()),
                            entries: entry.entries,
                        },
                    }
                }
            }
        } else {
            target
        };
        let Callable::Lambda {
            binds,
            sets,
            body,
            env: fenv,
            object,
            ..
        } = target
        else {
            if matches!(
                target,
                Callable::Val(ref v, _)
                    if !matches!(v, Value::LazyFun(_))
                        && v.runtime_class() == RuntimeClass::FcnLambda
            ) {
                return Err(Fault::unsupported(
                    "an action through a stored unbuilt function without its closure",
                ));
            }
            let Callable::Val(v, _) = self.apply_callable((f, target), args, env, cx, None)? else {
                unreachable!("a built function returns a value")
            };
            return Ok(ActionApplication::Value(v));
        };
        // an action walks the entry on the step being built, not on the function's state
        let arg = self.function_key(args, env, cx)?;
        if let Some(id) = object.definition() {
            self.tests_kept_width(id, binds, &arg.value)?;
        }
        let of = Constructor {
            binds,
            sets: &sets,
            body,
            env: &fenv,
        };
        let bound = |at: usize| self.bound_from((f, env, cx), (&binds[at], &fenv, cx));
        let (arg, out) = self.bind_lambda_key(of, &arg, Applying::Action(f), &bound, || {
            self.build_func_cons(binds, &sets, body, &fenv, cx)
        })?;
        // TLC walks the body even where an update replaced the entry, which drops the update
        if let Some((id, excepts)) = updated
            && self.updates_entry(&excepts, &arg.value)?
        {
            return self
                .lazy_fun_apply(id, &arg, cx.control)
                .map(ActionApplication::Value);
        }
        let (body, inner) = self.bound_entry(body, &out, &arg, &sets)?;
        Ok(ActionApplication::Walk(body, inner))
    }

    /// Whether an action through any entry of `function` takes one step where the entry is true
    fn entries_step_once(&self, function: &LazyFunEntry<'p>) -> bool {
        let LazyFunEntry {
            binds, body, env, ..
        } = function;
        let Some(helper) = self.function_helper(body, env, binds.len()) else {
            return is_one_step(body, 0, &|_, _| false);
        };
        let itself = |call: &Expr, lets: u32| match (&call.kind, &body.kind) {
            (ExprKind::Call(called, _), ExprKind::Call(own, _)) => called == own,
            // past the LETs around the call, one frame holds the entry's parameters, and the
            // next the LET defining it
            (ExprKind::CallLocal(called, _), ExprKind::CallLocal(own, _)) => {
                called.depth == lets + 1 && called.idx == own.idx
            }
            _ => false,
        };
        (helper.body.function_result()).is_some_and(|entry| is_one_step(entry, 0, &itself))
    }
}

/// Whether an action through `e` takes one step where `e` is true, as testing its value does.
/// `itself` tells a call of the function whose entry `e` is, under that many LETs of the entry
fn is_one_step(e: &Expr, lets: u32, itself: &dyn Fn(&Expr, u32) -> bool) -> bool {
    use ExprKind::*;
    let one = |e: &Expr| is_one_step(e, lets, itself);
    match &e.kind {
        Lit(_) | Const(_) | Var(_) => true,
        Not(_) | Neq(..) | NotIn(..) => true,
        Eq(left, _) | In(left, _) => !may_name_primed(left),
        And(parts) => parts.iter().all(one),
        Label(inner) => one(inner),
        Let(_, inner) => is_one_step(inner, lets + 1, itself),
        If(_, then, other) => one(then) && one(other),
        Case(arms, other) => {
            arms.iter().all(|(_, arm)| one(arm)) && other.as_deref().is_none_or(one)
        }
        _ => itself(e, lets),
    }
}

/// Whether `e` may stand for a primed variable, which an action assigns
fn may_name_primed(e: &Expr) -> bool {
    use ExprKind::*;
    match &e.kind {
        Primed(_) | Prime(_) | Call(..) | CallLocal(..) | OpRef(_) | Label(_) => true,
        // the entry's own bound holds a value
        Local(slot) => slot.depth > 0,
        _ => false,
    }
}

/// Refuses a call the resolver built with another number of arguments than the operator takes,
/// before a cached, folded or saved value could answer it
pub(super) fn check_arity(op: &OpDef, args: &[Expr]) -> R<()> {
    match args.len() == op.params.len() {
        true => Ok(()),
        false => Err(Fault::unsupported(format!(
            "{} applied to {} arguments",
            op.name,
            args.len()
        ))),
    }
}
