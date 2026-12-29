//! Building, applying and updating functions, built or lazy

use std::borrow::Cow;

use warpspec_sema::hir::{Bind, Expr, PathEl};
use warpspec_tlc_value::FcnKind;

use crate::error::{Fault, R, TlcError};
use crate::eval::Machine;
use crate::eval::context::{Control, Ctx, SnapCtx};
use crate::eval::effects::{Deferral, Effects};
use crate::eval::env::{Binding, Env, destructure_slots, push};
use crate::eval::members::Members;
use crate::value::{self, Dom, FunctionView, Items, Lazy, Value};

/// Materialize only the outer function for Java's toFcnRcd and toRcd conversions
pub(crate) fn concrete_function<'v>(v: &'v Value, budget: value::Budget<'_>) -> R<Cow<'v, Value>> {
    match v {
        Value::LazyFun(id) => Ok(Cow::Owned(budget.lazy_eval()?.fun_materialize(*id)?)),
        _ => Ok(Cow::Borrowed(v)),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FunctionBuild {
    Construct(Effects),
    Force,
}

/// Only application supplies a new control and requires an exact tuple argument
#[derive(Clone, Copy)]
enum LazyAccess {
    Apply(Control),
    Select,
}

enum LambdaFailure {
    Outside,
    Pattern(LazyAccess),
}

/// One deferred `EXCEPT` update on a lazy function (`FcnLambdaValue.excepts`)
#[derive(Clone)]
pub(crate) struct LazyExcept {
    pub path: Vec<Value>,
    pub value: Value,
}

/// Matched `EXCEPT` updates at a key of a lazy function (`FcnLambdaValue.ExceptMatch`)
struct ExceptMatch {
    replacement: Option<Value>,
    suffixes: Vec<LazyExcept>,
}

/// Closure state of a lazy function (`FcnLambdaValue`) addressed by [`value::LazyFunId`]
#[derive(Clone)]
pub(crate) struct LazyFunEntry<'p> {
    pub binds: &'p [Bind],
    pub sets: Vec<Value>,
    pub body: &'p Expr,
    pub env: Env<'p>,
    pub ctx: SnapCtx,
    pub excepts: Vec<LazyExcept>,
}

impl<'p> Machine<'p> {
    /// Materializes a function constructor `[binds |-> body]` from already-evaluated bound sets
    /// `sets` in `env`, or holds it as a lazy `FcnLambdaValue` until TLC needs to list its bounds
    pub(super) fn build_func_cons(
        &self,
        binds: &'p [Bind],
        sets: &[Value],
        body: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        // Tool tests Reducible, not whether a finite walk happens to succeed
        if !sets.iter().all(value::is_reducible) {
            return self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
                binds,
                sets: sets.to_vec(),
                body,
                env: env.clone(),
                ctx: SnapCtx::from_ctx(cx),
                excepts: Vec::new(),
            }));
        }
        self.build_func_cons_eager(
            binds,
            sets,
            body,
            env,
            cx,
            FunctionBuild::Construct(Effects::Deferred(Deferral::FunctionEntries)),
        )
    }

    /// Eagerly materializes a function constructor `[binds |-> body]` to a canonical function value
    pub(super) fn build_func_cons_eager(
        &self,
        binds: &'p [Bind],
        sets: &[Value],
        body: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
        build: FunctionBuild,
    ) -> R<Value> {
        let mut kv = Vec::new();
        let single = binds.len() == 1;
        let speculative =
            matches!(build, FunctionBuild::Construct(_)) && !sets.iter().all(value::is_reducible);
        let mut keys: Vec<Value> = Vec::new();
        let _domain = self.early_domain(body, sets);
        let walked = self.each_binding_keys(binds, sets, env, &mut keys, &mut |env, keys| {
            let k = if single {
                keys[0].clone()
            } else {
                // one key a bound name
                Value::tuple(Items::small(keys.to_vec()))
            };
            let v = {
                let _deferred = match build {
                    FunctionBuild::Construct(Effects::Run) => None,
                    FunctionBuild::Construct(Effects::Deferred(why)) => Some(self.defer(why)),
                    FunctionBuild::Force => Some(self.defer(Deferral::FunctionEntries)),
                };
                self.bound_entry(body, env, &k, sets)
                    .and_then(|(entry, inner)| self.eval(entry, &inner, cx))
            };
            // Tool.eval leaves recursive functions lazy. A failed speculative entry
            // becomes observable only when the caller actually forces the function
            let v = match v {
                Err(f) if speculative && (f.is_tlc_error() || matches!(f, Fault::MaybeEval(_))) => {
                    self.caught_failure();
                    return Ok(false);
                }
                Err(f)
                    if matches!(build, FunctionBuild::Construct(_))
                        && TlcError::of(&f).is_some() =>
                {
                    let recursive = self
                        .function_helper(body, env, 0)
                        .is_some_and(|helper| helper.recursive);
                    if recursive || self.lazy.keep.get() {
                        return Ok(false);
                    }
                    // the interpreter may have listed a domain TLC holds unlisted, on which it
                    // builds no entry yet
                    if !binds.iter().all(|b| self.lists_members(&b.set, env, cx)) {
                        return self.lazily(Err(f), "a function over an indirect domain");
                    }
                    // a function built outside the call-stack tool has no source to wrap with
                    return Err(match self.untraced() {
                        true => f,
                        false => f.wrapped().sourced(),
                    });
                }
                other => other?,
            };
            let entry = (k, v);
            self.budget().push(&mut kv, entry)?;
            Ok(true)
        });
        if !walked? {
            return self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
                binds,
                sets: sets.to_vec(),
                body,
                env: env.clone(),
                ctx: SnapCtx::from_ctx(cx),
                excepts: Vec::new(),
            }));
        }
        // a graph built before TLC needs it must still guard ambiguous misses
        // and action calls. Only a forced conversion establishes listed keys
        let dom = match sets {
            _ if speculative => Dom::Unbuilt,
            [set] => Dom::of(set),
            _ => Dom::Listed,
        };
        // TLC holds a recursive function unbuilt under every control
        if matches!(build, FunctionBuild::Construct(_))
            && self
                .function_helper(body, env, binds.len())
                .is_some_and(|helper| helper.recursive)
        {
            self.lazy.built_early.set(true);
        }
        if single && warpspec_tlc_value::set_enum_items(&sets[0]).is_some() {
            Value::on_normalized_domain(kv, dom, self.budget())
        } else {
            Value::fun(kv, dom, self.budget())
        }
    }

    pub(super) fn eval_except(
        &self,
        f: &'p Expr,
        ups: &'p [(Vec<PathEl>, Expr)],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let mut v = self.eval(f, env, cx)?;
        for (path, x) in ups {
            let keys = path
                .iter()
                .map(|el| match el {
                    PathEl::Field(a) => Ok(Value::Str(self.prog.atom(*a).clone())),
                    PathEl::Idx(ix) => {
                        let vs = ix
                            .iter()
                            .map(|i| self.eval(i, env, cx))
                            .collect::<R<Vec<_>>>()?;
                        if vs.len() == 1 {
                            Ok(vs.into_iter().next().expect("one index"))
                        } else {
                            Value::seq(vs, self.budget())
                        }
                    }
                })
                .collect::<R<Vec<_>>>()?;
            // TLC applies the update through the function it changes, `takeExcept`
            v = self.except(&v, &keys, x, env, cx).inspect_err(|fault| {
                let source = self.update_source((f, &v), &keys, env, cx);
                self.raised_on(source, &[], fault)
            })?;
        }
        Ok(v)
    }

    fn except(&self, v: &Value, keys: &[Value], x: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if keys.is_empty() {
            return Ok(v.clone());
        }
        if matches!(v, Value::LazyFun(_)) {
            let mut cur = v.clone();
            for k in keys {
                let Some(next) = self.select_for_except(&cur, k)? else {
                    return Ok(v.clone());
                };
                cur = next;
            }
            let env2 = push(env, vec![Binding::Val(cur)]);
            let new = self.eval(x, &env2, cx)?;
            return self.take_except_val(v, keys, new);
        }
        let Some((k, rest)) = keys.split_first() else {
            return Ok(v.clone());
        };
        self.tests_kind_first(v, k)?;
        let found = v.apply(k, self.budget()).map_err(|f| v.select_fault(k, f));
        let Some(old) = found? else {
            return match (v, k) {
                (v, k) if v.unbuilt() => Err(v.select_fault(k, Fault::eval(""))),
                (v, k) if v.is_fcn() => self.outside_domain(v, k).map(|()| v.clone()),
                _ => Err(Fault::eval(format!(
                    "Attempted to apply EXCEPT to {} {v}, which is not a function",
                    v.describe()
                ))),
            };
        };
        let new = if rest.is_empty() {
            let env2 = push(env, vec![Binding::Val(old)]);
            self.eval(x, &env2, cx)?.normalized(self.budget())?
        } else {
            self.except(&old, rest, x, env, cx)?
        };
        replace_at(v, k, new, self.budget())
    }

    /// Walks one step of an `EXCEPT` path on `v` (TLC's `Value.select`), returning `Ok(None)`
    /// when `k` is outside `v`'s domain and TLC leaves the function unchanged
    fn select_for_except(&self, v: &Value, k: &Value) -> R<Option<Value>> {
        if let Value::LazyFun(id) = v {
            return self.lazy_fun_select(*id, k);
        }
        self.tests_kind_first(v, k)?;
        let found = v
            .apply(k, self.budget())
            .map_err(|f| v.select_fault(k, f))?;
        if found.is_some() {
            return Ok(found);
        }
        match (v, k) {
            (v, k) if v.unbuilt() => Err(v.select_fault(k, Fault::eval(""))),
            (v, k) if v.is_fcn() => self.outside_domain(v, k).map(|()| None),
            _ => Err(Fault::eval(format!(
                "Attempted to apply EXCEPT to {} {v}, which is not a function",
                v.describe()
            ))),
        }
    }

    /// What TLC's `EXCEPT` makes of the key `k`, which `v`, a function the interpreter holds
    /// built, does not have: nothing for a key of the kind `v`'s domain compares, which leaves
    /// `v` unchanged, and an error for any other.
    ///
    /// TLC tests the kind only in a function it built (`FcnRcdValue.select`). One it still
    /// holds unbuilt (`FcnLambdaValue.select`) tests the key against its bounds, so where this
    /// machine built such a function early the answer is not known
    fn outside_domain(&self, v: &Value, k: &Value) -> R<()> {
        // the lookup compared every listed key and none matched, whatever the key's kind
        if keys_listed(v) || !self.lazy.built_early.get() {
            return Ok(());
        }
        if refused_kind(v, k).is_some() {
            return Err(Fault::unsupported(format!(
                "EXCEPT at the key {k}, of another kind than the keys of {v}, which TLC may hold \
                 unbuilt"
            )));
        }
        // an unbuilt function of several bounds fails a key that is no tuple of as many
        if let Value::Fun(kv, _) = v {
            let arity = |key: &Value| match key {
                Value::Seq(xs, _) => Some(xs.len()),
                _ => None,
            };
            let bounds = kv.first().and_then(|(first, _)| arity(first));
            if bounds.is_some()
                && kv.iter().all(|(key, _)| arity(key) == bounds)
                && arity(k) < bounds
            {
                return Err(Fault::unsupported(format!(
                    "EXCEPT at the key {k}, no tuple as long as its keys, of {v}, which TLC \
                     may hold unbuilt"
                )));
            }
        }
        Ok(())
    }

    /// The error TLC raises for a key `k` of another kind than the keys of `v`, which it tests
    /// before it looks any key up. Where this machine built a function early that is not known,
    /// and [`Self::outside_domain`] decides after the lookup
    fn tests_kind_first(&self, v: &Value, k: &Value) -> R<()> {
        if self.lazy.built_early.get() {
            return Ok(());
        }
        match refused_kind(v, k) {
            Some(what) => Err(Fault::eval(format!(
                "Attempted to {what} {}",
                crate::formats::ppr(&k.to_tla_string(self.budget())?)
            ))),
            None => Ok(()),
        }
    }

    /// Applies an already-evaluated `EXCEPT` update `(keys, new)` to `v` (TLC's `Value.takeExcept`)
    pub(super) fn take_except_val(&self, v: &Value, keys: &[Value], new: Value) -> R<Value> {
        let Some((k, rest)) = keys.split_first() else {
            return Ok(new);
        };
        if let Value::LazyFun(id) = v {
            let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
            if let FunctionView::Graph(graph) = pending.view()? {
                return self.take_except_val(graph, keys, new);
            }
            return self.alloc_lazy_fun(pending.update(|entry| {
                entry.excepts.push(LazyExcept {
                    path: keys.to_vec(),
                    value: new,
                })
            })?);
        }
        let Some(old) = self.select_for_except(v, k)? else {
            return Ok(v.clone());
        };
        let budget = self.budget();
        let updated = if rest.is_empty() {
            new.normalized(budget)?
        } else {
            self.take_except_val(&old, rest, new)?
        };
        replace_at(v, k, updated, budget)
    }

    /// Matches deferred `EXCEPT` entries on a lazy function at key `k`, returning the latest
    /// full replacement (if any) and all deeper suffix updates in forward order
    fn match_excepts(&self, excepts: &[LazyExcept], k: &Value) -> R<ExceptMatch> {
        if excepts.is_empty() {
            return Ok(ExceptMatch {
                replacement: None,
                suffixes: Vec::new(),
            });
        }
        let budget = self.budget();
        let mut replacement = None;
        let mut suffixes_rev = Vec::new();
        for ex in excepts.iter().rev() {
            budget.tick()?;
            if value::eq(&ex.path[0], k, budget)? {
                if ex.path.len() == 1 {
                    replacement = Some(ex.value.clone());
                    break;
                }
                suffixes_rev.push(LazyExcept {
                    path: ex.path[1..].to_vec(),
                    value: ex.value.clone(),
                });
            }
        }
        suffixes_rev.reverse();
        Ok(ExceptMatch {
            replacement,
            suffixes: suffixes_rev,
        })
    }

    /// Only tuple patterns and multiple parameters destructure an argument
    fn argument_tuple<'a>(&self, arg: &'a Value, destructure: bool) -> R<Cow<'a, Value>> {
        if destructure
            && matches!(arg, Value::LazyFun(_))
            && let Some(xs) = self.to_tuple(arg)?
        {
            return Ok(Cow::Owned(Value::tuple(xs)));
        }
        Ok(Cow::Borrowed(arg))
    }

    pub(super) fn converted_slots(&self, bind: &Bind, x: &Value) -> R<Vec<Binding<'p>>> {
        destructure_slots(bind, self.argument_tuple(x, bind.tuple)?.as_ref())
    }

    /// TLC's FcnLambdaValue.toTuple checks each key before selecting its value.
    /// Materializing the graph first would run bodies past a bad key and before EXCEPT
    pub(crate) fn to_tuple(&self, v: &Value) -> R<Option<Items<Value>>> {
        let id = match v {
            Value::Seq(xs, _) => return Ok(Some(xs.clone())),
            Value::LazyFun(id) => *id,
            _ => return Ok(None),
        };
        let arena = self.lazy.funs.borrow();
        // Even after conversion, toTuple inspects the original parameters.
        // Only select below consults the graph. An empty graph has lost the arity.
        let pending = &arena[id.0 as usize];
        let entry = pending.entry();
        let body = entry.body;
        // TLC can evaluate the whole body again while printing the rejected argument
        let rejected = || {
            if crate::load::diagnostic_has_effects(body, self.prog.hir.ops.defs()) {
                Err(Fault::unsupported(
                    "effects in a function TLC prints in a sequence error",
                ))
            } else {
                Ok(None)
            }
        };
        let [set] = entry.sets.as_slice() else {
            return rejected();
        };
        pending.view()?;
        let domain = set.clone();
        drop(arena);
        let budget = self.budget();
        if matches!(&domain, Value::Lazy(l) if matches!(&**l, Lazy::Interval(..))) {
            value::tlc_size(&domain, budget)?;
        } else if value::definitely_non_enumerable(&domain, budget)? {
            return Err(Fault::eval(
                r"To convert a function of form [x \in S |-> f(x)] to a tuple, the set S must be enumerable.",
            ));
        }
        let keys = Members::normalized(&domain, budget)?;
        let mut xs = Vec::new();
        for i in 0..keys.len() {
            budget.tick()?;
            let k = keys.get(i, budget)?;
            if !matches!(k, Value::Int(n) if n > 0 && n as u128 == i + 1) {
                return rejected();
            }
            let x = self.lazy_fun_select(id, &k)?.ok_or_else(|| {
                Fault::unsupported("a sequence key outside the function's own domain")
            })?;
            budget.push(&mut xs, x)?;
        }
        budget.items(xs).map(Some)
    }

    /// Evaluates a lazy function's base body at `k` (`Ok(None)` when outside the domain),
    /// matching TLC's `FcnLambdaValue.select` / `apply`
    fn eval_lazy_fun_base(
        &self,
        id: value::LazyFunId,
        entry: &LazyFunEntry<'p>,
        k: &Value,
        access: LazyAccess,
    ) -> R<Option<Value>> {
        let _g = self.enter()?;
        let budget = self.budget();
        // selection reaches the bound only for an unconverted lambda. Unlike a speculative
        // listing this is the actual membership test, including its error on a model value
        let member = |part: &Value, set: &Value| value::member(part, set, budget);
        let mut inner = entry.env.clone();
        let materialized;
        let mismatch = || {
            self.lambda_fault(
                Ok(Value::LazyFun(id)),
                entry.body,
                k,
                LambdaFailure::Pattern(access),
            )
        };
        let mut k = k;
        if entry.binds.len() == 1 {
            if !member(k, &entry.sets[0])? {
                return Ok(None);
            }
            let b = &entry.binds[0];
            materialized = self.argument_tuple(k, b.tuple)?;
            k = materialized.as_ref();
            if b.tuple {
                let Value::Seq(xs, _) = k else {
                    return Err(mismatch());
                };
                if xs.len() != b.n as usize {
                    if matches!(access, LazyAccess::Apply(_)) {
                        return Err(null_tuple_result());
                    }
                    return Ok(None);
                }
            }
            inner = push(&inner, destructure_slots(b, k)?);
        } else {
            let Some(xs) = self.to_tuple(k)? else {
                return Err(mismatch());
            };
            check_key_width(entry.binds, xs.len())?;
            if xs.len() < entry.binds.len() {
                return Err(Fault::eval(format!(
                    "Index {} out of bounds for length {}",
                    xs.len(),
                    xs.len()
                )));
            }
            for ((b, part), set) in entry.binds.iter().zip(xs.iter()).zip(&entry.sets) {
                if !member(part, set)? {
                    return Ok(None);
                }
                let arg = self.argument_tuple(part, b.tuple)?;
                let part = arg.as_ref();
                if b.tuple {
                    let Value::Seq(parts, _) = part else {
                        return Err(mismatch());
                    };
                    if parts.len() != b.n as usize {
                        if matches!(access, LazyAccess::Apply(_)) {
                            return Err(mismatch());
                        }
                        return Ok(None);
                    }
                }
                inner = push(&inner, destructure_slots(b, part)?);
            }
        }
        // FcnLambdaValue.apply replaces only the control, never the captured states
        let mut cx = entry.ctx.as_ctx();
        if let LazyAccess::Apply(control) = access {
            cx.control = control;
        }
        let (body, inner) = self.bound_entry(entry.body, &inner, k, &entry.sets)?;
        self.eval(body, &inner, &cx).map(Some)
    }

    fn lazy_fun_lookup(
        &self,
        id: value::LazyFunId,
        k: &Value,
        access: LazyAccess,
    ) -> R<Option<Value>> {
        let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
        let entry = match pending.view()? {
            FunctionView::Graph(graph) => {
                let binds = pending.entry().binds;
                if binds.len() > 1
                    && let Value::Seq(parts, _) = k
                {
                    check_key_width(binds, parts.len())?;
                }
                return match access {
                    LazyAccess::Select => self.select_for_except(graph, k),
                    LazyAccess::Apply(_) => apply(graph, k, self.budget()).map(Some),
                };
            }
            FunctionView::Lambda(entry) => entry,
        };
        let matched = self.match_excepts(&entry.excepts, k)?;
        let mut res = match matched.replacement {
            Some(v) => v,
            None => match self.eval_lazy_fun_base(id, entry, k, access)? {
                Some(v) => v,
                None => return Ok(None),
            },
        };
        for ex in matched.suffixes {
            res = self.take_except_val(&res, &ex.path, ex.value)?;
        }
        Ok(Some(res))
    }

    /// Selection for EXCEPT keeps the captured control and tolerates a missing key
    pub(super) fn lazy_fun_select(&self, id: value::LazyFunId, k: &Value) -> R<Option<Value>> {
        self.lazy_fun_lookup(id, k, LazyAccess::Select)
    }

    /// Application uses the caller's control and requires a key in the domain
    pub(super) fn lazy_fun_apply(
        &self,
        id: value::LazyFunId,
        k: &Value,
        control: Control,
    ) -> R<Value> {
        if let Some(value) = self.lazy_fun_lookup(id, k, LazyAccess::Apply(control))? {
            return Ok(value);
        }
        let body = self.lazy.funs.borrow()[id.0 as usize].entry().body;
        Err(self.lambda_miss(Ok(Value::LazyFun(id)), body, k))
    }

    pub(super) fn lambda_miss(&self, function: R<Value>, body: &Expr, key: &Value) -> Fault {
        self.lambda_fault(function, body, key, LambdaFailure::Outside)
    }

    fn lambda_fault(
        &self,
        function: R<Value>,
        body: &Expr,
        key: &Value,
        why: LambdaFailure,
    ) -> Fault {
        let budget = self.budget();
        let function = match function {
            Ok(f) => Some(f),
            Err(f) if f.is_refusal() => return f,
            Err(_) => {
                if crate::load::diagnostic_has_effects(body, self.prog.hir.ops.defs()) {
                    return Fault::unsupported(
                        "effects while printing a function outside its domain",
                    );
                }
                self.caught_failure();
                None
            }
        };
        let render = |v: &Value| {
            v.argument_text(budget)
                .map(|text| crate::formats::ppr(&text))
        };
        let text = match function.as_ref().map(render).transpose() {
            Ok(Some(s)) => format!("\n{s}"),
            Ok(None) => String::new(),
            Err(f) => return f,
        };
        let arg = match render(key) {
            Ok(s) => s,
            Err(f) => return f,
        };
        // A startup graph survives diagnostic replay. Application must still
        // fail on that graph, but selection can now skip the update entirely.
        if let Some(Value::LazyFun(id)) = &function {
            let graph = self.lazy.funs.borrow()[id.0 as usize].graph().cloned();
            if let Some(graph) = graph {
                match self.startup_holds_function(*id) {
                    Err(f) => return f,
                    Ok(true) => {
                        if matches!(why, LambdaFailure::Pattern(LazyAccess::Select)) {
                            return Fault::unsupported(
                                "formatting a shared function changes its EXCEPT selection during replay",
                            );
                        }
                        return match graph.select(key, budget) {
                            Err(f) => f,
                            Ok(_) => Fault::unsupported(
                                "formatting a shared function changes its application during replay",
                            ),
                        };
                    }
                    Ok(false) => {}
                }
            }
        }
        let reason = match why {
            LambdaFailure::Outside => {
                format!("the first argument is:\n{arg}\nwhich is not in its domain.")
            }
            LambdaFailure::Pattern(_) => {
                format!("the argument list is:\n{arg}\nwhich does not match its formal parameter.")
            }
        };
        let message = format!("In applying the function{text},\n{reason}\n");
        match &function {
            Some(f) => self.evaluator_fault_formatting(&[f, key], message),
            None => self.evaluator_fault_formatting(&[key], message),
        }
    }

    /// Function keys are eager, in order, unlike operator arguments
    pub(super) fn function_key(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        match args {
            [a] => self.eval(a, env, cx),
            _ => Value::seq(
                args.iter()
                    .map(|a| self.eval(a, env, cx))
                    .collect::<R<_>>()?,
                self.budget(),
            ),
        }
    }

    /// Bind one key component per bound, or the whole key for a single bound
    pub(super) fn bind_lambda_key(
        &self,
        binds: &'p [Bind],
        sets: &[Value],
        fenv: &Env<'p>,
        key: &Value,
        domain_miss: impl FnOnce(&Value) -> Fault,
    ) -> R<(Value, Env<'p>)> {
        let key = self.argument_tuple(key, binds.len() > 1)?;
        let parts = match (binds.len(), key.as_ref()) {
            (1, k) => std::slice::from_ref(k),
            (n, Value::Seq(xs, _)) if xs.len() >= n => {
                check_key_width(binds, xs.len())?;
                xs.as_ref()
            }
            _ => return Err(domain_miss(&key)),
        };
        let mut inner = fenv.clone();
        for ((b, part), set) in binds.iter().zip(parts).zip(sets) {
            if !value::member(part, set, self.budget())? {
                return Err(domain_miss(&key));
            }
            let arg = self.argument_tuple(part, b.tuple)?;
            if binds.len() == 1
                && b.tuple
                && matches!(arg.as_ref(), Value::Seq(xs, _) if xs.len() != b.n as usize)
            {
                return Err(null_tuple_result());
            }
            if b.tuple && !matches!(arg.as_ref(), Value::Seq(xs, _) if xs.len() == b.n as usize) {
                return Err(domain_miss(&key));
            }
            inner = push(&inner, destructure_slots(b, arg.as_ref())?);
        }
        Ok((key.into_owned(), inner))
    }
}

fn null_tuple_result() -> Fault {
    Fault::unsupported("a tuple member of the wrong width makes a lazy function return Java null")
}

/// A lambda binds a prefix, but its converted graph compares the whole key.
/// The result must not depend on whether another use converted the function
fn check_key_width(binds: &[Bind], width: usize) -> R<()> {
    if width > binds.len() {
        return Err(Fault::unsupported(format!(
            "applying a function of {} bounds at a tuple of length {width}",
            binds.len()
        )));
    }
    Ok(())
}

/// Whether `v`, stored as a tuple or a record, is a function TLC built on listed keys: its lookup
/// compares a key with each of them, where a tuple, a record or a function on an interval first
/// tests the key's kind
fn keys_listed(v: &Value) -> bool {
    matches!(v, Value::Seq(..) | Value::Rec(..))
        && v.fcn_spec()
            .is_some_and(|spec| spec.kind == FcnKind::DomainFcn)
}

/// What TLC says it attempted where `v` refuses the key `k` by its kind alone, as a tuple and a
/// function on an interval refuse any key but an integer, and a record any but a string
fn refused_kind(v: &Value, k: &Value) -> Option<&'static str> {
    if keys_listed(v) {
        return None;
    }
    match (v, k) {
        (Value::Fun(_, Dom::Interval) | Value::Seq(..), Value::Int(_))
        | (Value::Rec(..), Value::Str(_)) => None,
        (Value::Seq(_, Dom::Tuple), _) => Some("access tuple at a non integral index:"),
        (Value::Fun(_, Dom::Interval) | Value::Seq(..), _) => {
            Some("apply function with integer domain to the non-integer argument")
        }
        (Value::Rec(..), _) => Some("access record by a non-string argument:"),
        _ => None,
    }
}

/// `f[k]`, an error outside the domain
pub(crate) fn apply(f: &Value, k: &Value, budget: value::Budget<'_>) -> R<Value> {
    f.select(k, budget)
}

/// Function `f` with the value at key `k`, which is in its domain, replaced by `new`, its
/// domain kept in the form it was built in, as TLC's `EXCEPT` keeps it
pub(crate) fn replace_at(f: &Value, k: &Value, new: Value, budget: value::Budget<'_>) -> R<Value> {
    Ok(match f {
        Value::Seq(xs, dom) => {
            let i = k.as_int()? as usize - 1;
            let mut v = budget.vec_of(xs)?;
            v[i] = new;
            Value::Seq(xs.updated(v, budget)?, *dom)
        }
        Value::Rec(fs, form) => {
            let Value::Str(a) = k else {
                unreachable!("a record's key is a string")
            };
            let mut v = budget.vec_of(fs)?;
            if let Some(slot) = v.iter_mut().find(|(n, _)| n == a) {
                slot.1 = new;
            }
            Value::Rec(fs.updated(v, budget)?, *form)
        }
        Value::Fun(kv, dom) => {
            let mut v = budget.vec_of(kv)?;
            for slot in v.iter_mut() {
                if value::eq(&slot.0, k, budget)? {
                    slot.1 = new;
                    break;
                }
            }
            Value::Fun(kv.updated(v, budget)?, *dom)
        }
        _ => unreachable!("only a function has a key in its domain"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load::{LoadMode, Options, load};

    #[test]
    fn except_preserves_insertion_order_without_sharing_normalization() {
        let b = value::Budget::TLC32_TEST;
        let f = Value::insertion_function(
            vec![
                (Value::Int(4), Value::Int(1)),
                (Value::Int(2), Value::Int(3)),
            ],
            b,
        )
        .unwrap();
        let updated = replace_at(&f, &Value::Int(2), Value::Int(9), b).unwrap();
        assert_eq!(
            updated.snapshot(b).unwrap().unwrap(),
            vec![
                (Value::Int(4), Value::Int(1)),
                (Value::Int(2), Value::Int(9))
            ]
        );
        updated
            .normalize_order_in(value::Budget::TLC32_TEST)
            .unwrap();
        assert_eq!(updated.insertion_order(), None);
        assert_eq!(f.insertion_order(), Some([1, 0].as_slice()));
    }

    #[test]
    fn except_keeps_non_name_keys_quoted() {
        let names = value::Interner::default();
        let budget = value::Budget::TLC32_TEST;
        let key = Value::Str(names.atom(""));
        let f = Value::fun(
            vec![
                (key.clone(), Value::Int(0)),
                (Value::Str(names.atom("$x")), Value::Int(0)),
            ],
            Dom::Listed,
            budget,
        )
        .unwrap();
        let updated = replace_at(&f, &key, Value::Int(1), budget).unwrap();
        assert_eq!(updated.to_string(), r#"("" :> 1 @@ "$x" :> 0)"#);
    }

    /// A function the interpreter built early may still be unbuilt in TLC, which tests an
    /// `EXCEPT` key against its bounds rather than its kind, so only a key of the kind has a
    /// known answer
    #[test]
    fn a_function_built_early_refuses_an_except_key_of_another_kind() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/SimClosures");
        let prog = load(
            &path.with_extension("tla"),
            &path.with_extension("cfg"),
            &Options::default(),
            LoadMode::Bfs,
        )
        .unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            crate::eval::stack_for(None),
        );
        let on_interval = Value::fun(
            vec![
                (Value::Int(0), Value::Int(5)),
                (Value::Int(1), Value::Int(6)),
            ],
            Dom::Interval,
            m.budget(),
        )
        .unwrap();
        let name = Value::Str(m.prog.interner.atom("a"));
        let refused = |f: &R<()>| matches!(f, Err(Fault::Unsupported(_)));
        assert!(
            matches!(m.tests_kind_first(&on_interval, &name), Err(Fault::Eval(why)) if why
                == "Attempted to apply function with integer domain to the non-integer argument \"a\"")
        );

        m.lazy.built_early.set(true);
        assert!(m.tests_kind_first(&on_interval, &name).is_ok());
        assert!(refused(&m.outside_domain(&on_interval, &name)));
        assert!(m.outside_domain(&on_interval, &Value::Int(7)).is_ok());
    }
}
