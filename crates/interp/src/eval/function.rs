//! Building, applying and updating functions, built or lazy

use std::borrow::Cow;

use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, PathEl};
use warpspec_tlc_value::FcnKind;

use crate::error::{Fault, R, TlcError};
use crate::eval::Machine;
use crate::eval::context::{Ctx, SnapCtx};
use crate::eval::effects::{Deferral, Effects};
use crate::eval::env::{Binding, Env, destructure_slots, push};
use crate::eval::members::Members;
use crate::value::{self, Dom, Items, Lazy, Value};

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

/// Slot for a lazy function in the closure arena, mirroring TLC's `FcnLambdaValue.fcnRcd`,
/// which mutates from unbuilt (`Pending`) to built (`Built`) in place on materialization
#[derive(Clone)]
pub(crate) enum LazyFunSlot<'p> {
    Pending(value::PendingFunction<LazyFunEntry<'p>>),
    Built(Value),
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
    /// `sets` in `env`, or holds it as a lazy `FcnLambdaValue` when a bound cannot be listed
    pub(super) fn build_func_cons(
        &self,
        binds: &'p [Bind],
        sets: &[Value],
        body: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let reducible = sets.iter().all(value::is_reducible);
        if self.lazy.unbuilt.get() && (self.lazy.keep.get() || !reducible) {
            return self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
                binds,
                sets: sets.to_vec(),
                body,
                env: env.clone(),
                ctx: SnapCtx::from_ctx(cx),
                excepts: Vec::new(),
            }));
        }
        if !reducible {
            let budget = self.budget();
            let mut keep_lazy = false;
            for s in sets {
                if !s.is_set() {
                    continue;
                }
                if matches!(s, Value::Lazy(l) if value::is_unlisted(l)) {
                    keep_lazy = true;
                    break;
                }
                if let Err(e) = Members::normalized(s, budget) {
                    if self.expired() || self.limits.memory.stopped().is_some() {
                        return Err(e);
                    }
                    keep_lazy = true;
                    break;
                }
            }
            if keep_lazy {
                return self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
                    binds,
                    sets: sets.to_vec(),
                    body,
                    env: env.clone(),
                    ctx: SnapCtx::from_ctx(cx),
                    excepts: Vec::new(),
                }));
            }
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
        let mut keys: Vec<Value> = Vec::new();
        let eager = sets.iter().all(value::is_reducible);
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
                Err(f)
                    if eager
                        && matches!(build, FunctionBuild::Construct(_))
                        && TlcError::of(&f).is_some() =>
                {
                    let recursive = self
                        .function_helper(body, env, 0)
                        .is_some_and(|helper| helper.recursive);
                    if recursive || self.lazy.keep.get() {
                        return Ok(false);
                    }
                    // an indirect domain can have lost its lazy form during materialization
                    if !binds.iter().all(|b| {
                        matches!(
                            b.set.kind,
                            ExprKind::SetEnum(_)
                                | ExprKind::Builtin(BuiltinId::Boolean | BuiltinId::Range, _)
                        )
                    }) {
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
        let unbuilt = || {
            self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
                binds,
                sets: sets.to_vec(),
                body,
                env: env.clone(),
                ctx: SnapCtx::from_ctx(cx),
                excepts: Vec::new(),
            }))
        };
        match walked {
            Ok(false) => return unbuilt(),
            Ok(true) => {}
            // TLC builds no entry of a function on a set it holds lazily until it must. In a
            // fold the error is dropped unless TLC meets it there, so the function has to
            // stay unbuilt to tell whether the definition keeps a value
            Err(f)
                if !eager
                    && self.in_fold()
                    && (f.is_tlc_error() || matches!(f, Fault::MaybeEval(_))) =>
            {
                return match build {
                    FunctionBuild::Construct(_) => unbuilt(),
                    FunctionBuild::Force => Err(f),
                };
            }
            Err(
                Fault::Eval(why)
                | Fault::Method(why)
                | Fault::Sourced(why)
                | Fault::Undefined(why)
                | Fault::Module(why)
                | Fault::Arithmetic(_, why)
                | Fault::EmptySequence(why)
                | Fault::Overflow(why)
                | Fault::Assert(why)
                | Fault::MaybeEval(why),
            ) if !eager => {
                return Err(Fault::unsupported(format!(
                    "a function TLC keeps lazy over a domain it lists only where it must: {why}"
                )));
            }
            Err(f) => return Err(f),
        }
        // TLC keeps the domain it built the function on: one interval as written, and
        // the keys listed for any other set or for several bounds, and holds it unbuilt
        // where a bound is neither a set enumeration nor an interval
        let dom = match sets {
            _ if !eager => Dom::Unbuilt,
            [set] => Dom::of(set),
            _ => Dom::Listed,
        };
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
            v = self
                .except(&v, &keys, x, env, cx)
                .inspect_err(|f| self.raised_on(&v, f))?;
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
        let found = v.apply(k, self.budget()).map_err(|f| v.select_fault(k, f));
        let Some(old) = found? else {
            return match (v, k) {
                (v, k) if v.unbuilt() => Err(v.select_fault(k, Fault::eval(""))),
                // the lookup compared every listed key and none matched, whatever the key's
                // kind; only a tuple, a record or an interval tests the kind itself
                (v, _) if keys_listed(v) => Ok(v.clone()),
                (Value::Seq(..), k) if !matches!(k, Value::Int(_)) => Err(Fault::unsupported(
                    format!("EXCEPT at the key {k}, which is not an integer, of {v}"),
                )),
                (Value::Rec(..), k) if !matches!(k, Value::Str(_)) => Err(Fault::unsupported(
                    format!("EXCEPT at the key {k}, which is not a string, of {v}"),
                )),
                // TLC fails a function it holds on an interval at a key that is no integer,
                // but keeps one it applies lazily, which only tests the key against the
                // interval; the interpreter does not tell the two apart
                (Value::Fun(_, Dom::Interval), k) if !matches!(k, Value::Int(_)) => {
                    Err(Fault::unsupported(format!(
                        "EXCEPT at the key {k}, which is not an integer, of the function on an interval {v}"
                    )))
                }
                _ if !v.is_fcn() => Err(Fault::eval(format!(
                    "Attempted to apply EXCEPT to {} {v}, which is not a function",
                    v.describe()
                ))),
                // TLC holds a function of several bounds unbuilt where it applies it
                // (`[F EXCEPT ![k] = e][a]`), and its select fails a key that is no tuple
                // as long as the bounds where the built one compares it as any other key; the
                // interpreter does not tell the two apart
                (Value::Fun(kv, _), k)
                    if kv.first().is_some_and(|(first, _)| {
                        let Value::Seq(names, _) = first else {
                            return false;
                        };
                        kv.iter().all(
                            |(key, _)| matches!(key, Value::Seq(xs, _) if xs.len() == names.len()),
                        ) && !matches!(k, Value::Seq(xs, _) if xs.len() >= names.len())
                    }) =>
                {
                    Err(Fault::unsupported(format!(
                        "EXCEPT at the key {k}, no tuple as long as its keys, of the function on tuples {v}"
                    )))
                }
                // TLC leaves a function unchanged at a key outside its domain
                _ => Ok(v.clone()),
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
        let found = v
            .apply(k, self.budget())
            .map_err(|f| v.select_fault(k, f))?;
        if found.is_some() {
            return Ok(found);
        }
        match (v, k) {
            (v, k) if v.unbuilt() => Err(v.select_fault(k, Fault::eval(""))),
            (v, _) if keys_listed(v) => Ok(None),
            (Value::Seq(..), k) if !matches!(k, Value::Int(_)) => Err(Fault::unsupported(format!(
                "EXCEPT at the key {k}, which is not an integer, of {v}"
            ))),
            (Value::Rec(..), k) if !matches!(k, Value::Str(_)) => Err(Fault::unsupported(format!(
                "EXCEPT at the key {k}, which is not a string, of {v}"
            ))),
            (Value::Fun(_, Dom::Interval), k) if !matches!(k, Value::Int(_)) => {
                Err(Fault::unsupported(format!(
                    "EXCEPT at the key {k}, which is not an integer, of the function on an interval {v}"
                )))
            }
            _ if !v.is_fcn() => Err(Fault::eval(format!(
                "Attempted to apply EXCEPT to {} {v}, which is not a function",
                v.describe()
            ))),
            _ => Ok(None),
        }
    }

    /// Applies an already-evaluated `EXCEPT` update `(keys, new)` to `v` (TLC's `Value.takeExcept`)
    pub(super) fn take_except_val(&self, v: &Value, keys: &[Value], new: Value) -> R<Value> {
        let Some((k, rest)) = keys.split_first() else {
            return Ok(new);
        };
        if let Value::LazyFun(id) = v {
            return match self.lazy_fun_slot(*id) {
                LazyFunSlot::Built(built) => self.take_except_val(&built, keys, new),
                LazyFunSlot::Pending(pending) => self.alloc_lazy_fun(pending.update(|entry| {
                    entry.excepts.push(LazyExcept {
                        path: keys.to_vec(),
                        value: new,
                    })
                })),
            };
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

    /// TLC's FcnLambdaValue.toTuple checks each key before selecting its value.
    /// Materializing the graph first would run bodies past a bad key and before EXCEPT
    pub(crate) fn to_tuple(&self, v: &Value) -> R<Option<Items<Value>>> {
        let id = match v {
            Value::Seq(xs, _) => return Ok(Some(xs.clone())),
            Value::LazyFun(id) => *id,
            _ => return Ok(None),
        };
        let pending =
            match self.lazy_fun_slot(id) {
                LazyFunSlot::Built(Value::Seq(xs, _)) => return Ok(Some(xs)),
                LazyFunSlot::Built(Value::Fun(kv, _)) => {
                    if kv.iter().enumerate().all(
                        |(i, (k, _))| matches!(k, Value::Int(n) if *n > 0 && *n as usize == i + 1),
                    ) {
                        let xs = kv.iter().map(|(_, v)| v.clone()).collect();
                        return self.budget().items(xs).map(Some);
                    }
                    return Ok(None);
                }
                LazyFunSlot::Built(_) => return Ok(None),
                LazyFunSlot::Pending(pending) => pending,
            };
        // TLC can evaluate the whole body again while printing the rejected argument
        let rejected = || {
            let body = pending.entry().body;
            if crate::load::diagnostic_has_effects(body, self.prog.hir.ops.defs()) {
                Err(Fault::unsupported(
                    "effects in a function TLC prints in a sequence error",
                ))
            } else {
                Ok(None)
            }
        };
        let domain = {
            let [set] = pending.entry().sets.as_slice() else {
                return rejected();
            };
            set.clone()
        };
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
        entry: &LazyFunEntry<'p>,
        k: &Value,
        strict_tuple_len: bool,
    ) -> R<Option<Value>> {
        let _g = self.enter()?;
        let budget = self.budget();
        let names: usize = entry
            .binds
            .iter()
            .map(|b| if b.tuple { 1 } else { b.n as usize })
            .sum();
        let mut inner = entry.env.clone();
        let materialized;
        let mut k = k;
        if entry.binds.len() == 1 {
            if !value::member(k, &entry.sets[0], budget).map_err(Fault::demote_module)? {
                return Ok(None);
            }
            let b = &entry.binds[0];
            materialized = self.argument_tuple(k, b.tuple)?;
            k = materialized.as_ref();
            if b.tuple {
                let Value::Seq(xs, _) = k else {
                    return Err(Fault::eval(format!(
                        "In applying a function, the first argument {k} does not match its formal parameter."
                    )));
                };
                if xs.len() != b.n as usize {
                    return Ok(None);
                }
            }
            inner = push(&inner, destructure_slots(b, k)?);
        } else {
            let Some(xs) = self.to_tuple(k)? else {
                return Err(Fault::eval(format!(
                    "In applying a function, the argument list {k} does not match its formal parameter."
                )));
            };
            if xs.len() > names {
                return Err(Fault::unsupported(format!(
                    "applying a function constructor of {names} bounds at the longer tuple \
                     {k}, whose first components TLC binds"
                )));
            }
            if xs.len() < entry.binds.len() {
                return Err(Fault::eval(format!(
                    "Index {} out of bounds for length {}",
                    xs.len(),
                    xs.len()
                )));
            }
            for ((b, part), set) in entry.binds.iter().zip(xs.iter()).zip(&entry.sets) {
                if !value::member(part, set, budget).map_err(Fault::demote_module)? {
                    return Ok(None);
                }
                let arg = self.argument_tuple(part, b.tuple)?;
                let part = arg.as_ref();
                if b.tuple {
                    let Value::Seq(parts, _) = part else {
                        return Err(Fault::eval(format!(
                            "In applying a function, the argument {part} does not match its formal parameter."
                        )));
                    };
                    if parts.len() != b.n as usize {
                        if strict_tuple_len {
                            return Err(Fault::eval(format!(
                                "In applying a function, the argument {part} does not match its formal parameter."
                            )));
                        }
                        return Ok(None);
                    }
                }
                inner = push(&inner, destructure_slots(b, part)?);
            }
        }
        let cx = entry.ctx.as_ctx();
        let (body, inner) = self.bound_entry(entry.body, &inner, k, &entry.sets)?;
        let res = self.eval(body, &inner, &cx).map_err(Fault::demote_module)?;
        Ok(Some(res))
    }

    /// `f[k]` for a lazy function (TLC's `FcnLambdaValue.select`): `Ok(None)` outside domain
    pub(super) fn lazy_fun_select(&self, id: value::LazyFunId, k: &Value) -> R<Option<Value>> {
        let pending = match self.lazy_fun_slot(id) {
            LazyFunSlot::Built(built) => {
                return built
                    .apply(k, self.budget())
                    .map_err(|f| built.select_fault(k, f));
            }
            LazyFunSlot::Pending(pending) => pending,
        };
        let entry = pending.entry();
        let matched = self.match_excepts(&entry.excepts, k)?;
        let mut res = match matched.replacement {
            Some(v) => v,
            None => match self.eval_lazy_fun_base(entry, k, false)? {
                Some(v) => v,
                None => return Ok(None),
            },
        };
        for ex in matched.suffixes {
            res = self.take_except_val(&res, &ex.path, ex.value)?;
        }
        Ok(Some(res))
    }

    /// `f[k]` for a lazy function (TLC's `FcnLambdaValue.apply`): errors outside domain
    pub(super) fn lazy_fun_apply(&self, id: value::LazyFunId, k: &Value) -> R<Value> {
        let pending = match self.lazy_fun_slot(id) {
            LazyFunSlot::Built(built) => {
                return built
                    .select_placing_miss(k, self.budget(), |_, reason| Fault::eval(reason));
            }
            LazyFunSlot::Pending(pending) => pending,
        };
        let entry = pending.entry();
        let matched = self.match_excepts(&entry.excepts, k)?;
        let mut res = match matched.replacement {
            Some(v) => v,
            None => match self.eval_lazy_fun_base(entry, k, true)? {
                Some(v) => v,
                None => {
                    let mut ks = String::new();
                    k.write_tla(&mut ks);
                    let ppr_k = crate::formats::ppr(&ks);
                    // TLC raises a function's miss where it is, even for one its replay built
                    return Err(self.evaluator_fault_formatting(&[k], format!(
                        "In applying the function,\nthe first argument is:\n{ppr_k}\nwhich is not in its domain.\n"
                    )));
                }
            },
        };
        for ex in matched.suffixes {
            res = self.take_except_val(&res, &ex.path, ex.value)?;
        }
        Ok(res)
    }

    /// Function keys are eager, in order, unlike operator arguments
    pub(super) fn function_key(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        self.beside_target(|| match args {
            [a] => self.eval(a, env, cx),
            _ => Value::seq(
                args.iter()
                    .map(|a| self.eval(a, env, cx))
                    .collect::<R<_>>()?,
                self.budget(),
            ),
        })
    }

    /// Match a function key against a lambda constructor's bounds, refusing over-long tuple keys
    /// whose prefix TLC binds silently
    pub(super) fn bind_lambda_key(
        &self,
        binds: &'p [Bind],
        sets: &[Value],
        fenv: &Env<'p>,
        key: &Value,
        domain_miss: impl FnOnce(&Value) -> Fault,
    ) -> R<(Value, Env<'p>)> {
        // the key's part for each bound: the key itself for one, else its components
        // TLC takes one component of the key for each name, or tuple, it binds
        let names: usize = binds
            .iter()
            .map(|b| if b.tuple { 1 } else { b.n as usize })
            .sum();
        let key = self.argument_tuple(key, names > 1)?;
        let parts: Vec<Value> = match (binds.len(), key.as_ref()) {
            (_, Value::Seq(xs, _)) if names > 1 && xs.len() > names => {
                return Err(Fault::unsupported(format!(
                    "applying a function constructor of {names} bounds at the longer tuple \
                     {key}, whose first components TLC binds"
                )));
            }
            (1, k) => vec![k.clone()],
            (n, Value::Seq(xs, _)) if xs.len() == n => xs.to_vec(),
            _ => return Err(domain_miss(&key)),
        };
        let mut inner = fenv.clone();
        for ((b, part), set) in binds.iter().zip(&parts).zip(sets) {
            if !value::member(part, set, self.budget())? {
                return Err(domain_miss(&key));
            }
            inner = push(
                &inner,
                destructure_slots(b, self.argument_tuple(part, b.tuple)?.as_ref())?,
            );
        }
        Ok((key.into_owned(), inner))
    }
}

/// Whether `v`, stored as a tuple or a record, is a function TLC built on listed keys: its lookup
/// compares a key with each of them, where a tuple, a record or a function on an interval first
/// tests the key's kind
fn keys_listed(v: &Value) -> bool {
    matches!(v, Value::Seq(..) | Value::Rec(..))
        && v.fcn_spec()
            .is_some_and(|spec| spec.kind == FcnKind::DomainFcn)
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
}
