//! Building, applying and updating functions, built or lazy

use std::borrow::Cow;
use std::rc::Rc;

use warpspec_sema::evaluation::{self, FunctionTarget};
use warpspec_sema::hir::{Bind, Expr, PathEl};
use warpspec_sema::resolve::names_old_value;
use warpspec_tlc_value::order::Order;

use crate::diagnostic::Maker;
use crate::error::{Fault, R, TlcError};
use crate::eval::Machine;
use crate::eval::context::{Control, Ctx, SnapCtx};
use crate::eval::effects::{Deferral, Effects};
use crate::eval::env::{Binding, Env, destructure_slots, push};
use crate::eval::members::Members;
use crate::eval::provenance::{Key, Provenance, Refusal, Shown};
use crate::eval::recursion::EntryHelper;
use crate::value::{self, Dom, FunctionView, Items, KeyWalk, Lazy, LazySet, Value};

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

/// Whether TLC lists the bounds `sets` in one order however it built them, so effects of the
/// entries run in that order where it builds the function
pub(super) fn lists_in_order(sets: &[Value]) -> bool {
    matches!(sets, [Value::Lazy(l)] if matches!(**l, Lazy::Interval(..)))
}

/// Only application supplies a new control and requires an exact tuple argument
#[derive(Clone, Copy)]
enum LazyAccess<'a> {
    Apply {
        control: Control,
        /// Where the argument was built, in a diagnostic pass
        built: Option<&'a Rc<Provenance>>,
    },
    Select,
}

/// Which argument of an unbuilt function its bounds reject. The bound's position numbers it
enum LambdaFailure {
    /// The argument is outside the bound's set
    Outside(usize),
    /// The argument is no tuple of the bound's width
    Pattern(usize),
    /// The arguments of several bounds are no tuple
    ArgumentList,
}

/// A function constructor with its evaluated bounds
#[derive(Clone, Copy)]
pub(super) struct Constructor<'a, 'p> {
    pub binds: &'a [Bind],
    pub sets: &'a [Value],
    pub body: &'p Expr,
    /// The scope its parameters are bound in
    pub env: &'a Env<'p>,
}

/// The right side of an update `EXCEPT !path = x`, and where it is evaluated
#[derive(Clone, Copy)]
pub(super) struct Update<'a, 'p> {
    pub x: &'p Expr,
    pub env: &'a Env<'p>,
    pub cx: &'a Ctx<'a>,
    /// Where the value `@` names was built, in a diagnostic pass
    pub built: Option<&'a Rc<Provenance>>,
}

impl<'p> Update<'_, 'p> {
    /// The scope of `x` where `@` names `old`
    fn scope(&self, old: Value) -> Env<'p> {
        push(self.env, vec![Binding::Val(old, self.built.cloned())])
    }
}

/// Who applies an unbuilt function, which decides how TLC words a failure
#[derive(Clone, Copy)]
pub(super) enum Applying<'p> {
    /// `FcnLambdaValue.apply`
    Value,
    /// `FcnLambdaValue.select`, which an `EXCEPT` update reads through
    Select,
    /// `Tool.getFcnContext`, which walks the body as an action, naming the function's place
    Action(&'p Expr),
}

/// What an unbuilt function gives at a key
enum Selected {
    Value(Value),
    /// The bound at this position rejects its argument
    Outside(usize),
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
    /// The tool that made the function, and with it the sets of its bounds
    pub maker: Maker,
    /// The control its entries are evaluated under (`FcnLambdaValue.control`), but where an
    /// application brings its own
    pub entries: FunctionTarget,
}

impl<'p> LazyFunEntry<'p> {
    pub(super) fn constructor(&self) -> Constructor<'_, 'p> {
        Constructor {
            binds: self.binds,
            sets: &self.sets,
            body: self.body,
            env: &self.env,
        }
    }
}

impl<'p> Machine<'p> {
    /// What the function constructor `[binds |-> body]` is to TLC, its bounds evaluated to
    /// `sets`, which decides whether it builds the function as it evaluates it
    pub(super) fn constructor(
        &self,
        binds: &[Bind],
        sets: &[Value],
        body: &'p Expr,
        env: &Env<'p>,
    ) -> evaluation::Constructor {
        let recursive = self
            .function_helper(body, env, binds.len())
            .is_some_and(|helper| helper.recursive);
        evaluation::Constructor::of(recursive, sets.iter().map(value::is_reducible))
    }

    /// The value of a function constructor `[binds |-> body]` from already-evaluated bound sets
    /// `sets` in `env`: built where TLC builds it, and else held as its `FcnLambdaValue`
    pub(super) fn build_func_cons(
        &self,
        binds: &'p [Bind],
        sets: &[Value],
        body: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        let constructor = self.constructor(binds, sets, body, env);
        if !constructor.builds(FunctionTarget::Reduce) {
            let entries = constructor.entries(self.target());
            return self.hold_lambda(binds, sets.to_vec(), body, env.clone(), cx, entries);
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

    /// A function TLC keeps unbuilt as a value: one object every holder shares, which the first
    /// operation to convert it converts for all
    pub(super) fn hold_lambda(
        &self,
        binds: &'p [Bind],
        sets: Vec<Value>,
        body: &'p Expr,
        env: Env<'p>,
        cx: &Ctx,
        entries: FunctionTarget,
    ) -> R<Value> {
        self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
            binds,
            sets,
            body,
            env,
            ctx: SnapCtx::from_ctx(cx),
            excepts: Vec::new(),
            maker: self.maker(),
            entries,
        }))
    }

    /// Eagerly materializes a function constructor `[binds |-> body]` to a canonical function
    /// value. The bounds' sets resolve in `env`, and `body` in the entry frames over it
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
        let _domain = self.early_domain(body, sets);
        let from = self.bound_provenance(binds, env, cx);
        let unbuilt = || {
            let entries = (self.constructor(binds, sets, body, env)).entries(self.target());
            self.hold_lambda(binds, sets.to_vec(), body, env.clone(), cx, entries)
        };
        // Tool.eval leaves recursive functions lazy. A failed speculative entry or sort
        // becomes observable only when the caller actually forces the function
        let failed = |f: Fault, helper: Option<EntryHelper<'p>>| {
            if speculative && (f.is_tlc_error() || matches!(f, Fault::MaybeEval(_))) {
                self.caught_failure();
                return Ok(());
            }
            if matches!(build, FunctionBuild::Force) || TlcError::of(&f).is_none() {
                return Err(f);
            }
            if helper.is_some_and(|helper| helper.recursive) || self.lazy.keep.get() {
                return Ok(());
            }
            Err(self.leaves_constructor(f))
        };
        let walked = self.each_entry_key(binds, (sets, &from), env, &mut |entry_env, keys| {
            let k = self.listed_key(keys, &from);
            let v = {
                let _deferred = match build {
                    FunctionBuild::Construct(Effects::Run) => None,
                    FunctionBuild::Construct(Effects::Deferred(why)) => Some(self.defer(why)),
                    FunctionBuild::Force if lists_in_order(sets) => None,
                    FunctionBuild::Force => Some(self.defer(Deferral::FunctionEntries)),
                };
                self.bound_entry(body, entry_env, &k, sets)
                    .and_then(|(entry, inner)| self.held(entry, &inner, cx))
            };
            let v = match v {
                Ok(v) => v,
                Err(f) => {
                    failed(f, self.function_helper(body, entry_env, 0))?;
                    return Ok(false);
                }
            };
            let entry = (k.value, v);
            self.budget().push(&mut kv, entry)?;
            Ok(true)
        });
        if !walked? {
            return unbuilt();
        }
        // a graph built before TLC needs it must still guard ambiguous misses
        // and action calls. Only a forced conversion establishes listed keys
        let dom = match sets {
            _ if speculative => Dom::Unbuilt,
            [set] => Dom::of(set),
            _ => Dom::Listed,
        };
        // a failed sort is placed by its keys, which building the function takes
        let keys: Option<Vec<Value>> = (self.in_diagnostic()
            && matches!(build, FunctionBuild::Force))
        .then(|| kv.iter().map(|(k, _)| k.clone()).collect());
        let walk = if single && warpspec_tlc_value::set_enum_items(&sets[0]).is_some() {
            KeyWalk::Sorted
        } else {
            KeyWalk::Domain
        };
        match Value::built_function(kv, walk, dom, self.budget()) {
            Ok(built) => Ok(built),
            Err(f) => {
                if let Some(keys) = keys {
                    let keys: Vec<&Value> = keys.iter().collect();
                    let source = self.unobserved(|| self.sorting_keys(&keys, &from));
                    self.raised_on(source, &[], &f);
                }
                failed(f, self.function_helper(body, env, binds.len()))?;
                unbuilt()
            }
        }
    }

    /// The error `f`, met building a function (`FcnLambdaValue.toFcnRcd`), as it leaves the
    /// unbuilt function TLC gives the constructor's source. One built outside the call-stack
    /// tool has no source to wrap with
    fn leaves_constructor(&self, f: Fault) -> Fault {
        match self.untraced() {
            true => f,
            false => f.wrapped().sourced(),
        }
    }

    pub(super) fn eval_except(
        &self,
        f: &'p Expr,
        ups: &'p [(Vec<PathEl>, Expr)],
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<Value> {
        // the replay follows the branch a conditional takes, whose value this updates, and the
        // parts no path names are passed on
        let (f, v) = match self.in_diagnostic() {
            true => self.selected_operand(f, env, cx, Self::held)?,
            false => (f, self.held(f, env, cx)?),
        };
        let mut v = self.taken_whole(v)?;
        for (done, (path, x)) in ups.iter().enumerate() {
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
            let refused = |depth, held: &Value, fault: &Fault| {
                let refusal = Refusal {
                    whole: &v,
                    depth,
                    held,
                };
                self.update_refused((f, &ups[..done]), &keys, refusal, (env, cx), fault)
            };
            let built = self.replaced((f, &ups[..done]), &keys, env, cx);
            let update = Update {
                x,
                env,
                cx,
                built: built.as_ref(),
            };
            v = self.except(&v, &keys, update, &refused)?;
        }
        Ok(v)
    }

    /// `[v EXCEPT !keys = update]`, noting with `refused` a part that fails to find its key
    pub(super) fn except(
        &self,
        v: &Value,
        keys: &[Value],
        update: Update<'_, 'p>,
        refused: &dyn Fn(usize, &Value, &Fault),
    ) -> R<Value> {
        self.except_from(v, keys, update, 0, refused)
    }

    /// [`Self::except`] on `v`, the part the first `depth` of `keys` lead to
    fn except_from(
        &self,
        v: &Value,
        keys: &[Value],
        update: Update<'_, 'p>,
        depth: usize,
        refused: &dyn Fn(usize, &Value, &Fault),
    ) -> R<Value> {
        let keys_left = &keys[depth..];
        if keys_left.is_empty() {
            return Ok(v.clone());
        }
        if matches!(v, Value::LazyFun(_)) {
            let mut cur = v.clone();
            for (at, k) in (depth..).zip(keys_left) {
                let found = self.select_for_except(&cur, k);
                let Some(next) = found.inspect_err(|fault| refused(at, &cur, fault))? else {
                    return Ok(v.clone());
                };
                cur = next;
            }
            let new = self.held(update.x, &update.scope(cur), update.cx)?;
            return self.take_except_val(v, keys_left, new);
        }
        let Some((k, rest)) = keys_left.split_first() else {
            return Ok(v.clone());
        };
        // the value only counts as read for a record whose names others hold
        let unread = rest.is_empty()
            && v.order().is_some_and(Order::shares_names)
            && !names_old_value(update.x);
        let apply = match unread {
            true => Value::apply_unread,
            false => Value::apply,
        };
        let found = self.select_by(v, k, apply);
        let Some(old) = found.inspect_err(|fault| refused(depth, v, fault))? else {
            return Ok(v.clone());
        };
        let new = if rest.is_empty() {
            self.held(update.x, &update.scope(old), update.cx)?
                .normalized(self.budget())?
        } else {
            self.except_from(&old, keys, update, depth + 1, refused)?
        };
        replace_at(v, k, new, self.budget())
    }

    /// Walks one step of an `EXCEPT` path on `v` (TLC's `Value.select`), returning `Ok(None)`
    /// when `k` is outside `v`'s domain and TLC leaves the function unchanged
    fn select_for_except(&self, v: &Value, k: &Value) -> R<Option<Value>> {
        self.select_by(v, k, Value::apply)
    }

    /// [`Self::select_for_except`], reading a built function with `apply`
    fn select_by(
        &self,
        v: &Value,
        k: &Value,
        apply: fn(&Value, &Value, value::Budget<'_>) -> R<Option<Value>>,
    ) -> R<Option<Value>> {
        if let Value::LazyFun(id) = v {
            return self.lazy_fun_select(*id, k);
        }
        self.tests_kind_first(v, k)?;
        let found = apply(v, k, self.budget()).map_err(|f| v.select_fault(k, f))?;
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
        if !self.lazy.built_early.get() {
            return Ok(());
        }
        if v.key_refusal(k).is_some() {
            return Err(Fault::unsupported(format!(
                "EXCEPT at the key {k}, of another kind than the keys of {v}, which TLC may hold \
                 unbuilt"
            )));
        }
        // an unbuilt function of several bounds fails a shorter key and updates at a longer one
        if let Some(bounds) = key_width(v)
            && tuple_width(k) != Some(bounds)
        {
            return Err(Fault::unsupported(format!(
                "EXCEPT at the key {k}, no tuple as long as its keys, of {v}, which TLC may hold \
                 unbuilt"
            )));
        }
        Ok(())
    }

    /// Refuses the key `k` of `v`, a function the interpreter holds built, where it is longer than
    /// each key of `v`. One TLC still holds unbuilt binds the first parts of such a key, so where
    /// this machine built a function early the answer is not known
    pub(super) fn tests_key_width(&self, v: &Value, k: &Value) -> R<()> {
        if self.lazy.built_early.get()
            && let Some(width) = tuple_width(k)
            && let Some(bounds) = key_width(v)
            && width > bounds
        {
            return Err(long_key_refusal(bounds, width));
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
        match v.key_refusal(k) {
            Some(refusal) => Err(Fault::eval(format!(
                "Attempted to {} {}",
                refusal.attempted(),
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

    /// Whether any of the deferred updates `excepts` changes the entry at `k`
    pub(super) fn updates_entry(&self, excepts: &[LazyExcept], k: &Value) -> R<bool> {
        let matched = self.match_excepts(excepts, k)?;
        Ok(matched.replacement.is_some() || !matched.suffixes.is_empty())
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
        let (body, env) = (entry.body, entry.env.clone());
        // TLC can evaluate the whole body again while printing the rejected argument
        let rejected = || {
            if self.may_have_effects(body, &env) {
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

    /// Evaluates a lazy function's base body at `k`, matching TLC's `FcnLambdaValue.select` /
    /// `apply`
    fn eval_lazy_fun_base(
        &self,
        id: value::LazyFunId,
        entry: &LazyFunEntry<'p>,
        k: &Value,
        access: LazyAccess,
    ) -> R<Selected> {
        let _g = self.enter()?;
        let mut inner = entry.env.clone();
        let materialized;
        let (applying, of_key) = match access {
            LazyAccess::Apply { built, .. } => (Applying::Value, built),
            LazyAccess::Select => (Applying::Select, None),
        };
        // selection reaches the bound only for an unconverted lambda. Unlike a speculative
        // listing this is the actual membership test, including its error on a model value
        let member = |part: &Value, at: usize| {
            self.in_bound(
                (part, at),
                entry.constructor(),
                of_key,
                &|| match entry.maker {
                    Maker::CallStack | Maker::Plain => {
                        self.provenance(&entry.binds[at].set, &entry.env, &entry.ctx.as_ctx())
                    }
                    Maker::Search => Provenance::UNSOURCED,
                },
            )
        };
        let mismatch = |why| {
            self.lambda_fault(
                Ok(Value::LazyFun(id)),
                entry.constructor(),
                applying,
                (k, of_key),
                why,
            )
        };
        let mut k = k;
        if entry.binds.len() == 1 {
            if !member(k, 0)? {
                return Ok(Selected::Outside(0));
            }
            let b = &entry.binds[0];
            materialized = self.argument_tuple(k, b.tuple)?;
            k = materialized.as_ref();
            if b.tuple {
                let Value::Seq(xs, _) = k else {
                    return Err(mismatch(LambdaFailure::ArgumentList));
                };
                if xs.len() != b.n as usize {
                    if matches!(access, LazyAccess::Apply { .. }) {
                        return Err(null_tuple_result());
                    }
                    return Ok(Selected::Outside(0));
                }
            }
            let slots = destructure_slots(b, k)?;
            inner = push(&inner, self.placed_key(slots, (entry.binds, 0), of_key));
        } else {
            let Some(xs) = self.to_tuple(k)? else {
                return Err(mismatch(LambdaFailure::ArgumentList));
            };
            for (at, (b, part)) in entry.binds.iter().zip(xs.iter()).enumerate() {
                if !member(part, at)? {
                    return Ok(Selected::Outside(at));
                }
                let arg = self.argument_tuple(part, b.tuple)?;
                let part = arg.as_ref();
                if b.tuple {
                    let Value::Seq(parts, _) = part else {
                        return Err(mismatch(LambdaFailure::Pattern(at)));
                    };
                    if parts.len() != b.n as usize {
                        if matches!(access, LazyAccess::Apply { .. }) {
                            return Err(mismatch(LambdaFailure::Pattern(at)));
                        }
                        return Ok(Selected::Outside(at));
                    }
                }
                let slots = destructure_slots(b, part)?;
                inner = push(&inner, self.placed_key(slots, (entry.binds, at), of_key));
            }
            check_key_reaches(entry.binds, xs.len())?;
        }
        // FcnLambdaValue.apply replaces only the control, never the captured states
        let mut cx = entry.ctx.as_ctx();
        let target = match access {
            LazyAccess::Apply { control, .. } => {
                cx.control = control;
                self.target()
            }
            LazyAccess::Select => entry.entries,
        };
        let key = Key {
            value: k.clone(),
            built: of_key.cloned(),
        };
        let (body, inner) = self.bound_entry(entry.body, &inner, &key, &entry.sets)?;
        (self.under(target, || self.held(body, &inner, &cx))).map(Selected::Value)
    }

    fn lazy_fun_lookup(&self, id: value::LazyFunId, k: &Value, access: LazyAccess) -> R<Selected> {
        let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
        if let Some(graph) = pending.graph() {
            return match access {
                LazyAccess::Select => Ok(self
                    .select_for_except(graph, k)?
                    .map_or(Selected::Outside(0), Selected::Value)),
                LazyAccess::Apply { .. } => apply(graph, k, self.budget()).map(Selected::Value),
            };
        }
        let entry = pending.entry();
        let matched = self.match_excepts(&entry.excepts, k)?;
        let mut res = match matched.replacement {
            Some(v) => v,
            None => match self.as_made(entry.maker, || {
                self.eval_lazy_fun_base(id, entry, k, access)
            })? {
                Selected::Value(v) => v,
                outside @ Selected::Outside(_) => return Ok(outside),
            },
        };
        for ex in matched.suffixes {
            res = self.take_except_val(&res, &ex.path, ex.value)?;
        }
        Ok(Selected::Value(res))
    }

    /// Selection for EXCEPT keeps the captured control and tolerates a missing key
    pub(super) fn lazy_fun_select(&self, id: value::LazyFunId, k: &Value) -> R<Option<Value>> {
        Ok(match self.lazy_fun_lookup(id, k, LazyAccess::Select)? {
            Selected::Value(v) => Some(v),
            Selected::Outside(_) => None,
        })
    }

    /// Application uses the caller's control and requires a key in the domain
    pub(super) fn lazy_fun_apply(
        &self,
        id: value::LazyFunId,
        key: &Key,
        control: Control,
    ) -> R<Value> {
        let k = &key.value;
        let access = LazyAccess::Apply {
            control,
            built: key.built.as_ref(),
        };
        let at = match self.lazy_fun_lookup(id, k, access)? {
            Selected::Value(value) => return Ok(value),
            Selected::Outside(at) => at,
        };
        let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
        Err(self.lambda_fault(
            Ok(Value::LazyFun(id)),
            pending.entry().constructor(),
            Applying::Value,
            (k, key.built.as_ref()),
            LambdaFailure::Outside(at),
        ))
    }

    /// The constructor as `FcnLambdaValue.toString` writes one it cannot list, none where it
    /// has no source of its own
    pub(super) fn constructor_text(&self, of: Constructor<'_, 'p>) -> R<Option<String>> {
        let Some(source) = self.prog.locations.constructor(&of.body.id()) else {
            return Ok(None);
        };
        let mut bounds = Vec::with_capacity(of.binds.len());
        for ((bind, set), names) in of.binds.iter().zip(of.sets).zip(&source.names) {
            // `x, y \in S` is one bound, which TLC writes with its first name alone
            if !bind.shares_set {
                bounds.push(format!(
                    "{names} \\in {}",
                    set.argument_text(self.budget())?
                ));
            }
        }
        Ok(Some(format!(
            "[{} |-> <expression {}>]",
            bounds.join(", "),
            source.body
        )))
    }

    fn lambda_fault(
        &self,
        function: R<Value>,
        of: Constructor<'_, 'p>,
        applying: Applying<'p>,
        key: (&Value, Option<&Rc<Provenance>>),
        why: LambdaFailure,
    ) -> Fault {
        self.lambda_message(function, of, applying, key, why)
            .unwrap_or_else(|f| f)
    }

    /// The failure of applying `function` at `key`, or the fault met while writing it
    fn lambda_message(
        &self,
        function: R<Value>,
        of: Constructor<'_, 'p>,
        applying: Applying<'p>,
        (key, of_key): (&Value, Option<&Rc<Provenance>>),
        why: LambdaFailure,
    ) -> R<Fault> {
        let budget = self.budget();
        let ppr = |v: &Value| -> R<String> { Ok(crate::formats::ppr(&v.argument_text(budget)?)) };
        // TLC writes the constructor where it cannot build the function or print what it holds
        let printed = function.and_then(|f| Ok((ppr(&f)?, f)));
        let function = match printed {
            Ok(printed) => Some(printed),
            Err(f) if f.is_refusal() => return Err(f),
            Err(_) => {
                if self.may_have_effects(of.body, of.env) {
                    return Err(Fault::unsupported(
                        "effects while printing a function outside its domain",
                    ));
                }
                self.caught_failure();
                None
            }
        };
        let text = match &function {
            Some((text, _)) => format!("\n{text}"),
            None => (self.constructor_text(of)?)
                .map(|text| format!("\n{}", crate::formats::ppr(&text)))
                .unwrap_or_default(),
        };
        let argument = |at: usize| match key {
            Value::Seq(parts, _) if of.binds.len() > 1 => parts.get(at).unwrap_or(key),
            _ => key,
        };
        // the tool names the applied function's place after its message, and leaves out the
        // line break after an argument except where a tuple bound rejects it
        let (gap, place) = match applying {
            Applying::Value | Applying::Select => ("\n", String::new()),
            Applying::Action(f) => (
                "",
                (self.prog.locations.get(&f.id()))
                    .map(crate::load::SpecLoc::location)
                    .unwrap_or_default(),
            ),
        };
        let reason = match why {
            LambdaFailure::Outside(0) if of.binds.len() == 1 => format!(
                "the first argument is:\n{}{gap}which is not in its domain.",
                ppr(key)?
            ),
            LambdaFailure::Outside(at) => {
                let arg = ppr(argument(at))?;
                let outside = match applying {
                    _ if of.binds[at].tuple => "\nwhich is not in its domain.".to_owned(),
                    Applying::Action(_) => "which is not in its domain.".to_owned(),
                    Applying::Value | Applying::Select => {
                        let domain = Value::Lazy(LazySet::new(Lazy::Product(of.sets.to_vec())));
                        format!(
                            "\nwhich is not in the function's domain {}.",
                            domain.argument_text(budget)?
                        )
                    }
                };
                format!("the argument number {} is:\n{arg}{outside}", at + 1)
            }
            LambdaFailure::Pattern(at) => format!(
                "the argument number {} is:\n{}{gap}which does not match its formal parameter.",
                at + 1,
                ppr(argument(at))?
            ),
            LambdaFailure::ArgumentList => format!(
                "the argument list is:\n{}\nwhich does not match its formal parameter.",
                ppr(key)?
            ),
        };
        // A startup graph survives diagnostic replay. Application must still
        // fail on that graph, but selection can now skip the update entirely.
        if let Some((_, Value::LazyFun(id))) = &function {
            let graph = self.lazy.funs.borrow()[id.0 as usize].graph().cloned();
            if let Some(graph) = graph
                && self.startup_holds_function(*id)?
            {
                if matches!(applying, Applying::Select) {
                    return Err(Fault::unsupported(
                        "formatting a shared function changes its EXCEPT selection during replay",
                    ));
                }
                graph.select(key, budget)?;
                return Err(Fault::unsupported(
                    "formatting a shared function changes its application during replay",
                ));
            }
        }
        let message = format!("In applying the function{text},\n{reason}\n{place}");
        let key = Shown::new(key, of_key.map_or(Provenance::UNKNOWN, |of| (**of).clone()));
        Ok(match &function {
            Some((_, f)) => self.evaluator_fault_formatting(&[Shown::unplaced(f), key], message),
            None => self.evaluator_fault_formatting(&[key], message),
        })
    }

    /// Function keys are eager, in order, unlike operator arguments
    pub(super) fn function_key(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Key> {
        let value = match args {
            [a] => self.eval(a, env, cx)?,
            _ => Value::seq(
                args.iter()
                    .map(|a| self.eval(a, env, cx))
                    .collect::<R<_>>()?,
                self.budget(),
            )?,
        };
        let built = self.key_provenance(args, env, cx);
        Ok(Key { value, built })
    }

    /// Whether the set of bound `at` holds `part`, the argument there of a key from `of_key`.
    /// `bound` gives where the set came from
    fn in_bound(
        &self,
        (part, at): (&Value, usize),
        of: Constructor<'_, 'p>,
        of_key: Option<&Rc<Provenance>>,
        bound: &dyn Fn() -> Provenance,
    ) -> R<bool> {
        let set = &of.sets[at];
        value::member(part, set, self.budget()).inspect_err(|f| {
            if !self.in_diagnostic() {
                return;
            }
            let of_part = match (of_key, of.binds.len()) {
                (None, _) => Provenance::UNKNOWN,
                (Some(key), 1) => (**key).clone(),
                (Some(key), _) => key.part(&Value::Int(at as i64 + 1), self.budget()),
            };
            self.member_refused((part, of_part), (set, bound()), f);
        })
    }

    /// Bind one key component per bound, or the whole key for a single bound. `built` gives the
    /// function a failure to bind one writes, and `bound` where the set of each bound came from
    pub(super) fn bind_lambda_key(
        &self,
        of: Constructor<'_, 'p>,
        key: &Key,
        applying: Applying<'p>,
        bound: &dyn Fn(usize) -> Provenance,
        built: impl FnOnce() -> R<Value>,
    ) -> R<(Key, Env<'p>)> {
        let Constructor {
            binds, env: fenv, ..
        } = of;
        let of_key = &key.built;
        let key = self.argument_tuple(&key.value, binds.len() > 1)?;
        let failed = |key: &Value, why| {
            Err(self.lambda_fault(built(), of, applying, (key, of_key.as_ref()), why))
        };
        let parts = match (binds.len(), key.as_ref()) {
            (1, k) => std::slice::from_ref(k),
            (_, Value::Seq(xs, _)) => xs.as_ref(),
            _ => return failed(&key, LambdaFailure::ArgumentList),
        };
        let mut inner = fenv.clone();
        for (at, (b, part)) in binds.iter().zip(parts).enumerate() {
            if !self.in_bound((part, at), of, of_key.as_ref(), &|| bound(at))? {
                return failed(&key, LambdaFailure::Outside(at));
            }
            let arg = self.argument_tuple(part, b.tuple)?;
            if binds.len() == 1
                && b.tuple
                && matches!(arg.as_ref(), Value::Seq(xs, _) if xs.len() != b.n as usize)
            {
                return Err(null_tuple_result());
            }
            if b.tuple && !matches!(arg.as_ref(), Value::Seq(xs, _) if xs.len() == b.n as usize) {
                let why = match binds.len() {
                    1 => LambdaFailure::ArgumentList,
                    _ => LambdaFailure::Pattern(at),
                };
                return failed(&key, why);
            }
            let slots = destructure_slots(b, arg.as_ref())?;
            inner = push(&inner, self.placed_key(slots, (binds, at), of_key.as_ref()));
        }
        check_key_reaches(binds, parts.len())?;
        let key = Key {
            value: key.into_owned(),
            built: of_key.clone(),
        };
        Ok((key, inner))
    }
}

fn null_tuple_result() -> Fault {
    Fault::unsupported("a tuple member of the wrong width makes a lazy function return Java null")
}

/// TLC reads the tuple of arguments past its end once every argument it holds is bound, which
/// raises a Java exception of no class of TLC's (see `enumeration_slots`)
fn check_key_reaches(binds: &[Bind], width: usize) -> R<()> {
    if width < binds.len() {
        return Err(
            Fault::eval(format!("Index {width} out of bounds for length {width}")).sourced(),
        );
    }
    Ok(())
}

/// A lambda binds the first parts of a longer key, but its converted graph compares the whole key
pub(super) fn long_key_refusal(bounds: usize, width: usize) -> Fault {
    Fault::unsupported(format!(
        "applying a function of {bounds} bounds at a tuple of length {width}, which TLC answers \
         by whether it has converted the function"
    ))
}

/// How many parts each key of the built function `v` has, where every key is a tuple of as many
fn key_width(v: &Value) -> Option<usize> {
    let Value::Fun(kv, _) = v else { return None };
    let first = tuple_width(&kv.first()?.0)?;
    kv.iter()
        .all(|(key, _)| tuple_width(key) == Some(first))
        .then_some(first)
}

pub(super) fn tuple_width(key: &Value) -> Option<usize> {
    match key {
        Value::Seq(xs, _) => Some(xs.len()),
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
            let mut v = budget.vec_of(xs.stored())?;
            v[i] = new;
            Value::Seq(xs.updated(v, budget)?, *dom)
        }
        Value::Rec(fs, form) => {
            let Value::Str(a) = k else {
                unreachable!("a record's key is a string")
            };
            let mut v = budget.vec_of(fs.stored())?;
            let entries = match v.iter().position(|(n, _)| n == a) {
                Some(slot) => {
                    v[slot].1 = new;
                    fs.updated_at(slot, v, budget)?
                }
                None => fs.updated(v, budget)?,
            };
            Value::Rec(entries, *form)
        }
        Value::Fun(kv, dom) => {
            let mut v = budget.vec_of(kv.stored())?;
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
