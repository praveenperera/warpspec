//! Evaluating a function's target or a domain with TLC's KeepLazy, and TLC's lazy values

use std::cell::Cell;
use std::rc::Rc;

use warpspec_sema::evaluation::{Constructor, FunctionTarget};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, JavaNative};
use warpspec_tlc_value::val::ValueSources;
use warpspec_tlc_value::{RuntimeClass, SetSource};
use warpspec_value::canon::LazyState;

use crate::diagnostic::{ValueSource, is_scalar, members_hold_no_source};
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::context::{Ctx, SnapCtx, SnapSt};
use crate::eval::effects::Deferral;
use crate::eval::env::{Binding, Closure, Env, Frame, lookup};
use crate::eval::filter::LazyFilterEntry;
use crate::eval::function::{FunctionBuild, LazyExcept, LazyFunEntry};
use crate::eval::made::Made;
use crate::eval::members::Members;
use crate::eval::misread::Read;
use crate::eval::node::Branch;
use crate::eval::recursion::EntryState;
use crate::fingerprint::State;
use crate::value::{self, Conversion, Dom, FunctionView, Items, Lazy, LazySet, Value};

/// Forwarding a lazy argument shares the original partial state, even
/// through another parameter or an alias selected by an expression.
#[derive(Clone, Default)]
pub(super) enum ArgumentWalk {
    #[default]
    Independent,
    Shared(Rc<Cell<Walk>>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Walk {
    Ready,
    Walked,
}

impl ArgumentWalk {
    fn share(&mut self) {
        if matches!(self, Self::Independent) {
            *self = Self::Shared(Rc::new(Cell::new(Walk::Ready)));
        }
    }

    pub(super) fn check(&self) -> R<()> {
        if let Self::Shared(state) = self
            && state.get() == Walk::Walked
        {
            return Err(Fault::unsupported(
                "a second application of a function argument walked as an action",
            ));
        }
        Ok(())
    }

    pub(super) fn begin(&self) -> R<()> {
        self.check()?;
        if let Self::Shared(state) = self {
            state.set(Walk::Walked);
        }
        Ok(())
    }
}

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
        walk: ArgumentWalk,
    },
}

/// A side of an equality TLC asks, with what is known of its source and of its parts
struct Compared {
    v: Value,
    own: ValueSource,
    made: Made,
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
            Binding::Let(..) | Binding::Thunk(..) | Binding::Val(_) | Binding::Op(_) => {
                return Ok(None);
            }
        };
        match memo.get_callable(cx, self.budget(), owner) {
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
                    state.context(cx),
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

    pub(super) fn eval_target(&self, f: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Callable<'p>> {
        let prev = self.lazy.keep.replace(true);
        let target = self.eval_lazy_mode(f, env, cx, FunctionTarget::KeepLazy);
        self.lazy.keep.set(prev);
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
            Callable::Val(v @ (Value::Seq(..) | Value::Rec(..)), ValueSource::Unknown)
                if !self.adopted(&v) && self.made(f, env, cx).unsourced() =>
            {
                Ok(Callable::Val(v, ValueSource::Parts))
            }
            target => Ok(target),
        }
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
                    let set = sets.into_iter().next().expect("one bound");
                    self.adopt(&set);
                    Ok(set)
                } else {
                    Ok(Value::Lazy(LazySet::new(Lazy::Product(sets))))
                }
            }
            Callable::Val(v, _) => {
                let v = self.taken_whole(v)?;
                let domain = v.domain(self.budget()).inspect_err(|f| {
                    // `Tool` refuses a value that is no function
                    if !v.is_fcn() {
                        self.raised_here(f);
                    }
                })?;
                // TLC hands out the interval or the bound a function was built on itself
                let shared = v.unbuilt()
                    || matches!(
                        v,
                        Value::LazyFun(_)
                            | Value::Fun(_, Dom::Interval)
                            | Value::Seq(_, Dom::Interval)
                    );
                if shared {
                    self.adopt(&domain);
                }
                Ok(domain)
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
        self.for_any_reading(|| self.frame(e, || self.lazy_node(e, env, cx, mode)))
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
            return self.eval_entry(entry.body, &entry.env, entry.state, cx, mode);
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
                    walk: ArgumentWalk::Independent,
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
                        if let Some(c) = memo.argument(cx, self.budget())? {
                            return Ok(c);
                        }
                        let mut res = self.eval_lazy_mode(x, tenv, cx, mode)?;
                        if let Callable::Lambda { walk, .. } = &mut res {
                            walk.share();
                        }
                        memo.put_callable(cx, &res, Some(frame), &self.lazy.cyclic_frames);
                        Ok(res)
                    }
                    Binding::Let(d, from, memo) if d.params.is_empty() => {
                        let keep = memo.may_keep();
                        if keep && let Some(c) = memo.get_callable(cx, self.budget(), Some(frame)) {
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
                let source = match self.built_by(e, env, cx) {
                    ValueSource::Unknown if self.made(e, env, cx).unsourced() => ValueSource::Parts,
                    source => source,
                };
                Ok(Callable::Val(v, source))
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
        self.expression_source(e, env, cx)
    }

    /// [`Self::built_by`] in any pass. The search's own evaluation holds no sources, so there it
    /// answers what the call-stack tool will record when it evaluates `e` again
    fn expression_source(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> ValueSource {
        let Ok(Origin { e, cx, .. }) = self.origin(e, env, cx) else {
            return ValueSource::Unknown;
        };
        match &e.kind {
            _ if builds_with_source(e) => self.built_at(e),
            ExprKind::Builtin(BuiltinId::Java(JavaNative::FromCbor), _) => ValueSource::Decoded,
            // a function keeps no source, but what it holds may
            ExprKind::FuncCons(..) | ExprKind::Builtin(BuiltinId::ColonGt, _) => ValueSource::Parts,
            // a cfg constant, or the result of a module's Java method that holds no built value
            ExprKind::Const(_)
            | ExprKind::Builtin(
                BuiltinId::Range
                | BuiltinId::Boolean
                | BuiltinId::Nat
                | BuiltinId::IntSet
                | BuiltinId::Strings
                | BuiltinId::Any,
                _,
            ) => ValueSource::Unsourced,
            ExprKind::Var(i) => self.var_source(i.index(), false, &cx),
            ExprKind::Primed(i) => self.var_source(i.index(), true, &cx),
            ExprKind::Call(id, args)
                if args.is_empty()
                    && self.may_keep(*id)
                    && self.prog.cache(*id).memo.borrow().value().is_some() =>
            {
                ValueSource::Unsourced
            }
            _ => ValueSource::Unknown,
        }
    }

    /// The expression whose value `e` passes on unchanged in `env` and `cx`, through labels, LETs,
    /// arguments and definitions, `Err` where a chain of them is too long to follow
    pub(super) fn origin<'e>(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx<'e>,
    ) -> Result<Origin<'p, 'e>, ChainTooLong> {
        let mut at = Origin {
            e,
            env: env.clone(),
            cx: *cx,
        };
        for _ in 0..32 {
            if let Branch::Into { expr, env: inner } = Branch::unguarded(at.e, &at.env) {
                at.e = expr;
                at.env = inner.unwrap_or(at.env);
                continue;
            }
            match &at.e.kind {
                ExprKind::Prime(x) if !at.cx.primed => {
                    at.e = x;
                    at.cx = at.cx.primed();
                }
                ExprKind::Local(s) => {
                    let (b, frame) = lookup(&at.env, *s);
                    let (e, env) = match b {
                        Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => (*x, tenv.clone()),
                        Binding::Let(d, from, _) if d.params.is_empty() => {
                            (&d.body, self.let_env(d, *from, frame))
                        }
                        Binding::Val(_) | Binding::Op(_) | Binding::Let(..) => return Ok(at),
                    };
                    at.e = e;
                    at.env = env;
                }
                ExprKind::Call(id, args) if args.is_empty() => {
                    let op = &self.prog.hir.ops[*id];
                    if !op.params.is_empty() || op.rec_fn || self.may_keep(*id) {
                        return Ok(at);
                    }
                    at.env = self.definition_env(*id, &at.env);
                    at.e = &op.body;
                }
                _ => return Ok(at),
            }
        }
        Err(ChainTooLong)
    }

    /// The sources of the members of the set `set` evaluates to in `env` and `cx`, which TLC
    /// gives the values it takes from the set
    pub(crate) fn member_sources(&self, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> MemberSources {
        let unknown = MemberSources::All(ValueSource::Unknown);
        if !self.in_diagnostic() {
            return unknown;
        }
        let Ok(at) = self.origin(set, env, cx) else {
            return unknown;
        };
        // TLC makes each member as it lists the set, so only its parts can hold a source
        if self.member_made(set, env, cx).unsourced() {
            return MemberSources::All(ValueSource::Parts);
        }
        match &at.e.kind {
            ExprKind::SetFilter(bind, _) => self.member_sources(&bind.set, &at.env, &at.cx),
            ExprKind::SetMap(body, _) if builds_with_source(body) => {
                MemberSources::All(self.built_at(body))
            }
            ExprKind::SetEnum(items) => {
                let source = |e| self.built_by(e, &at.env, &at.cx);
                if let [e, rest @ ..] = &items[..] {
                    let shared = source(e);
                    if rest.iter().all(|e| source(e) == shared) {
                        return MemberSources::All(shared);
                    }
                }
                if !items.iter().all(evaluates_again) {
                    return unknown;
                }
                let listed = items.iter().map(|e| {
                    let v = self.off_stack(|| self.eval(e, &at.env, &at.cx))?;
                    Ok((v, source(e)))
                });
                listed
                    .collect::<R<Vec<_>>>()
                    .map_or(unknown, MemberSources::Listed)
            }
            _ => unknown,
        }
    }

    /// The sources of the keys of a function built on the set `set` in `env` and `cx`. What
    /// startup computed holds no source at any depth
    pub(super) fn key_sources(&self, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> MemberSources {
        match self.built_by(set, env, cx) {
            ValueSource::Unsourced => MemberSources::All(ValueSource::Unsourced),
            ValueSource::Built(_)
            | ValueSource::Parts
            | ValueSource::Decoded
            | ValueSource::Closure(_)
            | ValueSource::Unknown => self.member_sources(set, env, cx),
        }
    }

    /// The source of `member`, taken from a set whose members have `sources`
    pub(crate) fn member_source(&self, sources: &MemberSources, member: &Value) -> ValueSource {
        match (self.source_of(member), sources) {
            _ if self.adopted(member) => ValueSource::Unknown,
            (ValueSource::Unknown, MemberSources::All(source)) => *source,
            (ValueSource::Unknown, MemberSources::Listed(listed)) => {
                // the sort keeps the first of several equal members
                (listed.iter())
                    .find(|(v, _)| value::same(v, member, self.budget()))
                    .map_or(ValueSource::Unknown, |(_, source)| *source)
            }
            (known, _) => known,
        }
    }

    /// The source an error listing `UNION v` leaves through, where `v` is the value of `set` in
    /// `env` and `cx`. TLC adds each member to a new enumeration, which holds no source, by asking
    /// every member before it whether it equals the new one, so only the two compared can hold one
    pub(crate) fn union_source(
        &self,
        set: &'p Expr,
        v: &Value,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> ValueSource {
        if !self.in_diagnostic() {
            return ValueSource::Unknown;
        }
        let Ok(at) = self.origin(set, env, cx) else {
            return ValueSource::Unknown;
        };
        let sets = match &at.e.kind {
            ExprKind::SetEnum(sets) => &sets[..],
            _ => &[],
        };
        let written = (!sets.is_empty())
            .then(|| {
                sets.iter()
                    .map(|set| self.written_members(set, &at.env, &at.cx))
                    .collect::<Option<Vec<_>>>()
            })
            .flatten();
        if let Some(written) = written {
            let written: Vec<Compared> = written.into_iter().flatten().collect();
            return self.refused_equality(&written);
        }
        let unsourced = |x: &Value| self.source_of(x) == ValueSource::Unsourced;
        let scalars = (warpspec_tlc_value::set_enum_items(v).into_iter())
            .flat_map(|sets| sets.iter())
            .all(|set| {
                warpspec_tlc_value::set_enum_items(set).is_some_and(|xs| xs.iter().all(unsourced))
            });
        let made_unsourced = || {
            warpspec_tlc_value::set_enum_items(v)
                .is_some_and(|sets| sets.iter().all(members_hold_no_source))
                && !self.adopted_within(v)
        };
        let built_unsourced = !sets.is_empty()
            && sets
                .iter()
                .all(|set| match self.member_sources(set, &at.env, &at.cx) {
                    MemberSources::All(ValueSource::Unsourced) => true,
                    MemberSources::All(ValueSource::Parts) => made_unsourced(),
                    MemberSources::All(
                        ValueSource::Built(_)
                        | ValueSource::Decoded
                        | ValueSource::Closure(_)
                        | ValueSource::Unknown,
                    )
                    | MemberSources::Listed(_) => false,
                });
        match scalars || built_unsourced {
            true => ValueSource::Unsourced,
            false => ValueSource::Unknown,
        }
    }

    /// The members of the enumeration `set` in the order it writes them, each with its source,
    /// none where evaluating them again could have an effect
    fn written_members(&self, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Option<Vec<Compared>> {
        let at = self.origin(set, env, cx).ok()?;
        let ExprKind::SetEnum(items) = &at.e.kind else {
            return None;
        };
        let listed = items.iter().map(|e| {
            let from = self.origin(e, &at.env, &at.cx).ok()?;
            let bound = matches!(&from.e.kind, ExprKind::Local(s)
                if matches!(lookup(&from.env, *s).0, Binding::Val(_)));
            if !bound && !evaluates_again(from.e) {
                return None;
            }
            let v = self
                .off_stack(|| self.eval(from.e, &from.env, &from.cx))
                .ok()?;
            Some(Compared {
                // as written, since a name is what shares the value with another use
                own: self.own_source(e, &v, &at.env, &at.cx),
                made: self.made(from.e, &from.env, &from.cx),
                v,
            })
        });
        listed.collect()
    }

    /// The source the error of the first two `members` whose equality fails leaves through, as TLC
    /// compares each with every one kept before it
    fn refused_equality(&self, members: &[Compared]) -> ValueSource {
        let mut kept: Vec<&Compared> = Vec::new();
        for new in members {
            let mut held = false;
            for asked in &kept {
                match value::eq(&asked.v, &new.v, self.budget()) {
                    Ok(equal) => held = equal,
                    Err(_) if is_scalar(&asked.v) && !self.adopted(&asked.v) => {
                        return ValueSource::Unsourced;
                    }
                    Err(_) => return self.compares(asked, new),
                }
                if held {
                    break;
                }
            }
            if !held {
                kept.push(new);
            }
        }
        ValueSource::Unknown
    }

    /// The source an error of `x.equals(y)` leaves through, where `x` is no scalar
    fn compares(&self, x: &Compared, y: &Compared) -> ValueSource {
        // TLC compares an unbuilt function through the one it builds of it, which holds no source
        if !self.listing_failed(x.own)
            && let Value::LazyFun(id) = x.v
            && let Some(v) = self.built_graph(id)
        {
            let (own, made) = (ValueSource::Parts, x.made.clone());
            return self.compares(&Compared { v, own, made }, y);
        }
        if matches!(x.own, ValueSource::Parts | ValueSource::Unsourced)
            && self.equality_meets_no_source(&x.v, &y.v, &x.made)
        {
            return ValueSource::Unsourced;
        }
        let asked = self.asked(self.with_parts(y.own, &y.v), &y.v);
        self.between(self.with_parts(x.own, &x.v), asked)
    }

    /// The source of `key`, a key of the function `f` builds in `env` and `cx`, as far as the set
    /// it came from tells
    pub(super) fn key_source(
        &self,
        f: &'p Expr,
        key: &Value,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> ValueSource {
        if !self.adopted(key) && self.made(f, env, cx).key().unsourced() {
            return self.with_parts(ValueSource::Parts, key);
        }
        let Ok(at) = self.origin(f, env, cx) else {
            return ValueSource::Unknown;
        };
        match &at.e.kind {
            ExprKind::FuncCons(binds, _) if binds.len() == 1 => {
                let keys = self.key_sources(&binds[0].set, &at.env, &at.cx);
                self.with_parts(self.member_source(&keys, key), key)
            }
            _ => ValueSource::Unknown,
        }
    }

    /// The source of `v`, the value `e` evaluated to in `env` and `cx`: what the value itself
    /// tells of it, else what the expression does ([`Self::built_by`]). A scalar tells of none,
    /// but `{} \cup v` gives `v` back and its own source to it, and nothing says whether an
    /// `IF` or a `CASE` chose such a union
    pub(crate) fn receiver(&self, e: &'p Expr, v: &Value, env: &Env<'p>, cx: &Ctx) -> ValueSource {
        self.with_parts(self.own_source(e, v, env, cx), v)
    }

    /// [`Self::receiver`], telling a value that holds no source itself from one none of whose
    /// parts does either
    pub(super) fn own_source(
        &self,
        e: &'p Expr,
        v: &Value,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> ValueSource {
        match (self.source_of(v), self.built_by(e, env, cx)) {
            (closure @ ValueSource::Closure(_), _) => closure,
            (ValueSource::Unknown, ValueSource::Unknown)
                if !self.adopted(v) && self.made(e, env, cx).unsourced() =>
            {
                ValueSource::Parts
            }
            // `\cup` with an empty set gives the operand it returns its own source
            (
                ValueSource::Unsourced | ValueSource::Parts | ValueSource::Unknown,
                built @ ValueSource::Built(_),
            ) => built,
            (_, built) if self.adopted(v) => match self.makes_anew(e) {
                true => built,
                false => ValueSource::Unknown,
            },
            (ValueSource::Unknown, built) => built,
            (known, ValueSource::Unknown) if is_scalar(v) => {
                match self.may_choose_union(e, env, cx) {
                    true => ValueSource::Unknown,
                    false => known,
                }
            }
            // the whole of it was built outside the pass
            (ValueSource::Parts, built @ (ValueSource::Unsourced | ValueSource::Decoded)) => built,
            (known, _) => known,
        }
    }

    /// Whether `e` passes on the value of an `IF` or a `CASE` one branch of which is a `\cup`
    fn may_choose_union(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> bool {
        let Ok(Origin { e, env, cx }) = self.origin(e, env, cx) else {
            return true;
        };
        let union = |branch: &'p Expr| match self.origin(branch, &env, &cx) {
            Ok(at) => {
                matches!(at.e.kind, ExprKind::Builtin(BuiltinId::Union, _))
                    || self.may_choose_union(at.e, &at.env, &at.cx)
            }
            Err(ChainTooLong) => true,
        };
        match &e.kind {
            ExprKind::If(_, yes, no) => union(yes) || union(no),
            ExprKind::Case(arms, other) => arms
                .iter()
                .map(|(_, x)| x)
                .chain(other.as_deref())
                .any(union),
            _ => false,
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
        let source = match self.source_of(x) {
            ValueSource::Unknown => self.expression_source(a, env, cx),
            known => known,
        };
        match source {
            ValueSource::Built(_) => SetSource::Expression,
            ValueSource::Unsourced
            | ValueSource::Parts
            | ValueSource::Decoded
            | ValueSource::Closure(_)
            | ValueSource::Unknown => SetSource::None,
        }
    }

    /// Keep the selected branch as the operand source without evaluating its guard twice
    pub(super) fn comparison_operand(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<(&'p Expr, Value)> {
        if matches!(e.kind, ExprKind::If(..) | ExprKind::Case(..)) {
            return self.frame(e, || {
                let _guard = self.enter()?;
                let Branch::Into { expr, env: None } = self.branch(e, env, cx)? else {
                    unreachable!("a conditional selects a branch without binding names")
                };
                self.comparison_operand(expr, env, cx)
            });
        }
        self.eval(e, env, cx).map(|value| (e, value))
    }

    /// Whether each evaluation of `e` makes its value anew, so nothing else shares it. TLC
    /// keeps the value of a bound name, an argument and a `LET` definition
    fn makes_anew(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Label(inner) => self.makes_anew(inner),
            ExprKind::Call(id, args) if args.is_empty() => {
                let op = &self.prog.hir.ops[*id];
                op.params.is_empty()
                    && !op.rec_fn
                    && !self.may_keep(*id)
                    && self.makes_anew(&op.body)
            }
            // these may return an operand itself
            ExprKind::Builtin(BuiltinId::Union | BuiltinId::Domain, _) => false,
            ExprKind::FuncCons(..)
            | ExprKind::Builtin(BuiltinId::ColonGt | BuiltinId::Range, _) => true,
            _ => builds_with_source(e),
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
                self.receiver(a, x, env, cx)
            }
            // an infinite set refuses any other value without asking it
            Value::Lazy(l) if matches!(**l, Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Any) => {
                self.receiver(a, x, env, cx)
            }
            _ => {
                let side = |e: &'p Expr, v: &Value| Compared {
                    own: self.own_source(e, v, env, cx),
                    made: self.made(e, env, cx),
                    v: v.clone(),
                };
                self.compares(&side(a, x), &side(b, y))
            }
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
                ..
            } => self.alloc_lazy_fun(value::PendingFunction::new(LazyFunEntry {
                binds,
                sets,
                body,
                env,
                ctx: SnapCtx::from_ctx(state.context(cx)),
                excepts: Vec::new(),
                keeps: true,
            })),
        }
    }
}

/// An expression whose value others pass on unchanged, with where it is evaluated
pub(super) struct Origin<'p, 'e> {
    pub(super) e: &'p Expr,
    pub(super) env: Env<'p>,
    pub(super) cx: Ctx<'e>,
}

/// A chain of definitions longer than [`Machine::origin`] follows
pub(super) struct ChainTooLong;

/// The sources of a set's members
pub(crate) enum MemberSources {
    /// Every member's
    All(ValueSource),
    /// Each member as an enumeration writes it, with its source
    Listed(Vec<(Value, ValueSource)>),
}

/// Whether `Tool.evalAppl` sets the source of what `e` builds, as it does of the tuples, records
/// and sets it builds, and of the operand a set operator returns. Fingerprinting a state evaluates
/// with no call-stack tool, which sets none
fn builds_with_source(e: &Expr) -> bool {
    matches!(
        &e.kind,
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
            )
    )
}

/// Whether evaluating `e` again in one state gives the same value with no effect
fn evaluates_again(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_) | ExprKind::Const(_) | ExprKind::Var(_) => true,
        ExprKind::Tuple(xs) | ExprKind::SetEnum(xs) => xs.iter().all(evaluates_again),
        ExprKind::Record(fields) => fields.iter().all(|(_, x)| evaluates_again(x)),
        ExprKind::FuncCons(binds, value) => {
            binds.iter().all(|b| evaluates_again(&b.set)) && evaluates_again(value)
        }
        ExprKind::Builtin(BuiltinId::Range, bounds) => bounds.iter().all(evaluates_again),
        _ => false,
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
            entry.enumerable()?;
            let _deferred = self.defer(Deferral::FilterPredicate);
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

    fn filter_source(&self, id: value::LazyFilterId) -> R<Option<String>> {
        let entry = self.lazy.filters.borrow()[id.0 as usize].clone();
        let Some(source) = self.prog.locations.constructor(&entry.body.id()) else {
            return Ok(None);
        };
        Ok(Some(format!(
            "{{{} \\in {} : <expression {}> }}",
            source.names.join(", "),
            entry.set.argument_text(self.budget())?,
            source.body.location()
        )))
    }

    fn fun_source(&self, id: value::LazyFunId) -> R<Option<String>> {
        let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
        self.constructor_text(pending.entry().constructor())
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
        if crate::load::diagnostic_has_effects(pending.entry().body, self.prog.hir.ops.defs()) {
            return Err(Fault::unsupported(
                "effects while reading a stored function for replay",
            ));
        }
        self.build_graph(pending)
    }

    fn fun_print_copy(&self, id: value::LazyFunId) -> R<Value> {
        let copy = self.lazy.funs.borrow()[id.0 as usize].clone();
        self.alloc_lazy_fun(copy)
    }

    fn fun_materialize(&self, id: value::LazyFunId) -> R<Value> {
        self.materialize_fun(id)
            .inspect_err(|f| self.leaves_function(id, f))
    }

    fn fun_for_message(&self, id: value::LazyFunId) -> R<Option<Value>> {
        match self.materialize_fun(id) {
            Ok(graph) => Ok(Some(graph)),
            Err(f) if f.is_tlc_error() => {
                let body = self.lazy.funs.borrow()[id.0 as usize].entry().body;
                if crate::load::diagnostic_has_effects(body, self.prog.hir.ops.defs()) {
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

    /// Records that TLC builds function `id` in only some orders of the variables
    pub(crate) fn may_stay_unbuilt(&self, id: value::LazyFunId) {
        self.lazy.funs.borrow()[id.0 as usize].may_stay_unbuilt();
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
        Ok(built)
    }

    /// The function the lazy function `id` was built into, none while it is unbuilt
    pub(crate) fn built_graph(&self, id: value::LazyFunId) -> Option<Value> {
        let pending = self.lazy.funs.borrow()[id.0 as usize].clone();
        match pending.view() {
            Ok(FunctionView::Graph(graph)) => Some(graph.clone()),
            Ok(FunctionView::Lambda(_)) | Err(_) => None,
        }
    }

    fn build_graph(&self, pending: value::PendingFunction<LazyFunEntry<'p>>) -> R<Value> {
        pending.materialize(|entry| {
            let budget = self.budget();
            // TLC's `FcnLambdaValue.toFcnRcd` calls `this.params.size()` first, raising a
            // runtime error on non-enumerable domains or 32-bit product overflow
            let mut total = 1u64;
            for set in &entry.sets {
                let sz = value::listing_size(set, budget).inspect_err(|f| {
                    // TLC counts these as sets, and the constructor then refuses to walk them
                    let source = match set.runtime_class() {
                        RuntimeClass::Tuple | RuntimeClass::Record | RuntimeClass::FcnRcd => {
                            ValueSource::Unsourced
                        }
                        _ => self.source_of(set),
                    };
                    self.raised_on(source, &[], f);
                })?;
                total = total.saturating_mul(sz);
                if total > i32::MAX as u64 {
                    return Err(Fault::eval(
                        "Overflow when computing the number of elements in a function's domain",
                    ));
                }
            }
            let cx = entry.ctx.as_ctx();
            let caller = self.lazy.keep.replace(entry.keeps);
            let built = self.build_func_cons_eager(
                entry.binds,
                &entry.sets,
                entry.body,
                &entry.env,
                &cx,
                FunctionBuild::Force,
            );
            self.lazy.keep.set(caller);
            let mut built = built?;
            for ex in entry.excepts {
                built = self.take_except_val(&built, &ex.path, ex.value)?;
            }
            Ok(built)
        })
    }
}
