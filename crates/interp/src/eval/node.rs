//! Evaluating one expression to a value

use std::rc::Rc;

use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, Temporal};
use warpspec_tlc_value::RuntimeClass;

use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::context::{Ctx, St};
use crate::eval::effects::Effects;
use crate::eval::env::{Binding, Closure, Env, LetFrom, let_frame, lookup, push};
use crate::eval::filter::FilterSite;
use crate::eval::function::{FunctionBuild, concrete_function};
use crate::eval::lazy::Callable;
use crate::eval::members::Members;
use crate::value::{self, Lazy, LazySet, Value};

/// TLC's `EC.TLC_ENCOUNTERED_FORMULA_IN_PREDICATE` error message for evaluating a temporal
/// operator as a predicate or action (`Tool.java`)
pub(crate) fn temporal_formula_error(t: Temporal) -> String {
    let sym = match t {
        Temporal::Always => "[]A",
        Temporal::Eventually => "<>A",
        Temporal::LeadsTo => "a ~> b",
        Temporal::Wf => "WF",
        Temporal::Sf => "SF",
        Temporal::Eexists => "\\EE",
        Temporal::Aforall => "\\AA",
    };
    format!("TLC encountered a temporal formula ({sym}) when evaluating a predicate or action.")
}

/// Where control flow leads: a branch to follow, or an expression that yields a value itself
pub(super) enum Branch<'p> {
    /// `env` is `None` where the caller's still holds, so an `IF` clones nothing
    Into {
        expr: &'p Expr,
        env: Option<Env<'p>>,
    },
    Leaf,
}

impl<'p> Branch<'p> {
    /// The branch `e` always takes, which evaluates no guard, so a reader that must not run
    /// one again may ask
    pub(super) fn unguarded(e: &'p Expr, env: &Env<'p>) -> Self {
        match &e.kind {
            ExprKind::Label(x) => Self::Into { expr: x, env: None },
            ExprKind::Let(g, body) => Self::Into {
                expr: body,
                env: Some(let_frame(g, env, LetFrom::Expression)),
            },
            _ => Self::Leaf,
        }
    }
}

impl<'p> Machine<'p> {
    /// Evaluates the guards of `e` up to the branch it takes. The caller follows the branch
    /// itself, in its own frame and depth
    pub(super) fn branch(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Branch<'p>> {
        match &e.kind {
            ExprKind::If(c, a, b) => Ok(Branch::Into {
                expr: if self.bool(c, env, cx)? { a } else { b },
                env: None,
            }),
            ExprKind::Case(arms, other) => {
                for (p, x) in arms {
                    if self.bool(p, env, cx)? {
                        return Ok(Branch::Into { expr: x, env: None });
                    }
                }
                match other {
                    Some(o) => Ok(Branch::Into { expr: o, env: None }),
                    None => Err(self.evaluator_fault(self.located_error(
                        e,
                        "Attempted to evaluate a CASE with no conditions true.".into(),
                    ))),
                }
            }
            _ => Ok(Branch::unguarded(e, env)),
        }
    }

    pub(super) fn located_error(&self, e: &Expr, mut reason: String) -> String {
        if let Some(at) = self.prog.locations.get(&e.id()) {
            reason.push('\n');
            reason.push_str(&at.location());
        }
        reason
    }

    /// Only calls of recursive function helpers can reuse an active parameter domain.
    pub(super) fn can_enter_recursive(&self, expr: &Expr, env: &Env<'p>) -> bool {
        match &expr.kind {
            ExprKind::Call(id, _) => self.prog.hir.ops[*id].rec_dom_owner.is_some(),
            ExprKind::CallLocal(slot, _) => {
                matches!(lookup(env, *slot).0, Binding::Let(def, ..) if def.recursive)
            }
            _ => false,
        }
    }

    /// The operand of `UNION`, whose member sets a walk of the union reads in turn
    pub(crate) fn union_operand(&self, sets: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        match &sets.kind {
            // a diagnostic pass reports the operand's own frame
            ExprKind::SetMap(body, binds) if !self.in_diagnostic() && !self.lazy.keep.get() => {
                let _depth = self.enter()?;
                Value::union_operand(self.images(body, binds, env, cx)?, self.budget())
            }
            _ => self.eval(sets, env, cx),
        }
    }

    /// The entries of `{body : binds}` in TLC's order, repeats included
    fn images(&self, body: &'p Expr, binds: &'p [Bind], env: &Env<'p>, cx: &Ctx) -> R<Vec<Value>> {
        let budget = self.budget();
        let mut out = Vec::new();
        self.each_expr_binding(binds, env, cx, &mut |env| {
            budget.tick()?;
            budget.push(&mut out, self.eval(body, env, cx)?)?;
            // TLC's SetOfAll pushes every image into `new ValueVec()` before dedup
            budget.check_set_size(out.len() as u64)?;
            Ok(true)
        })?;
        Ok(out)
    }

    /// A single name can reuse its binding frame whenever the previous member's evaluation
    /// released it. A captured frame keeps its original binding for the closure that owns it.
    fn each_expr_binding(
        &self,
        binds: &'p [Bind],
        env: &Env<'p>,
        cx: &Ctx<'_>,
        f: &mut dyn FnMut(&Env<'p>) -> R<bool>,
    ) -> R<bool> {
        let bind = match binds {
            [bind] if !bind.tuple => bind,
            _ => {
                let dims = (self.quantifier_bounds(binds, env, cx)?.into_iter())
                    .map(|bound| self.open(bound))
                    .collect::<R<Vec<_>>>()?;
                return self.each_member_binding(binds, &dims, env, f);
            }
        };
        let members = self.open(self.quantifier_bound(&bind.set, env, cx)?)?;
        let budget = self.budget();
        let mut member_env: Env<'p> = None;
        for i in 0..members.len() {
            budget.tick()?;
            let binding = Binding::Val(members.get(i, budget)?);
            if let Some(frame) = member_env.as_mut().and_then(Rc::get_mut) {
                frame.slots[0] = binding;
            } else {
                member_env = push(env, vec![binding]);
            }
            if !f(&member_env)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn eval_node(&self, e: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if !cx.primed && matches!(cx.next, St::None) && self.starts_closure_scope(e) {
            return self.scoped_predicate(env, cx, || self.eval_node(e, env, cx));
        }
        if self.can_enter_recursive(e, env)
            && let Some(entry) = self.recursive_entry(e, env, cx)?
        {
            return self.eval(entry.body, &entry.env, entry.state.context(cx));
        }
        match &e.kind {
            ExprKind::Lit(l) => Ok(self.prog.literal(l)),
            ExprKind::Const(c) => Ok(self.prog.constant(*c).clone()),
            ExprKind::EvalError(m) => Err(self.eval_error(m, e)),
            ExprKind::Unsupported(m) => Err(Fault::unsupported(m.to_string())),
            ExprKind::Local(s) => self.local(*s, env, cx),
            ExprKind::Var(i) | ExprKind::Primed(i) => {
                let primed = matches!(e.kind, ExprKind::Primed(_));
                let state = if primed { cx.next } else { cx.cur };
                self.var(state, *i, cx.control).map_err(|mut fault| {
                    // TLC reads `x` inside the prime of `x'`, and names that `x`
                    let at = match primed {
                        true => self.prog.locations.primed(&e.id()),
                        false => self.prog.locations.get(&e.id()),
                    };
                    if let Fault::Undefined(reason) = &mut fault
                        && let Some(at) = at
                    {
                        reason.push_str(".\n");
                        reason.push_str(&at.location());
                    }
                    fault
                })
            }
            ExprKind::Fresh(v) => match cx.cur {
                // an ENABLED's witness, which holds the variables it primes apart after the
                // state's own
                St::Partial(w) if (v.slot as usize) < w.len() => {
                    w[v.slot as usize].clone().ok_or_else(|| {
                        cx.control
                            .missing_variable(self.prog.fresh_name(v.slot), "'")
                    })
                }
                _ => self.eval(&v.sub, env, cx),
            },
            ExprKind::Prime(x) => {
                if cx.primed {
                    return Err(Fault::unsupported("a primed expression inside a prime"));
                }
                let pcx = cx.primed();
                self.eval(x, env, &pcx)
            }
            ExprKind::Call(id, args) => self.call_global(*id, args, env, cx),
            ExprKind::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Op(c) => {
                        let c = c.clone();
                        self.call_closure(&c, e, args, env, cx)
                    }
                    Binding::Let(d, ..) => {
                        let c = Closure::Let(d, frame.clone());
                        self.call_closure(&c, e, args, env, cx)
                    }
                    Binding::Val(v) if args.is_empty() => Ok(v.clone()),
                    _ => Err(Fault::unsupported("applying a value as an operator")),
                }
            }
            ExprKind::Lambda(_) | ExprKind::OpRef(_) => {
                Err(Fault::unsupported("an operator used as a value"))
            }
            // Tool.setSource applies even when the operation returns an
            // operand, as with an empty union or a function's sole domain
            ExprKind::Builtin(
                bi @ (BuiltinId::Union
                | BuiltinId::Intersect
                | BuiltinId::SetMinus
                | BuiltinId::BigUnion
                | BuiltinId::Domain
                | BuiltinId::Subset),
                args,
            ) => self.builtin(*bi, args, env, cx).map(Value::at_source),
            ExprKind::Builtin(bi, args) => self.builtin(*bi, args, env, cx),
            ExprKind::And(xs) => {
                for x in xs {
                    if !self.bool(x, env, cx)? {
                        return Ok(Value::FALSE);
                    }
                }
                Ok(Value::TRUE)
            }
            ExprKind::Or(xs) => {
                for x in xs {
                    if self.bool(x, env, cx)? {
                        return Ok(Value::TRUE);
                    }
                }
                Ok(Value::FALSE)
            }
            ExprKind::Not(x) => Ok(Value::Bool(!self.bool(x, env, cx)?)),
            ExprKind::Implies(a, b) => Ok(Value::Bool(
                !self.bool(a, env, cx)? || self.bool(b, env, cx)?,
            )),
            ExprKind::Equiv(a, b) => {
                // TLC evaluates both sides before it checks either is a Boolean
                let (x, y) = (self.eval(a, env, cx)?, self.eval(b, env, cx)?);
                match (x, y) {
                    (Value::Bool(x), Value::Bool(y)) => Ok(Value::Bool(x == y)),
                    _ => Err(self.evaluator_fault(
                        "Attempted to evaluate an expression of form P <=> Q when P or Q was not a boolean.".into(),
                    )),
                }
            }
            ExprKind::Eq(a, b) | ExprKind::Neq(a, b) => {
                let (a, x) = self.comparison_operand(a, env, cx)?;
                let (b, y) = self.comparison_operand(b, env, cx)?;
                // TLC compares through the left value, x.equals(y), which lists either set
                let source = || self.compared_source(a, &x, env, cx);
                let compare = || {
                    let listed_x = self.listed_to_compare(&x, &y)?;
                    let listed_y = self.listed_to_compare(&y, &x)?;
                    value::eq(
                        listed_x.as_ref().unwrap_or(&x),
                        listed_y.as_ref().unwrap_or(&y),
                        self.budget(),
                    )
                };
                let eq = x
                    .receiving(source, self.budget(), compare)
                    .inspect_err(|f| {
                        self.raised_on(self.comparison([(a, &x), (b, &y)], env, cx), &[&y], f)
                    })?;
                Ok(Value::Bool(eq == matches!(e.kind, ExprKind::Eq(..))))
            }
            ExprKind::In(a, b) => {
                let x = self.eval(a, env, cx)?;
                self.member_of(&x, b, env, cx).map(Value::Bool)
            }
            ExprKind::NotIn(a, b) => {
                let x = self.eval(a, env, cx)?;
                self.member_of(&x, b, env, cx).map(|m| Value::Bool(!m))
            }
            ExprKind::Label(_) | ExprKind::If(..) | ExprKind::Case(..) | ExprKind::Let(..) => {
                match self.branch(e, env, cx)? {
                    Branch::Into { expr, env: None } => self.eval(expr, env, cx),
                    Branch::Into {
                        expr,
                        env: Some(env),
                    } => {
                        let _lazy = self.enter_lazy();
                        let result = self.eval(expr, &env, cx);
                        drop(env);
                        result
                    }
                    Branch::Leaf => unreachable!("control flow always takes a branch"),
                }
            }
            ExprKind::Quant(forall, binds, body) => {
                // \A is true unless a member fails it, \E false unless one satisfies it
                let mut result = *forall;
                self.each_expr_binding(binds, env, cx, &mut |env| {
                    if self.bool(body, env, cx)? != *forall {
                        result = !*forall;
                        return Ok(false);
                    }
                    Ok(true)
                })?;
                Ok(Value::Bool(result))
            }
            ExprKind::Choose(b, body) => {
                let set = self.eval(&b.set, env, cx)?;
                let budget = self.budget();
                let members = Members::normalized(&set, budget)
                    .inspect_err(|f| self.raised_on(self.source_of(&set), &[], f))?;
                for i in 0..members.len() {
                    budget.tick()?;
                    let x = members.get(i, budget)?;
                    let env2 = push(env, self.converted_slots(b, &x)?);
                    if self.bool(body, &env2, cx)? {
                        return Ok(x);
                    }
                }
                Err(self.failed_choose(e))
            }
            ExprKind::SetEnum(xs) => {
                let budget = self.budget();
                let mut vs = Vec::with_capacity(xs.len());
                for x in xs {
                    budget.tick()?;
                    vs.push(self.eval(x, env, cx)?);
                }
                // TLC's SetEnumerate allocates `new ValueVec(alen)` and never grows it
                Value::enumeration(vs, budget)
            }
            ExprKind::SetFilter(b, body) => {
                let set = self.eval(&b.set, env, cx)?;
                let site = FilterSite {
                    bind: b,
                    body,
                    env,
                    cx,
                };
                site.eval(self, set, None)
            }
            ExprKind::SetMap(body, binds) => {
                Value::enumeration(self.images(body, binds, env, cx)?, self.budget())
            }
            ExprKind::FuncCons(binds, body) => {
                let sets = self.function_domains(binds, env, cx)?;
                // TLC materializes reducible domains outside KeepLazy. Intervals also
                // guarantee the same entry order, independently of set normalization
                // eval_lazy_mode handles KeepLazy before it reaches this strict path
                // LazyArena::depth also tracks LET frame lifetimes, independently of KeepLazy
                if matches!(sets.as_slice(), [Value::Lazy(l)] if matches!(&**l, Lazy::Interval(..)))
                {
                    return self.build_func_cons_eager(
                        binds,
                        &sets,
                        body,
                        env,
                        cx,
                        FunctionBuild::Construct(self.effects()),
                    );
                }
                self.build_func_cons(binds, &sets, body, env, cx)
            }
            ExprKind::FuncSet(d, r) => {
                let d = self.eval(d, env, cx)?;
                let r = self.eval(r, env, cx)?;
                // TLC checks that domain and range are sets only when an operation inspects them
                Ok(Value::Lazy(LazySet::new(Lazy::FunSet(d, r))))
            }
            ExprKind::Record(fs) => {
                let fs = fs
                    .iter()
                    .map(|(a, x)| Ok((self.prog.atom(*a).clone(), self.eval(x, env, cx)?)))
                    .collect::<R<Vec<_>>>()?;
                if self.in_diagnostic() && !self.untraced() && !self.in_fold() {
                    Value::diagnostic_record(fs, self.budget())
                } else {
                    Value::written_record(fs, self.budget())
                }
            }
            ExprKind::RecordSet(fs) => {
                // keep written field order and defer set checks, as TLC's SetOfRcdsValue does
                let fs = fs
                    .iter()
                    .map(|(a, x)| Ok((self.prog.atom(*a).clone(), self.eval(x, env, cx)?)))
                    .collect::<R<Vec<_>>>()?;
                Ok(Value::Lazy(LazySet::new(Lazy::RecSet(fs))))
            }
            ExprKind::Except(f, ups) => self.eval_except(f, ups, env, cx),
            ExprKind::App(f, args) => {
                let _lazy = self.enter_lazy();
                if args.len() == 1
                    && let Some((tlc_args, tenv)) = self.unwrap_tlc_get(f, env, cx)?
                {
                    let key = self.tlc_get_key(tlc_args, &tenv, cx)?;
                    if let Value::Str(s) = &key
                        && s.as_str() == "config"
                    {
                        if self.before_checker() {
                            return Err(Fault::Method("TLCGet(config) was undefined.".into()));
                        }
                        let field_val = self.eval(&args[0], env, cx)?;
                        return match field_val {
                            Value::Str(field) => self.config_field(field.as_str()),
                            other => Err(Fault::eval(format!(
                                "Attempted to apply TLCGet(\"config\") to non-field key {other}"
                            ))),
                        };
                    }
                    self.admit_tlc_get(&key)?;
                    let fv = self.tlc_get(key, cx)?;
                    return match self.apply_callable(
                        Callable::Val(fv, crate::diagnostic::ValueSource::Unknown),
                        args,
                        env,
                        cx,
                        None,
                    )? {
                        Callable::Val(v, _) => Ok(v),
                        Callable::Lambda { .. } => unreachable!("result mode is None"),
                    };
                }
                let target = self.eval_target(f, env, cx)?;
                match self.apply_callable(target, args, env, cx, None)? {
                    Callable::Val(v, _) => Ok(v),
                    Callable::Lambda { .. } => unreachable!("result mode is None"),
                }
            }
            ExprKind::Field(r, a) => {
                let a = self.prog.atom(*a);
                let rv = if let Some((tlc_args, tenv)) = self.unwrap_tlc_get(r, env, cx)? {
                    let key = self.tlc_get_key(tlc_args, &tenv, cx)?;
                    if let Value::Str(s) = &key {
                        match s.as_str() {
                            "config" => return self.config_field(a.as_str()),
                            "stats" if self.context().finalizer_slots().is_some() => {
                                if let Effects::Deferred(at) = self.effects() {
                                    return Err(Fault::unsupported(format!(
                                        "TlcGet in {}",
                                        at.site()
                                    )));
                                }
                                return self.stats_field(a.as_str());
                            }
                            "spec" => {
                                if let Effects::Deferred(at) = self.effects() {
                                    return Err(Fault::unsupported(format!(
                                        "TlcGet in {}",
                                        at.site()
                                    )));
                                }
                                return self.spec_field(a.as_str());
                            }
                            _ => {}
                        }
                    }
                    self.admit_tlc_get(&key)?;
                    self.tlc_get(key, cx)?
                } else {
                    match &r.kind {
                        // one field of a record the Java builds, whose order it then never shows
                        ExprKind::Builtin(BuiltinId::Java(op), args)
                            if op.gives_result_record()
                                && matches!(a.as_str(), "exitValue" | "stdout" | "stderr") =>
                        {
                            self.java_call(*op, args, env, cx, crate::java::Taken::OneField)?
                        }
                        _ => self.eval(r, env, cx)?,
                    }
                };
                // TLC's `OPCODE_rs` calls `toRcd()`, which materializes `FcnLambdaValue` via
                // `toFcnRcd()` before field lookup
                let rv = concrete_function(&rv, self.budget())?;
                if rv.is_fcn() {
                    let field = rv.apply(&Value::Str(a.clone()), self.budget());
                    // `OPCODE_rs` selects from a tuple or record by a name, which it compares
                    // with no value of the expression's own
                    let selected = field.inspect_err(|f| {
                        if matches!(
                            rv.runtime_class(),
                            RuntimeClass::Tuple | RuntimeClass::Record
                        ) {
                            self.raised_here(f);
                        }
                    })?;
                    match selected {
                        Some(v) => Ok(v),
                        // printing the record can fail before Tool raises the field error
                        None => Err(self.evaluator_fault_formatting(&[&rv], self.located_error(e,format!(
                            "Attempted to select nonexistent field \"{}\" from the record\n{rv}",
                            a.as_str()
                        )))),
                    }
                } else {
                    Err(self.evaluator_fault_formatting(
                        &[&rv],
                        format!(
                            "Attempted to access field '{}' of {} {rv}, which is not a record",
                            a.as_str(),
                            rv.describe()
                        ),
                    ))
                }
            }
            ExprKind::Tuple(xs) => Value::seq(
                xs.iter()
                    .map(|x| self.eval(x, env, cx))
                    .collect::<R<Vec<_>>>()?,
                self.budget(),
            ),
            ExprKind::Product(xs) => {
                // TLC checks that each factor is a set only when an operation inspects it
                let ss = xs
                    .iter()
                    .map(|x| self.eval(x, env, cx))
                    .collect::<R<Vec<_>>>()?;
                Ok(Value::Lazy(LazySet::new(Lazy::Product(ss))))
            }
            ExprKind::Unchanged(x) => {
                if cx.primed {
                    return Err(Fault::unsupported("UNCHANGED inside a prime"));
                }
                self.unchanged_value(x, env, cx).map(Value::Bool)
            }
            ExprKind::SquareAct(a, v) => {
                if self.bool(a, env, cx)? {
                    return Ok(Value::TRUE);
                }
                self.unchanged_value(v, env, cx).map(Value::Bool)
            }
            ExprKind::AngleAct(a, v) => {
                if !self.bool(a, env, cx)? {
                    return Ok(Value::FALSE);
                }
                self.unchanged_value(v, env, cx).map(|b| Value::Bool(!b))
            }
            ExprKind::Compose(a, b) => {
                if let Some(why) = self.prog.jvm.cdot_disabled() {
                    return Err(Fault::eval(format!(
                        "The current version of TLC does not support action composition ({why}). \
                         An incomplete implementation can be enabled via the tlc2.tool.impl.Tool.cdot=true java property."
                    )));
                }
                if cx.primed {
                    return Err(Fault::unsupported("\\cdot inside a prime"));
                }
                // Tool.java `eval` of `A \cdot B`: enumerate `A` into an empty intermediate state
                // `t` (at initial level 1), then test `B` from `t` (at level + 1) to `cx.next`
                let iss =
                    self.with_witness(|| crate::action::compose_states(self, a, env, cx.cur))?;
                self.with_intermediate_source(|| {
                    for t in &iss {
                        let cx2 = Ctx {
                            cur: St::Partial(t),
                            next: cx.next,
                            primed: false,
                            control: cx.control,
                        };
                        if self.bool(b, env, &cx2)? {
                            return Ok(Value::TRUE);
                        }
                    }
                    Ok(Value::FALSE)
                })
            }
            // TLC's `enabled` reads unprimed variables from its `s0`: the state, the next
            // state inside `e'` (which TLC evaluates with the next state as `s0`), an empty
            // state during constant folding (where reading any unprimed variable raises
            // TLC's undefined-identifier error and constant-only ENABLED folds cleanly), or
            // the initial state as far as Init has assigned it, where a variable not yet
            // assigned is TLC's undefined-identifier error
            ExprKind::Enabled(a) => match cx.cur {
                St::Full(_) | St::None => {
                    let base = if cx.primed {
                        self.next_state_level()
                    } else {
                        self.level()
                    };
                    self.with_levels(base, Some(1), || self.enabled(a, env, cx.cur))
                        .map(Value::Bool)
                }
                // a successor checked where the enumeration holds it, an ENABLED's witness or
                // the initial state being built; never a witness that holds variables an
                // instance's ENABLED primes apart past the state's own, which the action
                // would read in place of the expressions they stand for
                St::Partial(p) if p.len() == self.prog.hir.vars.len() => {
                    let base = if cx.primed {
                        self.next_state_level()
                    } else {
                        self.level()
                    };
                    self.with_levels(base, Some(1), || self.enabled(a, env, cx.cur))
                        .map(Value::Bool)
                }
                St::Partial(_) => Err(Fault::unsupported("ENABLED outside a state")),
            },
            ExprKind::Temporal(t, _) => Err(Fault::eval(temporal_formula_error(*t))),
        }
    }

    /// Unwraps a direct `TLCGet(...)` expression through nullary `LET`, thunk, argument, or
    /// non-recursive operator wrapper bindings so `TLCGet("config").mode`,
    /// `TLCGet("con" \o "fig").mode`, `ReadMode(k) == TLCGet(k).mode`, `Read(k) == TLCGet(k)`,
    /// and `LET s == TLCGet("stats") IN s.diameter` resolve fields without materializing the
    /// whole unmodeled record
    pub(crate) fn unwrap_tlc_get(
        &self,
        mut e: &'p Expr,
        env: &Env<'p>,
        _cx: &Ctx,
    ) -> R<Option<(&'p [Expr], Env<'p>)>> {
        let mut cur = env.clone();
        for _ in 0..8 {
            match &e.kind {
                ExprKind::Builtin(BuiltinId::TlcGet, args) => {
                    return Ok(Some((args.as_slice(), cur)));
                }
                ExprKind::Label(inner) => e = inner,
                ExprKind::Local(s) => {
                    let (b, frame) = lookup(&cur, *s);
                    match b {
                        Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => {
                            e = x;
                            cur = tenv.clone();
                        }
                        Binding::Let(d, _, _) if d.params.is_empty() => {
                            e = &d.body;
                            cur = Some(frame.clone());
                        }
                        _ => return Ok(None),
                    }
                }
                ExprKind::Let(defs, body) => {
                    cur = let_frame(defs, &cur, LetFrom::Expression);
                    e = body;
                }
                ExprKind::Call(op, args) => {
                    let def = &self.prog.hir.ops[*op];
                    if def.recursive
                        || def.params.len() != args.len()
                        || !expr_targets_tlc_get(&def.body, &self.prog.hir.ops, 4)
                    {
                        return Ok(None);
                    }
                    let bindings: Vec<Binding<'p>> = args
                        .iter()
                        .map(|a| Binding::Arg(a, cur.clone(), crate::eval::Memo::default()))
                        .collect();
                    cur = push(&None, bindings);
                    e = &def.body;
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    /// TLC's evaluation error `m` at `e`, which it shows where `m` names an undefined identifier
    pub(super) fn eval_error(&self, m: &str, e: &Expr) -> Fault {
        let mut reason = m.to_string();
        if warpspec_value::error::undefined_identifier(m).is_some()
            && let Some(at) = self.prog.locations.get(&e.id())
        {
            reason.push('\n');
            reason.push_str(&at.location());
        }
        Fault::eval(reason)
    }

    /// Whether action `a` has a successor from state `s`
    pub(crate) fn enabled(&self, a: &'p Expr, env: &Env<'p>, s: St<'_>) -> R<bool> {
        let mut found = false;
        crate::action::witnesses(self, a, env, s, &mut |_| {
            found = true;
            Ok(false)
        })?;
        Ok(found)
    }
}

fn expr_targets_tlc_get(
    e: &Expr,
    ops: &warpspec_sema::hir::Ops,
    depth: usize,
) -> bool {
    match &e.kind {
        ExprKind::Builtin(BuiltinId::TlcGet, _) => true,
        ExprKind::Label(inner) => expr_targets_tlc_get(inner, ops, depth),
        ExprKind::Let(_, body) => expr_targets_tlc_get(body, ops, depth),
        ExprKind::Call(op, _) if depth > 0 => {
            let def = &ops[*op];
            !def.recursive && expr_targets_tlc_get(&def.body, ops, depth - 1)
        }
        _ => false,
    }
}
