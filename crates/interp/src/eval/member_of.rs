//! Membership tests, which read a set as TLC holds it, and UNCHANGED

use std::cell::RefCell;
use std::rc::Rc;

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, LetDef};

use crate::diagnostic::{ValueSource, is_scalar};
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::context::{Ctx, St};
use crate::eval::env::{Binding, Env, Frame, LetFrom, lookup};
use crate::eval::filter::FilterSite;
use crate::eval::function::concrete_function;
use crate::eval::lazy::ChainTooLong;
use crate::eval::members::Members;
use crate::eval::memo::Memo;
use crate::eval::op_cache::Fold;
use crate::eval::state_memo::StateMemo;
use crate::value::{self, Lazy, LazySet, Value};

/// A set enumeration a membership test reads as TLC holds it
enum Written<'p, 'e> {
    /// A definition or argument shares the set's current normalization state
    Kept(Value),
    /// The members to evaluate, where, and what keeps the set once it is built
    Members(&'p [Expr], Env<'p>, Ctx<'e>, Option<Keep<'e, 'p>>),
}

/// The set an expression evaluates to as TLC holds it where a member is tested, which decides
/// whether an error belongs to building the set or to the test. A filter TLC lists is a value
/// here, so its predicate has run on every member before the test
enum Held<'e, 'p> {
    /// The value, and what built it
    Value(Value, ValueSource),
    /// What built `A \ B`, and its operands, kept as they are
    Minus(ValueSource, Value, Value),
    /// What built `A \cap B`, and its operands, kept as they are
    Cap(ValueSource, Value, Value),
    /// A filter over a set TLC keeps lazy, which tests a member against that set and then the
    /// predicate
    Filter(FilterSite<'e, 'p>, Box<Self>),
}

/// What keeps a set enumeration's value once it is built
enum Keep<'e, 'p> {
    /// A global definition's kept value, which TLC sorts as it pre-evaluates it
    Global(&'e RefCell<Fold<Value>>),
    /// A LET definition's kept value, which TLC keeps unsorted
    Let(&'e Memo<'p>),
}

impl<'p> Machine<'p> {
    /// Whether `x` is a member of the set `set` evaluates to. TLC tests a set it has just
    /// enumerated, which it has not sorted, member by member in the order written, so it
    /// compares `x` with each member until one equals it and fails only on a member it
    /// reaches that it cannot compare, where sorting the set would fail before any. A set
    /// enumeration named by a LET definition is one TLC has not sorted either, and so is one
    /// named by a definition of no arguments that TLC pre-evaluates only when it can sort it
    /// (`SpecProcessor.evalConstantDefn`'s `deepNormalize`), evaluating it again at each use
    /// otherwise
    pub(super) fn member_of(&self, x: &Value, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<bool> {
        if let Some(held) = self.held_set(set, env, cx)? {
            return self.member_of_held(x, &held);
        }
        let budget = self.budget();
        let Some(written) = self.written_set(set, env, cx, budget) else {
            let s = self.eval(set, env, cx)?;
            if let Value::Lazy(l) = &s
                && let Lazy::Seq(range) = &**l
            {
                let source = self.sequences_range(set, range, env, cx);
                return self.member_of_sequences(x, &s, (range, source));
            }

            return self.member_in(x, &s, self.receiver(set, &s, env, cx));
        };
        let (xs, xenv, xcx, keeps) = match written {
            Written::Kept(v) => return self.member_in(x, &v, self.receiver(set, &v, env, cx)),
            Written::Members(xs, xenv, xcx, keeps) => (xs, xenv, xcx, keeps),
        };
        // an effect that ran evaluating a set TLC keeps, but which is kept here only once it
        // sorts, would run again at the next use
        let before = keeps.is_some().then(|| {
            (
                self.output.prints.len(),
                self.registers.values.borrow().clone(),
            )
        });
        let ran = |m: &Self| {
            before.as_ref().is_some_and(|(p, r)| {
                m.output.prints.len() != *p || *m.registers.values.borrow() != *r
            })
        };
        let build = || {
            (xs.iter())
                .map(|e| self.eval(e, &xenv, &xcx))
                .collect::<R<Vec<_>>>()
        };
        let members = match keeps {
            Some(_) => self.for_any_reading(build)?,
            None => build()?,
        };
        if let Some(keep) = keeps {
            let built = match keep {
                Keep::Global(_) => Value::set_unsized(members.clone(), budget, false),
                Keep::Let(_) => Value::enumeration(members.clone(), budget),
            };
            match built {
                Ok(v) => {
                    let sorted = matches!(keep, Keep::Global(_));
                    match keep {
                        Keep::Global(memo) => {
                            self.clear_sources(&v)?;
                            *memo.borrow_mut() = Fold::Folded(v.clone());
                        }
                        Keep::Let(memo) => memo.put(&xcx, &v),
                    }
                    if sorted {
                        return self.member_in(x, &v, ValueSource::Unknown);
                    }
                }
                Err(Fault::MaybeEval(why)) if ran(self) => return Err(Fault::MaybeEval(why)),
                // TLC leaves the set unsorted and tests it as written
                Err(Fault::MaybeEval(_)) => {}
                Err(f) => return Err(f),
            }
        }
        // the set was built here, which TLC's replay of Init builds with its source
        Self::scan(x, members.iter(), budget)
            .inspect_err(|f| self.raised_on(self.built_by(set, env, cx), &[x], f))
            .map_err(budget.on_source(Fault::sourced))
    }

    /// The set `set` evaluates to where it is a filter built at this use or a set operation,
    /// which TLC may keep lazy
    fn held_set<'e>(
        &self,
        set: &'p Expr,
        env: &'e Env<'p>,
        cx: &'e Ctx<'e>,
    ) -> R<Option<Held<'e, 'p>>> {
        if let ExprKind::Call(id, _) = &set.kind {
            self.settle(*id)?;
        }
        if let Some(filter) = self.fresh_filter(set, env, cx) {
            let held = self.frame(set, || match &set.kind {
                ExprKind::Call(id, _) => self.frame(&self.prog.hir.ops[*id].body, || {
                    self.held_filter(filter, self.prog.cache(*id).state_memo.as_ref())
                }),
                _ => self.held_filter(filter, None),
            });
            return held.map(Some);
        }
        self.set_operation(set, env, cx).transpose()
    }

    /// The filter `filter` over its base as TLC holds it: listed where TLC lists the base, on
    /// whose every member the predicate then runs, and kept lazy otherwise. `memo` keeps the
    /// value of the definition the filter is the body of
    fn held_filter<'e>(
        &self,
        filter: FilterSite<'e, 'p>,
        memo: Option<&StateMemo>,
    ) -> R<Held<'e, 'p>> {
        let _depth = self.enter()?;
        let expr = &filter.bind.set;
        let base = match self.held_set(expr, filter.env, filter.cx)? {
            Some(held) => held,
            None => {
                let v = self.eval(expr, filter.env, filter.cx)?;
                let source = self.receiver(expr, &v, filter.env, filter.cx);
                Held::Value(v, source)
            }
        };
        let listed = match &base {
            Held::Value(v, _) if value::is_reducible(v) => v.clone(),
            _ => return Ok(Held::Filter(filter, Box::new(base))),
        };
        let list = || filter.eval(self, listed, None);
        let v = match memo {
            Some(memo) => memo.keep(filter.cx, list)?,
            None => list()?,
        };
        Ok(Held::Value(v, ValueSource::Unknown))
    }

    /// Whether `x` is a member of `held`, testing it against each set TLC keeps lazy without
    /// listing any
    fn member_of_held(&self, x: &Value, held: &Held<'_, 'p>) -> R<bool> {
        let (source, a, b, in_b) = match held {
            Held::Value(s, source) => return self.member_in(x, s, *source),
            Held::Filter(filter, base) => {
                let inside = self.member_of_held(x, base);
                return filter.member(self, x, inside, || match &**base {
                    Held::Value(v, _) => Ok(v.clone()),
                    // the message prints a base this test never built. TLC built it before the
                    // test, so building it for the message leaves the frozen stack alone
                    Held::Minus(..) | Held::Cap(..) | Held::Filter(..) => {
                        self.off_stack(|| self.eval(&filter.bind.set, filter.env, filter.cx))
                    }
                });
            }
            Held::Minus(source, a, b) => (*source, a, b, false),
            Held::Cap(source, a, b) => (*source, a, b, true),
        };
        self.member_in(x, a, ValueSource::Unknown)
            .and_then(|in_a| Ok(in_a && self.member_in(x, b, ValueSource::Unknown)? == in_b))
            .map_err(self.budget().on_source(Fault::demote_module))
            .inspect_err(|f| self.raised_on(source, &[x], f))
    }

    /// The set `set` evaluates to where it is a set operation TLC may keep as its operands,
    /// testing a member against each without listing either: `A \ B` when `A` is not
    /// Reducible, and `A \cap B` when neither is
    fn set_operation<'e>(&self, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Option<R<Held<'e, 'p>>> {
        let ExprKind::Builtin(
            op @ (BuiltinId::SetMinus | BuiltinId::Intersect | BuiltinId::BigUnion),
            args,
        ) = &set.kind
        else {
            return None;
        };
        let source = self.built_at(set);
        let built = |v| Held::Value(v, source);
        Some(self.frame(set, || match (op, args.as_slice()) {
            (BuiltinId::SetMinus, [ea, eb]) => {
                let (a, b) = (self.eval(ea, env, cx)?, self.eval(eb, env, cx)?);
                if !value::is_reducible(&a) {
                    return Ok(Held::Minus(source, a, b));
                }
                let from = self.receiver(ea, &a, env, cx);
                self.builtin_set_minus_vals(a, b, from).map(built)
            }
            (BuiltinId::Intersect, [ea, eb]) => {
                let (a, b) = (self.eval(ea, env, cx)?, self.eval(eb, env, cx)?);
                if !value::is_reducible(&a) && !value::is_reducible(&b) {
                    return Ok(Held::Cap(source, a, b));
                }
                let sources = [
                    self.receiver(ea, &a, env, cx),
                    self.receiver(eb, &b, env, cx),
                ];
                self.builtin_intersect_vals(a, b, sources).map(built)
            }
            (BuiltinId::BigUnion, [s]) => self.big_union(s, env, cx).map(built),
            _ => Err(Fault::Internal("a set operation's operand count".into())),
        }))
    }

    /// The source of `range`, which `set`, evaluated in `env` and `cx`, makes sequences over
    fn sequences_range(
        &self,
        set: &'p Expr,
        range: &Value,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> ValueSource {
        match self.origin(set, env, cx) {
            Ok(at) => match &at.e.kind {
                ExprKind::Builtin(BuiltinId::Seq, args) if args.len() == 1 => {
                    self.receiver(&args[0], range, &at.env, &at.cx)
                }
                _ => self.source_of(range),
            },
            Err(ChainTooLong) => self.source_of(range),
        }
    }

    /// Whether `x` is one of `sequences`, `Seq(range)` with `range` built at `source`. A module's
    /// Java method makes that set, so it holds no source: it raises its own error for an `x` that
    /// is no sequence where it is, and an error on an item leaves through `range`
    fn member_of_sequences(
        &self,
        x: &Value,
        sequences: &Value,
        (range, source): (&Value, ValueSource),
    ) -> R<bool> {
        let budget = self.budget();
        if !self.in_diagnostic() {
            return self.member_in(x, sequences, ValueSource::Unknown);
        }
        // a value whose conversion to a sequence fails raises that through its own source
        let items = x
            .tuple_items(budget)
            .inspect_err(|f| self.raised_on(ValueSource::Unknown, &[x], f))?;
        let Some(items) = items else {
            return value::member(x, sequences, budget)
                .inspect_err(|f| self.raised_on(ValueSource::Unsourced, &[x], f));
        };
        for item in items.iter() {
            if !self.member_in(item, range, source)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// TLC's `set.member(x)`, on a set built at `source`. It owns how an error leaves that call:
    /// a filter TLC keeps lazy tests `x` in the evaluator with no value's handler between, and
    /// any other set may wrap the error on its way out
    pub(crate) fn member_in(&self, x: &Value, set: &Value, source: ValueSource) -> R<bool> {
        let source = match set {
            Value::Lazy(l) => match **l {
                Lazy::Filter(id) => return self.filter_test(id, x),
                // these look only at the kind of `x`
                Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => source,
                _ => source.with_operand(self.source_of(x)),
            },
            // a value that is no set refuses to be asked itself
            _ if !set.is_set() => {
                return self
                    .member_in_value(x, set)
                    .inspect_err(|f| self.raised_on(source.itself(), &[x, set], f));
            }
            // a sorted set is searched by comparing `x` with its members, `x.compareTo(member)`
            Value::Set(_) if is_scalar(x) && !self.adopted(x) => source.itself(),
            _ => source.with_operand(self.source_of(x)),
        };
        self.member_in_value(x, set)
            .inspect_err(|f| self.raised_on(source, &[x], f))
    }

    fn member_in_value(&self, x: &Value, set: &Value) -> R<bool> {
        let budget = self.budget();
        if let Value::Lazy(sets) = set
            && let Lazy::FunSet(domain, range) = &**sets
            && matches!(domain, Value::Lazy(d) if matches!(&**d, Lazy::Product(_)))
            && x.is_fcn()
        {
            // SetOfFcnsValue.member converts the candidate before comparing domains.
            // Comparing a Cartesian product to its domain opens the product in
            // factor order, which can fail before a later empty factor is reached.
            let x = concrete_function(x, budget)?;
            x.normalize_order_in(budget)?;
            let members = Members::normalized(domain, budget)?;
            let keys = match members {
                Members::Listed(keys) => keys,
                _ => budget.items(budget.try_collect((0..members.len()).map(|i| {
                    budget.tick()?;
                    members.get(i, budget)
                }))?)?,
            };
            let normalized = Value::set_sorted(keys);
            let set = Value::Lazy(LazySet::new(Lazy::FunSet(normalized, range.clone())));
            return value::member(&x, &set, budget);
        }
        value::member(x, set, budget)
    }

    /// Whether the lazy filter `id` holds `x`
    pub(super) fn filter_test(&self, id: value::LazyFilterId, x: &Value) -> R<bool> {
        let _g = self.enter()?;
        let entry = self.lazy.filters.borrow()[id.0 as usize].clone();
        entry.member(self, x)
    }

    /// Whether `x` equals a member of `members`, compared in their order as TLC's unsorted
    /// `ValueVec.search` compares them, each member asked to equal `x`
    pub(super) fn scan<'v>(
        x: &Value,
        members: impl Iterator<Item = &'v Value>,
        budget: value::Budget<'_>,
    ) -> R<bool> {
        for m in members {
            if value::eq(m, x, budget).map_err(budget.on_source(Fault::wrapped))? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `set` when it is a set enumeration TLC may hold unsorted: written there, or named by a
    /// global definition or a LET definition of no arguments whose body is one
    fn written_set<'e>(
        &'e self,
        set: &'p Expr,
        env: &'e Env<'p>,
        cx: &Ctx<'e>,
        budget: value::Budget<'_>,
    ) -> Option<Written<'p, 'e>> {
        match &set.kind {
            ExprKind::SetEnum(xs) => Some(Written::Members(xs, env.clone(), *cx, None)),
            ExprKind::Call(id, args) if args.is_empty() => {
                let op = &self.prog.hir.ops[*id];
                let cache = self.prog.cache(*id);
                let ExprKind::SetEnum(xs) = &op.body.kind else {
                    return None;
                };
                if !op.params.is_empty() {
                    return None;
                }
                if !self.may_keep(*id) {
                    return Some(Written::Members(xs, None, *cx, None));
                }
                match &*cache.memo.borrow() {
                    Fold::Folded(v) => return Some(Written::Kept(v.clone())),
                    Fold::Withheld => return None,
                    Fold::Pending | Fold::Unfolded => {}
                }
                Some(Written::Members(
                    xs,
                    None,
                    Ctx::CONSTANT,
                    Some(Keep::Global(&cache.memo)),
                ))
            }
            ExprKind::Local(s) => match lookup(env, *s) {
                // an argument TLC passes as a `LazyValue`, which keeps the set as enumerated
                (
                    Binding::Arg(
                        Expr {
                            kind: ExprKind::SetEnum(xs),
                            ..
                        },
                        aenv,
                        memo,
                    ),
                    _,
                ) => {
                    if let Some(v) = memo.get(cx, budget) {
                        return Some(Written::Kept(v));
                    }
                    Some(Written::Members(
                        xs,
                        aenv.clone(),
                        *cx,
                        Some(Keep::Let(memo)),
                    ))
                }
                (
                    Binding::Thunk(
                        Expr {
                            kind: ExprKind::SetEnum(xs),
                            ..
                        },
                        aenv,
                    ),
                    _,
                ) => Some(Written::Members(xs, aenv.clone(), *cx, None)),
                (Binding::Let(d, from, memo), frame) => {
                    self.written_let(d, *from, memo, frame, cx, budget)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// A LET definition of no arguments whose body is a set enumeration, which TLC keeps as
    /// it enumerated it
    fn written_let<'e>(
        &'e self,
        d: &'p LetDef,
        from: LetFrom,
        memo: &'e Memo<'p>,
        frame: &'e Rc<Frame<'p>>,
        cx: &Ctx<'e>,
        budget: value::Budget<'_>,
    ) -> Option<Written<'p, 'e>> {
        let ExprKind::SetEnum(xs) = &d.body.kind else {
            return None;
        };
        if !d.params.is_empty() {
            return None;
        }
        let keep = memo.may_keep();
        if keep && let Some(v) = memo.get(cx, budget) {
            return Some(Written::Kept(v));
        }
        Some(Written::Members(
            xs,
            self.let_env(d, from, frame),
            *cx,
            keep.then_some(Keep::Let(memo)),
        ))
    }

    /// Tool.eval keeps Enabled when it primes the second operand, unlike
    /// the witness walk in Tool.enabledUnchanged
    pub(super) fn unchanged_value(&self, v: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<bool> {
        self.unchanged_between(v, env, cx, &cx.primed())
    }

    /// TLC evaluates the whole operand in each state separately. The first
    /// read must not see any of the successor's assignments
    pub(crate) fn unchanged_between(
        &self,
        v: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
        pcx: &Ctx,
    ) -> R<bool> {
        let now = self.eval(
            v,
            env,
            &Ctx {
                next: St::None,
                ..*cx
            },
        )?;
        let then = self.eval(v, env, pcx)?;
        value::eq(&now, &then, self.budget())
    }
}
