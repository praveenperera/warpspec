//! Membership tests, which read a set as TLC holds it, and UNCHANGED

use std::cell::RefCell;
use std::rc::Rc;

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, LetDef};
use warpspec_tlc_value::val::ValueSources;

use crate::diagnostic::{Arrangement, ValueSource};
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::context::{Ctx, St};
use crate::eval::env::{Binding, Env, Frame, LetFrom, lookup};
use crate::eval::filter::FilterSite;
use crate::eval::function::concrete_function;
use crate::eval::members::Members;
use crate::eval::memo::Memo;
use crate::eval::op_cache::Fold;
use crate::eval::provenance::{ChainTooLong, Provenance, Shown};
use crate::eval::state_memo::StateMemo;
use crate::value::{self, Lazy, LazyFilterId, LazySet, Value};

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
    /// The value, and what built it and its members
    Value(Value, Provenance),
    /// A set operation TLC keeps as its operands
    Operation(SetOperation, Operands),
    /// A filter over a set TLC keeps lazy, which tests a member against that set and then the
    /// predicate
    Filter(FilterSite<'e, 'p>, Box<Self>),
}

/// A set operation that tests a member against its operands, listing neither
#[derive(Clone, Copy)]
enum SetOperation {
    Minus,
    Cap,
    Cup,
}

/// The operands of a set operation built at `source`, and what built each
struct Operands {
    source: ValueSource,
    sets: [Value; 2],
    from: [Provenance; 2],
}

/// What keeps a set enumeration's value once it is built
enum Keep<'e, 'p> {
    /// A global definition's kept value, which TLC sorts as it pre-evaluates it
    Global(&'e RefCell<Fold<Value>>),
    /// A LET definition's kept value, which TLC keeps unsorted
    Let(&'e Memo<'p>),
}

/// The filter that tests a member of `set` itself, whether or not a walk of it failed before
fn told_by_filter(set: &Value) -> Option<LazyFilterId> {
    let Value::Lazy(l) = set else { return None };
    match &**l {
        Lazy::Filter(id) => Some(*id),
        Lazy::FailedFilter(_, _, failure) => failure.filter(),
        _ => None,
    }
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
    pub(super) fn member_of(
        &self,
        (x, from): (&Value, &dyn Fn() -> Provenance),
        set: &'p Expr,
        env: &Env<'p>,
        cx: &Ctx,
    ) -> R<bool> {
        let sides = || [from(), self.provenance(set, env, cx)];
        if let Some(held) = self.held_set(set, env, cx)? {
            let built = (self.in_diagnostic()).then(from);
            return self.member_of_held((x, built.as_ref()), &held);
        }
        let budget = self.budget();
        let Some(written) = self.written_set(set, env, cx) else {
            let s = self.eval(set, env, cx)?;
            if let Value::Lazy(l) = &s
                && let Lazy::Seq(range) = &**l
            {
                let source = self.sequences_range(set, range, env, cx);
                return self.member_of_sequences((x, &from), &s, (range, source));
            }

            return self.member_between(x, &s, self.receiver(set, &s, env, cx), &sides);
        };
        let (xs, xenv, xcx, keeps) = match written {
            Written::Kept(v) => {
                let source = self.receiver(set, &v, env, cx);
                return self.member_between(x, &v, source, &sides);
            }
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
                        return self.member_between(x, &v, ValueSource::Unknown, &sides);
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
            .inspect_err(|f| {
                if self.in_diagnostic() {
                    let [of_x, of_set] = sides();
                    let searched = (x, &members[..], Arrangement::AsBuilt);
                    let source =
                        self.search_source(of_set.source, searched, [of_x.clone(), of_set]);
                    self.raised_on(source, &[Shown::new(x, of_x)], f);
                }
            })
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
                let from = self.operand(expr, &v, filter.env, filter.cx);
                Held::Value(v, from)
            }
        };
        let (listed, from) = match &base {
            Held::Value(v, from) if value::is_reducible(v) => (v.clone(), self.filtered(from)),
            _ => return Ok(Held::Filter(filter, Box::new(base))),
        };
        let list = || filter.eval(self, listed, None);
        let v = match memo {
            Some(memo) => memo.keep(filter.cx, list)?,
            None => list()?,
        };
        Ok(Held::Value(v, from))
    }

    /// Whether `x` is a member of `held`, testing it against each set TLC keeps lazy without
    /// listing any
    fn member_of_held(
        &self,
        (x, built): (&Value, Option<&Provenance>),
        held: &Held<'_, 'p>,
    ) -> R<bool> {
        let (operation, operands) = match held {
            Held::Value(s, from) => {
                let of_x = || built.cloned().unwrap_or(Provenance::UNKNOWN);
                return self.member_between(x, s, from.source, &|| [of_x(), from.clone()]);
            }
            Held::Filter(filter, base) => {
                let inside = self.member_of_held((x, built), base);
                return filter.member(self, (x, built), inside, || match &**base {
                    Held::Value(v, _) => Ok(v.clone()),
                    // the message prints a base this test never built. TLC built it before the
                    // test, so building it for the message leaves the frozen stack alone
                    Held::Operation(..) | Held::Filter(..) => {
                        self.off_stack(|| self.eval(&filter.bind.set, filter.env, filter.cx))
                    }
                });
            }
            Held::Operation(operation, operands) => (operation, operands),
        };
        let of_x = || built.cloned().unwrap_or(Provenance::UNKNOWN);
        let [a, b] = [0, 1].map(|i| {
            move || {
                let sides = || [of_x(), operands.from[i].clone()];
                self.member_sides(x, &operands.sets[i], &sides)
            }
        });
        let holds = || -> R<bool> {
            Ok(match operation {
                SetOperation::Minus => a()? && !b()?,
                SetOperation::Cap => a()? && b()?,
                SetOperation::Cup => a()? || b()?,
            })
        };
        holds()
            .map_err(self.budget().on_source(Fault::demote_module))
            .inspect_err(|f| self.raised_on(operands.source, &[Shown::new(x, of_x())], f))
    }

    /// The set `set` evaluates to where it is a set operation TLC may keep as its operands,
    /// testing a member against each without listing either: `A \ B` when `A` is not
    /// Reducible, and `A \cap B` when neither is. `A \cup B`, kept when either is not, is one
    /// value with its operands except where a diagnostic pass asks what built each
    fn set_operation<'e>(&self, set: &'p Expr, env: &Env<'p>, cx: &Ctx) -> Option<R<Held<'e, 'p>>> {
        let ExprKind::Builtin(
            op @ (BuiltinId::SetMinus
            | BuiltinId::Intersect
            | BuiltinId::BigUnion
            | BuiltinId::Union),
            args,
        ) = &set.kind
        else {
            return None;
        };
        if matches!(op, BuiltinId::Union) && !self.in_diagnostic() {
            return None;
        }
        let source = self.built_at(set);
        let built = |v| {
            let from = match self.in_diagnostic() && self.value_sources() == ValueSources::Inherited
            {
                true => self.provenance(set, env, cx),
                false => Provenance::of(source),
            };
            Held::Value(v, from)
        };
        // each operand notes an error that leaves it, so only the operation's own source is left
        let kept = |operation, sets, from| {
            let source = match self.untraced() {
                true => ValueSource::Unsourced,
                false => source,
            };
            let operands = Operands { source, sets, from };
            Ok(Held::Operation(operation, operands))
        };
        Some(self.frame(set, || match (op, args.as_slice()) {
            (BuiltinId::SetMinus, [ea, eb]) => {
                let (a, b) = (self.eval(ea, env, cx)?, self.eval(eb, env, cx)?);
                let from = [self.operand(ea, &a, env, cx), self.operand(eb, &b, env, cx)];
                if !value::is_reducible(&a) {
                    return kept(SetOperation::Minus, [a, b], from);
                }
                self.builtin_set_minus_vals(a, b, from).map(built)
            }
            (BuiltinId::Intersect, [ea, eb]) => {
                let (a, b) = (self.eval(ea, env, cx)?, self.eval(eb, env, cx)?);
                let from = [self.operand(ea, &a, env, cx), self.operand(eb, &b, env, cx)];
                if !value::is_reducible(&a) && !value::is_reducible(&b) {
                    return kept(SetOperation::Cap, [a, b], from);
                }
                self.builtin_intersect_vals(a, b, from).map(built)
            }
            (BuiltinId::Union, [ea, eb]) => {
                let (a, b) = (self.eval(ea, env, cx)?, self.eval(eb, env, cx)?);
                let from = [self.operand(ea, &a, env, cx), self.operand(eb, &b, env, cx)];
                let listed = [&a, &b].map(value::is_reducible);
                let empty = [&a, &b].into_iter().any(value::is_empty_reducible);
                self.adopt_operand(set, [&a, &b]);
                if listed == [true; 2] || empty || !a.is_set() || !b.is_set() {
                    return self
                        .united(&a, &b)
                        .inspect_err(|f| self.cup_refused([&a, &b], || from, f))
                        .map(built);
                }
                // `Reducible.cup` is the reducible operand's, which it asks first
                match listed {
                    [false, true] => {
                        let [of_a, of_b] = from;
                        kept(SetOperation::Cup, [b, a], [of_b, of_a])
                    }
                    _ => kept(SetOperation::Cup, [a, b], from),
                }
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
        (x, from): (&Value, &dyn Fn() -> Provenance),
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
            .inspect_err(|f| self.raised_on(from().source, &[Shown::new(x, from())], f))?;
        let Some(items) = items else {
            return value::member(x, sequences, budget).inspect_err(|f| {
                self.raised_on(ValueSource::Unsourced, &[Shown::new(x, from())], f)
            });
        };
        for (at, item) in (1..).zip(items.iter()) {
            let sides = || {
                let of_item = from().part(&Value::Int(at), budget);
                [of_item, Provenance::UNKNOWN]
            };
            if !self.member_between(item, range, source, &sides)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// TLC's `set.member(x)`, on a set built at `source`. It owns how an error leaves that call:
    /// a filter TLC keeps lazy tests `x` in the evaluator with no value's handler between, and
    /// any other set may wrap the error on its way out
    pub(crate) fn member_in(&self, x: &Value, set: &Value, source: ValueSource) -> R<bool> {
        self.member_between(x, set, source, &|| [Provenance::UNKNOWN; 2])
    }

    /// [`Self::member_in`] where `sides` gives all that is known of where `x` and the set came from
    pub(crate) fn member_sides(
        &self,
        x: &Value,
        set: &Value,
        sides: &dyn Fn() -> [Provenance; 2],
    ) -> R<bool> {
        if let Some(id) = told_by_filter(set) {
            let built = (self.in_diagnostic()).then(|| sides()[0].clone());
            return self.filter_test(id, x, built.as_ref());
        }
        self.member_in_value(x, set).inspect_err(|f| {
            if self.in_diagnostic() {
                let [of_x, of_set] = sides();
                self.member_refused((x, of_x), (set, of_set), f);
            }
        })
    }

    /// Notes that `fault` is what testing whether `set` holds `x` raised, each from where the
    /// diagnostic pass says
    pub(super) fn member_refused(
        &self,
        (x, of_x): (&Value, Provenance),
        (set, of_set): (&Value, Provenance),
        fault: &Fault,
    ) {
        let source = self.settled_source(set, &of_set);
        let source = self.tested_source(source, (x, set), || [of_x.clone(), of_set]);
        self.raised_on(source, &[Shown::new(x, of_x)], fault);
    }

    /// [`Self::member_in`] where `sides` gives what `x` and the set came from
    fn member_between(
        &self,
        x: &Value,
        set: &Value,
        source: ValueSource,
        sides: &dyn Fn() -> [Provenance; 2],
    ) -> R<bool> {
        if let Some(id) = told_by_filter(set) {
            let built = (self.in_diagnostic()).then(|| {
                let [of_x, _] = sides();
                of_x
            });
            return self.filter_test(id, x, built.as_ref());
        }
        self.member_in_value(x, set).inspect_err(|f| {
            let source = self.tested_source(source, (x, set), sides);
            let [of_x, _] = sides();
            self.raised_on(source, &[Shown::new(x, of_x)], f);
        })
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
    pub(super) fn filter_test(
        &self,
        id: value::LazyFilterId,
        x: &Value,
        built: Option<&Provenance>,
    ) -> R<bool> {
        let _g = self.enter()?;
        let entry = self.lazy.filters.borrow()[id.0 as usize].clone();
        entry.member(self, x, built)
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
                    if let Some(v) = memo.get(cx, self) {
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
                (Binding::Let(d, from, memo), frame) => self.written_let(d, *from, memo, frame, cx),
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
    ) -> Option<Written<'p, 'e>> {
        let ExprKind::SetEnum(xs) = &d.body.kind else {
            return None;
        };
        if !d.params.is_empty() {
            return None;
        }
        let keep = memo.may_keep();
        if keep && let Some(v) = memo.get(cx, self) {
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
